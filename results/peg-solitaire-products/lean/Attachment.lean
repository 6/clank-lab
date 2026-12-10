import Frame

namespace PegProduct

def overlay (region frame inside : V → Prop) (v : V) : Prop :=
  (region v ∧ inside v) ∨ (¬region v ∧ frame v)

theorem overlayOn {region : V → Prop} {v : V} (h : region v) :
    overlay region frame inside v ↔ inside v := by simp [overlay, h]

theorem overlayOff {region : V → Prop} {v : V} (h : ¬region v) :
    overlay region frame inside v ↔ frame v := by simp [overlay, h]

def oneHole (x : V) : V → Prop := fun v => v ≠ x
def singleton (x : V) : V → Prop := fun v => v = x
def full : V → Prop := fun _ => True
def empty : V → Prop := fun _ => False

def Clears (G : Board V) (region : V → Prop) (x y : V) : Prop :=
  ∀ frame, Reach G (overlay region frame (oneHole x)) (overlay region frame (singleton y))

def setPeg (s : V → Prop) (a b : V) : V → Prop := fun v => v = b ∨ (s v ∧ v ≠ a)

theorem attachment_steps {G : Board V} {region s : V → Prop} {a b a' b' : V}
    (outsideA : ¬region a) (outsideB : ¬region b)
    (insideA : region a') (insideB : region b')
    (ha : s a) (hb : ¬s b)
    (inA : G.adj a' a) (ab : G.adj a b) (inB : G.adj b' b) (ba : G.adj b a) :
    Jump G (overlay region s full) (overlay region (setPeg s a b) (oneHole a')) ∧
      Jump G (overlay region (setPeg s a b) (singleton b')) (overlay region s empty) := by
  classical
  have a_ne_b : a ≠ b := fun e => hb (e ▸ ha)
  have ap_ne_a : a' ≠ a := fun e => outsideA (e ▸ insideA)
  have ap_ne_b : a' ≠ b := fun e => outsideB (e ▸ insideA)
  have bp_ne_a : b' ≠ a := fun e => outsideA (e ▸ insideB)
  have bp_ne_b : b' ≠ b := fun e => outsideB (e ▸ insideB)
  have start : Jump G (overlay region s full) (overlay region (setPeg s a b) (oneHole a')) := by
    refine ⟨a',a,b,ap_ne_a,a_ne_b,ap_ne_b,inA,ab,?_,?_,?_,?_⟩
    · simp [overlay, insideA, full]
    · simpa only [overlayOff outsideA]
    · simpa only [overlayOff outsideB]
    · intro v
      by_cases hv : region v
      · have vb : v ≠ b := fun e => outsideB (e ▸ hv)
        have va : v ≠ a := fun e => outsideA (e ▸ hv)
        simp [overlayOn hv, full, oneHole, vb, va]
      · have vap : v ≠ a' := fun e => hv (e.symm ▸ insideA)
        simp [overlayOff hv, setPeg, vap]
  have finish : Jump G (overlay region (setPeg s a b) (singleton b')) (overlay region s empty) := by
    refine ⟨b',b,a,bp_ne_b,Ne.symm a_ne_b,bp_ne_a,inB,ba,?_,?_,?_,?_⟩
    · simp [overlayOn insideB, singleton]
    · simp [overlayOff outsideB, setPeg]
    · simpa [overlayOff outsideA, setPeg] using a_ne_b
    · intro v
      by_cases hv : region v
      · have va : v ≠ a := fun e => outsideA (e ▸ hv)
        simp [overlayOn hv, empty, singleton, va]
        exact fun e h => False.elim (h e)
      · have vbp : v ≠ b' := fun e => hv (e.symm ▸ insideB)
        by_cases e : v = a
        · subst v; simp [overlayOff hv, ha]
        · by_cases eq : v = b
          · subst v; simp [overlayOff hv, hb, e]
          · simp [overlayOff hv, setPeg, e, eq, vbp]
  exact ⟨start, finish⟩

theorem region_attachment {G : Board V} {region s : V → Prop} {a b a' b' : V}
    (outsideA : ¬region a) (outsideB : ¬region b)
    (insideA : region a') (insideB : region b')
    (ha : s a) (hb : ¬s b)
    (inA : G.adj a' a) (ab : G.adj a b) (inB : G.adj b' b) (ba : G.adj b a)
    (child : Clears G region a' b') :
    Reach G (overlay region s full) (overlay region s empty) := by
  obtain ⟨start, finish⟩ := attachment_steps outsideA outsideB insideA insideB ha hb inA ab inB ba
  exact .prepend start ((child (setPeg s a b)).trans (.prepend finish (.refl _)))

theorem rung_attachment {G : Board V} {s : V → Prop} {a b a' b' : V}
    (outsideA : a ≠ a' ∧ a ≠ b') (outsideB : b ≠ a' ∧ b ≠ b') (apart : a' ≠ b')
    (ha : s a) (hb : ¬s b)
    (inA : G.adj a' a) (ab : G.adj a b) (inB : G.adj b' b) (ba : G.adj b a) :
    let rung := fun v => v = a' ∨ v = b'
    ∃ states, Trace G (overlay rung s full) states (overlay rung s empty) ∧
      ∃ mixed ∈ states, Mixed mixed rung := by
  let rung := fun v => v = a' ∨ v = b'
  have ina : rung a' := .inl rfl
  have inb : rung b' := .inr rfl
  let mid := overlay rung (setPeg s a b) (oneHole a')
  obtain ⟨start, finish⟩ := attachment_steps (fun h => h.elim outsideA.1 outsideA.2)
    (fun h => h.elim outsideB.1 outsideB.2) ina inb ha hb inA ab inB ba
  have eq : overlay rung (setPeg s a b) (singleton b') = mid := by
    funext v
    apply propext
    by_cases h : rung v
    · rw [overlayOn h, show mid v = overlay rung (setPeg s a b) (oneHole a') v from rfl,
        overlayOn h]
      rcases h with e | e
      · subst v; simp [singleton, oneHole, apart]
      · subst v; simp [singleton, oneHole, Ne.symm apart]
    · exact (overlayOff h).trans (overlayOff h).symm
  rw [eq] at finish
  exact ⟨_, .cons start (.cons finish (.nil _)), mid, by simp [mid],
    ⟨b', inb, (overlayOn inb).mpr (Ne.symm apart)⟩,
    ⟨a', ina, fun h => (overlayOn ina).mp h rfl⟩⟩

end PegProduct

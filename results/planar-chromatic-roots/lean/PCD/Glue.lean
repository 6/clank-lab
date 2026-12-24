import PCD.Planar

/-!
# Gluing a layer around a drawn graph
-/

namespace PCD

open Set

/-- A finite graph with four marked vertices. -/
structure Cfg where
  V : Type
  [fin : Fintype V]
  [dec : DecidableEq V]
  G : SimpleGraph V
  rim : Fin 4 → V

attribute [instance] Cfg.fin Cfg.dec

/-- New vertices around the rim: `eo` joins old rim vertices to new ones, `en` new ones to each
other. `pos` and `rimPos` are integer points; a side `(a, b, c)` is the half plane
`a x + b y ≤ c`. -/
structure Layer (m : ℕ) where
  eo : Fin 4 → Fin m → Bool
  en : Fin m → Fin m → Bool
  rimPos : Fin 4 → ℤ × ℤ
  pos : Fin m → ℤ × ℤ
  sides : List (ℤ × ℤ × ℤ)

variable {m : ℕ}

/-- The graph with the new vertices added. -/
def Cfg.glue (K : Cfg) (L : Layer m) : SimpleGraph (K.V ⊕ Fin m) where
  Adj a b := match a, b with
    | .inl u, .inl v => K.G.Adj u v
    | .inl u, .inr j => ∃ i, K.rim i = u ∧ L.eo i j = true
    | .inr j, .inl u => ∃ i, K.rim i = u ∧ L.eo i j = true
    | .inr j, .inr j' => j ≠ j' ∧ (L.en j j' = true ∨ L.en j' j = true)
  symm := ⟨by
    rintro (u | j) (v | j') h
    · exact SimpleGraph.Adj.symm (G := K.G) h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (u | j) h
    · exact K.G.loopless.irrefl u h
    · exact h.1 rfl⟩

/-- An integer point in the plane. -/
def toP (z : ℤ × ℤ) : Plane := ((z.1 : ℝ), (z.2 : ℝ))

lemma toP_inj {a b : ℤ × ℤ} (h : toP a = toP b) : a = b := by
  simp only [toP, Prod.mk.injEq, Int.cast_inj] at h
  exact Prod.ext h.1 h.2

/-- Value of a side at an integer point and at a real point. -/
def sv (s : ℤ × ℤ × ℤ) (z : ℤ × ℤ) : ℤ := s.1 * z.1 + s.2.1 * z.2
noncomputable def sr (s : ℤ × ℤ × ℤ) (z : Plane) : ℝ := s.1 * z.1 + s.2.1 * z.2

lemma sr_toP (s : ℤ × ℤ × ℤ) (z : ℤ × ℤ) : sr s (toP z) = (sv s z : ℝ) := by
  simp [sr, sv, toP]

def cross (a b c : ℤ × ℤ) : ℤ := (b.1 - a.1) * (c.2 - a.2) - (b.2 - a.2) * (c.1 - a.1)

/-- `w` is off the segment `ab`. -/
def Off (a b w : ℤ × ℤ) : Prop :=
  cross a b w ≠ 0 ∨ 0 < (a.1 - w.1) * (b.1 - w.1) + (a.2 - w.2) * (b.2 - w.2)

/-- One segment lies strictly on one side of the line of the other. -/
def Apart (a b c d : ℤ × ℤ) : Prop :=
  0 < cross a b c * cross a b d ∨ 0 < cross c d a * cross c d b

instance (a b w : ℤ × ℤ) : Decidable (Off a b w) := by unfold Off; infer_instance
instance (a b c d : ℤ × ℤ) : Decidable (Apart a b c d) := by unfold Apart; infer_instance

lemma mem_seg {a b z : Plane} (h : z ∈ segment ℝ a b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ z.1 = a.1 + t * (b.1 - a.1) ∧ z.2 = a.2 + t * (b.2 - a.2) := by
  rw [segment_eq_image'] at h
  obtain ⟨t, ⟨h0, h1⟩, rfl⟩ := h
  exact ⟨t, h0, h1, by simp, by simp⟩

lemma not_mem_of_off {a b w : ℤ × ℤ} (h : Off a b w) : toP w ∉ segment ℝ (toP a) (toP b) := by
  intro hw
  obtain ⟨t, h0, h1, e1, e2⟩ := mem_seg hw
  simp only [toP] at e1 e2
  rcases h with h | h
  · apply h
    have : (cross a b w : ℝ) = 0 := by
      simp only [cross]; push_cast; rw [e1, e2]; ring
    exact_mod_cast this
  · have h' : (0 : ℝ) < (a.1 - w.1) * (b.1 - w.1) + (a.2 - w.2) * (b.2 - w.2) := by exact_mod_cast h
    rw [e1, e2] at h'
    have : ((a.1 : ℝ) - (a.1 + t * (b.1 - a.1))) * (b.1 - (a.1 + t * (b.1 - a.1)))
        + (a.2 - (a.2 + t * (b.2 - a.2))) * (b.2 - (a.2 + t * (b.2 - a.2)))
        = -(t * (1 - t) * ((b.1 - a.1 : ℝ) ^ 2 + (b.2 - a.2 : ℝ) ^ 2)) := by ring
    rw [this] at h'
    have : 0 ≤ t * (1 - t) * ((b.1 - a.1 : ℝ) ^ 2 + (b.2 - a.2 : ℝ) ^ 2) :=
      mul_nonneg (mul_nonneg h0 (by linarith)) (by positivity)
    linarith

lemma disjoint_of_side {a b c d : ℤ × ℤ} (h : 0 < cross a b c * cross a b d) :
    Disjoint (segment ℝ (toP a) (toP b)) (segment ℝ (toP c) (toP d)) := by
  rw [Set.disjoint_left]
  intro z h1 h2
  obtain ⟨t, h0, h1, e1, e2⟩ := mem_seg h1
  obtain ⟨s, k0, k1, f1, f2⟩ := mem_seg h2
  simp only [toP] at e1 e2 f1 f2
  have h' : (0 : ℝ) < (cross a b c : ℝ) * (cross a b d : ℝ) := by exact_mod_cast h
  have e : (cross a b c : ℝ) + s * ((cross a b d : ℝ) - cross a b c) = 0 := by
    have : (cross a b c : ℝ) + s * ((cross a b d : ℝ) - cross a b c)
        = (b.1 - a.1) * (z.2 - a.2) - (b.2 - a.2) * (z.1 - a.1) := by
      rw [f1, f2]; simp only [cross]; push_cast; ring
    rw [this, e1, e2]; ring
  have e' : (1 - s) * (cross a b c : ℝ) + s * (cross a b d : ℝ) = 0 := by linarith
  have hs : (0 : ℝ) ≤ 1 - s := by linarith
  rcases pos_and_pos_or_neg_and_neg_of_mul_pos h' with ⟨p1, p2⟩ | ⟨p1, p2⟩
  · rcases k0.eq_or_lt with rfl | hs0
    · simp at e'; linarith
    · nlinarith [mul_nonneg hs p1.le, mul_pos hs0 p2]
  · rcases k0.eq_or_lt with rfl | hs0
    · simp at e'; linarith
    · nlinarith [mul_nonneg hs (neg_nonneg.2 p1.le), mul_pos hs0 (neg_pos.2 p2)]

lemma disjoint_of_apart {a b c d : ℤ × ℤ} (h : Apart a b c d) :
    Disjoint (segment ℝ (toP a) (toP b)) (segment ℝ (toP c) (toP d)) := by
  rcases h with h | h
  · exact disjoint_of_side h
  · exact (disjoint_of_side h).symm

lemma sr_le {s : ℤ × ℤ × ℤ} {a b z : Plane} {c : ℝ} (hz : z ∈ segment ℝ a b)
    (ha : sr s a ≤ c) (hb : sr s b ≤ c) : sr s z ≤ c := by
  obtain ⟨t, h0, h1, e1, e2⟩ := mem_seg hz
  have : sr s z = (1 - t) * sr s a + t * sr s b := by simp only [sr]; rw [e1, e2]; ring
  rw [this]; nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 h1),
    mul_le_mul_of_nonneg_left hb h0]

/-- On a segment that starts on the line and leaves it, only the start is on the near side. -/
lemma eq_start {s : ℤ × ℤ × ℤ} {a b z : Plane} {c : ℝ} (hz : z ∈ segment ℝ a b)
    (ha : c ≤ sr s a) (hb : c < sr s b) (h : sr s z ≤ c) : z = a := by
  obtain ⟨t, h0, h1, e1, e2⟩ := mem_seg hz
  have h3 : sr s z = (1 - t) * sr s a + t * sr s b := by simp only [sr]; rw [e1, e2]; ring
  have ht : t = 0 := by
    by_contra hne
    have : 0 < t := lt_of_le_of_ne h0 (Ne.symm hne)
    nlinarith [mul_le_mul_of_nonneg_left ha (sub_nonneg.2 h1), mul_lt_mul_of_pos_left hb this]
  subst ht
  exact Prod.ext (by simpa using e1) (by simpa using e2)

/-- Position of a rim vertex or new vertex. -/
def Layer.pt (L : Layer m) : Fin 4 ⊕ Fin m → ℤ × ℤ := Sum.elim L.rimPos L.pos

/-- Adjacency by a new edge. -/
def Layer.ne (L : Layer m) : Fin 4 ⊕ Fin m → Fin 4 ⊕ Fin m → Bool
  | .inl _, .inl _ => false
  | .inl i, .inr j => L.eo i j
  | .inr j, .inl i => L.eo i j
  | .inr j, .inr j' => (j != j') && (L.en j j' || L.en j' j)

/-- The finite conditions that make the drawing of the layer correct. -/
structure Layer.Good (L : Layer m) : Prop where
  out : ∀ j, ∃ s ∈ L.sides, s.2.2 < sv s (L.pos j)
  inj : ∀ j j', L.pos j = L.pos j' → j = j'
  sepo : ∀ i j, L.eo i j = true → ∃ s ∈ L.sides, s.2.2 ≤ sv s (L.rimPos i) ∧ s.2.2 < sv s (L.pos j)
  sepn : ∀ j j', L.en j j' = true → ∃ s ∈ L.sides, s.2.2 < sv s (L.pos j) ∧ s.2.2 < sv s (L.pos j')
  off : ∀ x y j, L.ne x y = true → x ≠ .inr j → y ≠ .inr j → Off (L.pt x) (L.pt y) (L.pos j)
  apart : ∀ x y x' y', L.ne x y = true → L.ne x' y' = true → x ≠ x' → x ≠ y' → y ≠ x' → y ≠ y' →
    Apart (L.pt x) (L.pt y) (L.pt x') (L.pt y')

/-- A drawing of `K` with the rim at the given points and everything inside the given sides. -/
structure Drawn (K : Cfg) (p : K.V → Plane) (r : Fin 4 → ℤ × ℤ) (sides : List (ℤ × ℤ × ℤ)) :
    Prop where
  st : Straight K.G p
  rim : ∀ i, p (K.rim i) = toP (r i)
  hull : ∀ v, ∀ s ∈ sides, sr s (p v) ≤ s.2.2

/-- Positions after gluing. -/
noncomputable def gp {K : Cfg} (L : Layer m) (p : K.V → Plane) : K.V ⊕ Fin m → Plane :=
  Sum.elim p fun j => toP (L.pos j)

/-- Rim and new vertices inside the glued graph. -/
def Cfg.emb (K : Cfg) : Fin 4 ⊕ Fin m → K.V ⊕ Fin m := Sum.map K.rim id

lemma gp_emb {K : Cfg} {L : Layer m} {p : K.V → Plane} (h : Drawn K p L.rimPos L.sides)
    (x : Fin 4 ⊕ Fin m) : gp L p (K.emb x) = toP (L.pt x) := by
  rcases x with i | j
  · exact h.rim i
  · rfl

lemma glue_adj {K : Cfg} {L : Layer m} {a b : K.V ⊕ Fin m} (h : (K.glue L).Adj a b) :
    (∃ u v, a = .inl u ∧ b = .inl v ∧ K.G.Adj u v) ∨
      ∃ x y, L.ne x y = true ∧ a = K.emb x ∧ b = K.emb y := by
  rcases a with u | j <;> rcases b with v | j'
  · exact Or.inl ⟨u, v, rfl, rfl, h⟩
  · obtain ⟨i, rfl, hi⟩ := h
    exact Or.inr ⟨.inl i, .inr j', hi, rfl, rfl⟩
  · obtain ⟨i, rfl, hi⟩ := h
    exact Or.inr ⟨.inr j, .inl i, hi, rfl, rfl⟩
  · refine Or.inr ⟨.inr j, .inr j', ?_, rfl, rfl⟩
    simp only [Layer.ne, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true]
    exact h

/-- A new edge meets the old part only in a rim vertex. -/
lemma new_meets_old {L : Layer m} (hL : L.Good) {x y : Fin 4 ⊕ Fin m} (h : L.ne x y = true)
    {z : Plane} (hz : z ∈ segment ℝ (toP (L.pt x)) (toP (L.pt y)))
    (hin : ∀ s ∈ L.sides, sr s z ≤ s.2.2) :
    ∃ i, z = toP (L.rimPos i) ∧ (x = .inl i ∨ y = .inl i) := by
  have hc : ∀ (s : ℤ × ℤ × ℤ) (w : ℤ × ℤ), s.2.2 ≤ sv s w → (s.2.2 : ℝ) ≤ sr s (toP w) := by
    intro s w h; rw [sr_toP]; exact_mod_cast h
  have hc' : ∀ (s : ℤ × ℤ × ℤ) (w : ℤ × ℤ), s.2.2 < sv s w → (s.2.2 : ℝ) < sr s (toP w) := by
    intro s w h; rw [sr_toP]; exact_mod_cast h
  have hnn : ∀ j j', L.en j j' = true → z ∈ segment ℝ (toP (L.pos j)) (toP (L.pos j')) → False := by
    intro j j' he hz
    obtain ⟨s, hs, h1, h2⟩ := hL.sepn j j' he
    have e := eq_start hz (hc s _ h1.le) (hc' s _ h2) (hin s hs)
    have := hin s hs
    rw [e] at this
    exact absurd (hc' s _ h1) (not_lt.2 this)
  rcases x with i | j <;> rcases y with i' | j'
  · simp [Layer.ne] at h
  · obtain ⟨s, hs, h1, h2⟩ := hL.sepo i j' h
    exact ⟨i, eq_start hz (hc s _ h1) (hc' s _ h2) (hin s hs), Or.inl rfl⟩
  · obtain ⟨s, hs, h1, h2⟩ := hL.sepo i' j h
    rw [segment_symm] at hz
    exact ⟨i', eq_start hz (hc s _ h1) (hc' s _ h2) (hin s hs), Or.inr rfl⟩
  · simp only [Layer.ne, Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true] at h
    rcases h.2 with h | h
    · exact (hnn _ _ h hz).elim
    · rw [segment_symm] at hz; exact (hnn _ _ h hz).elim

theorem glue_straight {K : Cfg} {L : Layer m} (hL : L.Good) {p : K.V → Plane}
    (h : Drawn K p L.rimPos L.sides) : Straight (K.glue L) (gp L p) := by
  have hseg : ∀ {u v : K.V} {z : Plane}, z ∈ segment ℝ (p u) (p v) →
      ∀ s ∈ L.sides, sr s z ≤ s.2.2 := fun hz s hs => sr_le hz (h.hull _ s hs) (h.hull _ s hs)
  have hout : ∀ j, ¬ ∀ s ∈ L.sides, sr s (toP (L.pos j)) ≤ s.2.2 := by
    intro j hh
    obtain ⟨s, hs, h1⟩ := hL.out j
    have := hh s hs
    rw [sr_toP] at this
    exact absurd h1 (not_lt.2 (by exact_mod_cast this))
  have hon : ∀ {u v : K.V} {x y : Fin 4 ⊕ Fin m}, K.G.Adj u v → L.ne x y = true →
      (Sum.inl u : K.V ⊕ Fin m) ≠ K.emb x → (Sum.inl u : K.V ⊕ Fin m) ≠ K.emb y →
      (Sum.inl v : K.V ⊕ Fin m) ≠ K.emb x → (Sum.inl v : K.V ⊕ Fin m) ≠ K.emb y →
      Disjoint (segment ℝ (p u) (p v)) (segment ℝ (toP (L.pt x)) (toP (L.pt y))) := by
    intro u v x y huv hxy h1 h2 h3 h4
    rw [Set.disjoint_left]
    intro z hz hz'
    obtain ⟨i, rfl, hi⟩ := new_meets_old hL hxy hz' (hseg hz)
    rw [← h.rim i] at hz
    rcases h.st.vertex u v (K.rim i) huv hz with e | e <;> rcases hi with rfl | rfl
    · exact h1 (by rw [← e]; rfl)
    · exact h2 (by rw [← e]; rfl)
    · exact h3 (by rw [← e]; rfl)
    · exact h4 (by rw [← e]; rfl)
  refine ⟨?_, ?_, ?_⟩
  · rintro (u | j) (v | j') e
    · exact congrArg _ (h.st.inj e)
    · exact (hout j' (by have := h.hull u; rwa [show p u = toP (L.pos j') from e] at this)).elim
    · exact (hout j (by have := h.hull v; rwa [show p v = toP (L.pos j) from e.symm] at this)).elim
    · exact congrArg _ (hL.inj j j' (toP_inj e))
  · intro a b w hab hw
    rcases glue_adj hab with ⟨u, v, rfl, rfl, huv⟩ | ⟨x, y, hxy, rfl, rfl⟩
    · rcases w with w | j
      · exact (h.st.vertex u v w huv hw).imp (congrArg _) (congrArg _)
      · exact (hout j (hseg hw)).elim
    · rw [gp_emb h, gp_emb h] at hw
      rcases w with w | j
      · obtain ⟨i, hi, hx⟩ := new_meets_old hL hxy hw (h.hull w)
        have : w = K.rim i := h.st.inj (hi.trans (h.rim i).symm)
        subst this
        exact hx.imp (fun e => by rw [e]; rfl) (fun e => by rw [e]; rfl)
      · by_contra hne
        push Not at hne
        refine not_mem_of_off (hL.off x y j hxy ?_ ?_) hw
        · rintro rfl; exact hne.1 rfl
        · rintro rfl; exact hne.2 rfl
  · intro a b a' b' hab hab' h1 h2 h3 h4
    rcases glue_adj hab with ⟨u, v, rfl, rfl, huv⟩ | ⟨x, y, hxy, rfl, rfl⟩ <;>
      rcases glue_adj hab' with ⟨u', v', rfl, rfl, huv'⟩ | ⟨x', y', hxy', rfl, rfl⟩
    · exact h.st.edge u v u' v' huv huv' (fun e => h1 (by rw [e])) (fun e => h2 (by rw [e]))
        (fun e => h3 (by rw [e])) (fun e => h4 (by rw [e]))
    · rw [gp_emb h, gp_emb h]
      exact hon huv hxy' h1 h2 h3 h4
    · rw [gp_emb h, gp_emb h]
      exact (hon huv' hxy h1.symm h3.symm h2.symm h4.symm).symm
    · rw [gp_emb h, gp_emb h, gp_emb h, gp_emb h]
      exact disjoint_of_apart (hL.apart x y x' y' hxy hxy' (fun e => h1 (by rw [e]))
        (fun e => h2 (by rw [e])) (fun e => h3 (by rw [e])) (fun e => h4 (by rw [e])))

/-- Turning by a right angle and shrinking by 3. -/
noncomputable def shrink : Plane →ₗ[ℝ] Plane where
  toFun z := (z.2 / 3, -z.1 / 3)
  map_add' a b := by ext <;> simp <;> ring
  map_smul' c a := by ext <;> simp <;> ring

lemma shrink_inj : Function.Injective shrink := by
  intro a b h
  have h1 : a.2 / 3 = b.2 / 3 := congrArg Prod.fst h
  have h2 : -a.1 / 3 = -b.1 / 3 := congrArg Prod.snd h
  exact Prod.ext (by linarith) (by linarith)

lemma Straight.shrink {V : Type*} {G : SimpleGraph V} {p : V → Plane} (h : Straight G p) :
    Straight G (fun v => PCD.shrink (p v)) := by
  have e : ∀ a b : Plane, segment ℝ (PCD.shrink a) (PCD.shrink b) = PCD.shrink '' segment ℝ a b :=
    fun a b => (image_segment ℝ PCD.shrink.toAffineMap a b).symm
  refine ⟨shrink_inj.comp h.inj, ?_, ?_⟩
  · intro u v w huv hw
    rw [e, shrink_inj.mem_set_image] at hw
    exact h.vertex u v w huv hw
  · intro u v u' v' huv huv' h1 h2 h3 h4
    rw [e, e, Set.disjoint_image_iff shrink_inj]
    exact h.edge u v u' v' huv huv' h1 h2 h3 h4

/-- The new rim, and the conditions that let the drawing be repeated. -/
structure Closing (L : Layer m) (nr : Fin 4 → Fin 4 ⊕ Fin m) : Prop where
  rim : ∀ i, L.pt (nr i) = (-3 * (L.rimPos i).2, 3 * (L.rimPos i).1)
  new : ∀ j, ∀ s ∈ L.sides, s.1 * (L.pos j).2 - s.2.1 * (L.pos j).1 ≤ 3 * s.2.2
  old : ∀ x y : ℝ, (∀ s ∈ L.sides, (s.1 * x + s.2.1 * y : ℝ) ≤ s.2.2) →
    ∀ s ∈ L.sides, (s.1 * y - s.2.1 * x : ℝ) ≤ 3 * s.2.2

/-- One period. -/
def Cfg.step (K : Cfg) (L : Layer m) (nr : Fin 4 → Fin 4 ⊕ Fin m) : Cfg where
  V := K.V ⊕ Fin m
  G := K.glue L
  rim i := K.emb (nr i)

theorem step_drawn {K : Cfg} {L : Layer m} {nr : Fin 4 → Fin 4 ⊕ Fin m} (hL : L.Good)
    (hc : Closing L nr) {p : K.V → Plane} (h : Drawn K p L.rimPos L.sides) :
    Drawn (K.step L nr) (fun v => shrink (gp L p v)) L.rimPos L.sides := by
  refine ⟨(glue_straight hL h).shrink, ?_, ?_⟩
  · intro i
    change shrink (gp L p (K.emb (nr i))) = _
    rw [gp_emb h, hc.rim]
    simp only [shrink, toP, LinearMap.coe_mk, AddHom.coe_mk]
    push_cast
    ext <;> simp
  · rintro (v | j) s hs
    · have := hc.old (p v).1 (p v).2 (fun s hs => h.hull v s hs) s hs
      change (s.1 : ℝ) * ((p v).2 / 3) + s.2.1 * (-(p v).1 / 3) ≤ s.2.2
      linarith
    · have h1 : ((s.1 * (L.pos j).2 - s.2.1 * (L.pos j).1 : ℤ) : ℝ) ≤ ((3 * s.2.2 : ℤ) : ℝ) :=
        Int.cast_le.2 (hc.new j s hs)
      push_cast at h1
      change (s.1 : ℝ) * (((L.pos j).2 : ℝ) / 3) + s.2.1 * (-((L.pos j).1 : ℝ) / 3) ≤ s.2.2
      linarith

end PCD

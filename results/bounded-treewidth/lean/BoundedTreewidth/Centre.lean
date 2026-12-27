import BoundedTreewidth.Moment

/-!
# The central block

Let `G` be a connected graph with an automorphism that has no fixed vertex. For every vertex `w`,
exactly one component of `G - w` has at least half of the vertices. The vertices that belong to all
these components (for all other `w`) form a block of `G`, and every other vertex is separated from
the rest of this block by exactly one of its vertices.
-/

namespace BTW

open Classical

variable {V : Type} {G : SimpleGraph V}

theorem Avoid.symm' {w x y : V} (h : Avoid G w x y) : Avoid G w y x := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact .head ⟨h.1.symm, h.2.2, h.2.1⟩ ih

theorem Avoid.ne_right {w x y : V} (h : Avoid G w x y) (hx : x ≠ w) : y ≠ w := by
  induction h with
  | refl => exact hx
  | tail _ h _ => exact h.2.2

/-- From any vertex there is a way to a neighbour of `w` before `w`. -/
theorem exists_last (hc : G.Connected) {w x : V} (hx : x ≠ w) :
    ∃ z, Avoid G w x z ∧ G.Adj z w := by
  have h := rtg_of_connected hc x w
  have key : ∀ y, Relation.ReflTransGen G.Adj x y →
      Avoid G w x y ∨ ∃ z, Avoid G w x z ∧ G.Adj z w := by
    intro y h
    induction h with
    | refl => exact .inl .refl
    | @tail b c _ hbc ih =>
      rcases ih with ih | ih
      · by_cases hcw : c = w
        · exact .inr ⟨b, ih, hcw ▸ hbc⟩
        · exact .inl (ih.tail ⟨hbc, ih.ne_right hx, hcw⟩)
      · exact .inr ih
  rcases key w h with h | h
  · exact (h.ne_right hx rfl).elim
  · exact h

theorem avoid_other {w x u : V} (hu : ¬ Avoid G w x u) {y : V} (h : Avoid G w x y) :
    Avoid G u x y := by
  induction h with
  | refl => exact .refl
  | @tail b c hb hbc ih =>
    exact ih.tail ⟨hbc.1, fun h => hu (h ▸ hb), fun h => hu (h ▸ hb.tail hbc)⟩

theorem avoid_reach (hc : G.Connected) {w x u : V} (hx : x ≠ w) (huw : u ≠ w)
    (hu : ¬ Avoid G w x u) : Avoid G u x w := by
  obtain ⟨z, h1, h2⟩ := exists_last hc hx
  exact (avoid_other hu h1).tail ⟨h2, fun h => hu (h ▸ h1), huw.symm⟩

/-- The component of `x` in `G - w` has at least half of the vertices. -/
def Big (G : SimpleGraph V) (w x : V) : Prop :=
  x ≠ w ∧ Nat.card V ≤ 2 * {y | Avoid G w x y}.ncard

theorem Big.of_avoid {w x y : V} (h : Big G w x) (hxy : Avoid G w x y) : Big G w y := by
  refine ⟨hxy.ne_right h.1, h.2.trans_eq ?_⟩
  congr 2
  ext z
  exact ⟨fun hz => hxy.symm'.trans hz, fun hz => hxy.trans hz⟩

theorem Big.unique [Finite V] {w x y : V} (h : Big G w x) (h' : Big G w y) : Avoid G w x y := by
  by_contra hn
  have hd : Disjoint {z | Avoid G w x z} {z | Avoid G w y z} := by
    rw [Set.disjoint_left]
    exact fun z h1 h2 => hn (h1.trans h2.symm')
  have h1 := Set.ncard_union_eq hd
  have h2 : ({z | Avoid G w x z} ∪ {z | Avoid G w y z}).ncard < Nat.card V := by
    rw [← Set.ncard_univ]
    refine Set.ncard_lt_ncard ((Set.ssubset_univ_iff).2 fun hu => ?_)
    have : w ∈ {z | Avoid G w x z} ∪ {z | Avoid G w y z} := hu ▸ Set.mem_univ w
    exact this.elim (fun h1 => h1.ne_right h.1 rfl) fun h1 => h1.ne_right h'.1 rfl
  have h3 := h.2
  have h4 := h'.2
  omega

theorem avoid_perm {σ : Equiv.Perm V} (hσ : ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y) {w x y : V} :
    Avoid G (σ w) (σ x) (σ y) ↔ Avoid G w x y := by
  refine ⟨fun h => ?_, fun h => Avoid.map σ σ.injective (fun a b h => (hσ a b).2 h) h⟩
  have := Avoid.map (H := G) σ.symm σ.symm.injective (fun a b h => by
    rw [← hσ]; simpa using h) h
  simpa using this

theorem big_perm {σ : Equiv.Perm V} (hσ : ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y) {w x : V} :
    Big G (σ w) (σ x) ↔ Big G w x := by
  have : {y | Avoid G (σ w) (σ x) y} = σ '' {y | Avoid G w x y} := by
    ext y
    obtain ⟨y, rfl⟩ := σ.surjective y
    simp only [Set.mem_ofPred_eq, avoid_perm hσ, Set.mem_image, σ.injective.eq_iff, exists_eq_right]
  rw [Big, Big, this, Set.ncard_image_of_injective _ σ.injective, σ.injective.ne_iff]

/-- Every vertex has a big component. -/
def HasBig (G : SimpleGraph V) : Prop := ∀ w, ∃ x, Big G w x

theorem hasBig [Finite V] (hc : G.Connected) {σ : Equiv.Perm V}
    (hσ : ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y) (hf : ∀ v, σ v ≠ v) : HasBig G := by
  intro w
  by_cases h : Big G w (σ w)
  · exact ⟨_, h⟩
  refine ⟨σ.symm w, ?_⟩
  rw [← big_perm hσ, σ.apply_symm_apply]
  refine ⟨(hf w).symm, ?_⟩
  have h1 : 2 * {y | Avoid G w (σ w) y}.ncard < Nat.card V := by
    by_contra h'
    exact h ⟨hf w, not_lt.1 h'⟩
  have h2 : {y | Avoid G w (σ w) y}ᶜ ⊆ {y | Avoid G (σ w) w y} := by
    intro y hy
    by_cases hyw : y = w
    · rw [hyw]; exact .refl
    · exact (avoid_reach hc hyw (hf w) fun h => hy h.symm').symm'
  have h3 := Set.ncard_le_ncard h2 (Set.toFinite _)
  have h4 := Set.ncard_add_ncard_compl {y | Avoid G w (σ w) y}
  omega

/-- The vertices of the central block. -/
def Ker (G : SimpleGraph V) (x : V) : Prop := ∀ w, w ≠ x → Big G w x

/-- `x` hangs at the vertex `w` of the central block. -/
def Pend (G : SimpleGraph V) (x w : V) : Prop := Ker G w ∧ ¬ Big G w x

theorem Ker.pend {x : V} (h : Ker G x) : Pend G x x := ⟨h, fun h' => h'.1 rfl⟩

theorem exists_pend [Finite V] (hc : G.Connected) (hb : HasBig G) (x : V) : ∃ w, Pend G x w := by
  by_cases hx : Ker G x
  · exact ⟨x, hx.pend⟩
  let W : Set V := {w | w ≠ x ∧ ¬ Big G w x}
  have hW : W.Nonempty := by
    unfold Ker at hx
    push Not at hx
    exact hx
  obtain ⟨w, ⟨hwx, hw⟩, hmin⟩ :=
    Set.exists_min_image W (fun w => {y | Big G w y}.ncard) (Set.toFinite _) hW
  refine ⟨w, fun u hu => ?_, hw⟩
  by_contra hbu
  obtain ⟨z, hz⟩ := hb u
  have h1 : ¬ Avoid G u z w := fun h => hbu (hz.of_avoid h)
  have h2 : Avoid G w z u := avoid_reach hc hz.1 hu.symm h1
  have hzw : z ≠ w := fun h => h1 (h ▸ .refl)
  have h3 : Big G w z := ⟨hzw, hz.2.trans (Nat.mul_le_mul_left 2
    (Set.ncard_le_ncard (fun y hy => avoid_other h1 hy) (Set.toFinite _)))⟩
  have hsub : {y | Big G u y} ⊆ {y | Big G w y} := fun y hy =>
    h3.of_avoid (avoid_other h1 (hz.unique hy))
  have h4 := hmin u ⟨fun h => hw (h ▸ h3.of_avoid h2), fun h => hw (hsub h)⟩
  have h5 : {y | Big G u y}.ncard < {y | Big G w y}.ncard :=
    Set.ncard_lt_ncard ⟨hsub, fun h => (h (h3.of_avoid h2) : Big G u u).1 rfl⟩ (Set.toFinite _)
  omega

theorem Pend.unique (hc : G.Connected) {x w w' : V} (h : Pend G x w) (h' : Pend G x w') :
    w = w' := by
  by_contra hne
  have hxw : x ≠ w := fun hx => h'.2 (hx ▸ h.1 w' (Ne.symm hne))
  have h1 : ¬ Avoid G w x w' := fun ha => h.2 ((h'.1 w hne).of_avoid ha.symm')
  have h2 : Avoid G w' x w := avoid_reach hc hxw (Ne.symm hne) h1
  exact h'.2 ((h.1 w' (Ne.symm hne)).of_avoid h2.symm')

theorem Pend.step {x y w : V} (h : Pend G x w) (hxy : G.Adj x y) (hxw : x ≠ w) : Pend G y w := by
  by_cases hyw : y = w
  · exact hyw ▸ h.1.pend
  · exact ⟨h.1, fun hb => h.2 (hb.of_avoid (.single ⟨hxy.symm, hyw, hxw⟩))⟩

/-- Edges join vertices that hang at the same vertex, or are edges of the central block. -/
theorem pend_edge (hc : G.Connected) {x y w w' : V} (hxy : G.Adj x y) (h : Pend G x w)
    (h' : Pend G y w') : w = w' ∨ (x = w ∧ y = w') := by
  by_cases hx : x = w
  · by_cases hy : y = w'
    · exact .inr ⟨hx, hy⟩
    · exact .inl (h.unique hc (h'.step hxy.symm hy))
  · exact .inl ((h.step hxy hx).unique hc h')

theorem ker_perm {σ : Equiv.Perm V} (hσ : ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y) {x : V} :
    Ker G (σ x) ↔ Ker G x := by
  refine ⟨fun h w hw => (big_perm hσ).1 (h (σ w) (σ.injective.ne hw)), fun h w hw => ?_⟩
  obtain ⟨w, rfl⟩ := σ.surjective w
  exact (big_perm hσ).2 (h w fun h => hw (h ▸ rfl))

theorem pend_perm {σ : Equiv.Perm V} (hσ : ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y) {x w : V} :
    Pend G (σ x) (σ w) ↔ Pend G x w := by rw [Pend, Pend, ker_perm hσ, big_perm hσ]

/-- The part that hangs at `w` is connected. -/
theorem pend_connected (hc : G.Connected) {w : V} (hw : Ker G w) :
    (G.induce {x | Pend G x w}).Connected := by
  have key : ∀ x : {x | Pend G x w}, (G.induce {x | Pend G x w}).Reachable x ⟨w, hw.pend⟩ := by
    rintro ⟨x, hx⟩
    by_cases hxw : x = w
    · subst hxw; exact .refl _
    obtain ⟨z, h1, h2⟩ := exists_last hc hxw
    have h3 : ∃ hz : Pend G z w, (G.induce {x | Pend G x w}).Reachable ⟨x, hx⟩ ⟨z, hz⟩ := by
      clear h2
      induction h1 with
      | refl => exact ⟨hx, .refl _⟩
      | tail _ hs ih =>
        obtain ⟨hz, ih⟩ := ih
        exact ⟨hz.step hs.1 hs.2.1, ih.trans (SimpleGraph.Adj.reachable hs.1)⟩
    obtain ⟨hz, h3⟩ := h3
    exact h3.trans (SimpleGraph.Adj.reachable h2)
  exact { preconnected := fun x y => (key x).trans (key y).symm, nonempty := ⟨⟨w, hw.pend⟩⟩ }

/-- The central block is a block. -/
theorem ker_block [Finite V] (hc : G.Connected) {σ : Equiv.Perm V}
    (hσ : ∀ x y, G.Adj (σ x) (σ y) ↔ G.Adj x y) (hf : ∀ v, σ v ≠ v) :
    IsBlock (G.induce {x | Ker G x}) := by
  have hb := hasBig hc hσ hf
  choose π hπ using exists_pend hc hb
  have hπK : ∀ {x}, Ker G x → π x = x := fun h => (hπ _).unique hc h.pend
  obtain ⟨x₀⟩ := hc.nonempty
  refine ⟨⟨⟨π x₀, (hπ x₀).1⟩, ⟨σ (π x₀), (ker_perm hσ).2 (hπ x₀).1⟩, fun h =>
    hf _ (congrArg Subtype.val h).symm⟩, ?_, ?_⟩
  · have key : ∀ x y, Relation.ReflTransGen G.Adj x y →
        (G.induce {x | Ker G x}).Reachable ⟨π x, (hπ x).1⟩ ⟨π y, (hπ y).1⟩ := by
      intro x y h
      induction h with
      | refl => exact .refl _
      | @tail b c _ h ih =>
        refine ih.trans ?_
        rcases pend_edge hc h (hπ b) (hπ c) with h' | ⟨h1, h2⟩
        · have : (⟨π b, (hπ b).1⟩ : {x | Ker G x}) = ⟨π c, (hπ c).1⟩ := Subtype.ext h'
          rw [this]
        · refine SimpleGraph.Adj.reachable ?_
          change G.Adj (π b) (π c)
          rwa [← h1, ← h2]
    refine { preconnected := fun x y => ?_, nonempty := ⟨⟨π x₀, (hπ x₀).1⟩⟩ }
    have := key x.1 y.1 (rtg_of_connected hc _ _)
    have e : ∀ x : {x | Ker G x}, (⟨π x.1, (hπ x.1).1⟩ : {x | Ker G x}) = x := fun x =>
      Subtype.ext (hπK x.2)
    rwa [e, e] at this
  · rintro ⟨w, hw⟩ ⟨⟨x, hx⟩, hxw⟩ ⟨⟨y, hy⟩, hyw⟩
    have hxw' : x ≠ w := fun h => hxw (Subtype.ext h)
    have hyw' : y ≠ w := fun h => hyw (Subtype.ext h)
    have hbx := hx w hxw'.symm
    have hπw : ∀ {z}, Big G w z → π z ≠ w := fun {z} hz h => (hπ z).2 (h ▸ hz)
    have key : ∀ y, Avoid G w x y → ∃ hy : Big G w y,
        ((G.induce {x | Ker G x}).induce {⟨w, hw⟩}ᶜ).Reachable
          ⟨⟨π x, (hπ x).1⟩, fun h => hπw hbx (congrArg Subtype.val h)⟩
          ⟨⟨π y, (hπ y).1⟩, fun h => hπw hy (congrArg Subtype.val h)⟩ := by
      intro y h
      induction h with
      | refl => exact ⟨hbx, .refl _⟩
      | @tail b c _ h ih =>
        obtain ⟨hy, ih⟩ := ih
        refine ⟨hy.of_avoid (.single h), ih.trans ?_⟩
        rcases pend_edge hc h.1 (hπ b) (hπ c) with h' | ⟨h1, h2⟩
        · have : ∀ (a b : {x | Ker G x}) (ha : a ∈ ({⟨w, hw⟩}ᶜ : Set {x | Ker G x}))
            (hb : b ∈ ({⟨w, hw⟩}ᶜ : Set {x | Ker G x})), a = b →
            ((G.induce {x | Ker G x}).induce {⟨w, hw⟩}ᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
            rintro a _ _ _ rfl; exact .refl _
          exact this _ _ _ _ (Subtype.ext h')
        · refine SimpleGraph.Adj.reachable ?_
          change G.Adj (π b) (π c)
          rw [← h1, ← h2]; exact h.1
    obtain ⟨_, h⟩ := key y (hbx.unique (hy w hyw'.symm))
    have : ∀ (a b a' b' : {x | Ker G x}) (ha : a ∈ ({⟨w, hw⟩}ᶜ : Set {x | Ker G x}))
        (hb : b ∈ ({⟨w, hw⟩}ᶜ : Set {x | Ker G x})) (ha' : a' ∈ ({⟨w, hw⟩}ᶜ : Set {x | Ker G x}))
        (hb' : b' ∈ ({⟨w, hw⟩}ᶜ : Set {x | Ker G x})), a = a' → b = b' →
        ((G.induce {x | Ker G x}).induce {⟨w, hw⟩}ᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ →
        ((G.induce {x | Ker G x}).induce {⟨w, hw⟩}ᶜ).Reachable ⟨a', ha'⟩ ⟨b', hb'⟩ := by
      rintro a b _ _ _ _ _ _ rfl rfl h; exact h
    exact this _ _ _ _ _ _ _ _ (Subtype.ext (hπK hx)) (Subtype.ext (hπK hy)) h

end BTW

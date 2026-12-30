/-
Copyright (c) 2026. Released under the Apache 2.0 license.

What is known about the curves of a scene as meridians, and the conditions of a picture that
follow directly: 1 to 11, 14, 16 and 17.
-/
import Class

open Set Topology

namespace DiskGraphs

universe u

variable {S M E : Type u} [TopologicalSpace S] [T2Space S] [TopologicalSpace M]
  [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  {p : E → M} {i : C(S, M)} {A : Finset (DiskVertex i)} {x : DiskVertex i}
  {d : Drawing (DiskVertex i) (deck p)}
  {Φ : OpenPartialHomeomorph (ℝ × ℝ) S} {Φ' : ℝ × ℝ → E} {ξ : ℕ → ℝ} {γ : DiskVertex i → ℝ → S}
  {γ' : DiskVertex i → ℝ → E} {L : DiskVertex i → ℝ} {C C' : Finset (ℕ × ℕ)}
  {v w : DiskVertex i} {z z' : ℕ}

/-- The curves are meridians in the classes `v`, adjacent classes have disjoint curves, and in a
simply connected covering space lifts of two of the curves meet at most once. -/
structure Known (i : C(S, M)) (A : Finset (DiskVertex i)) (d : Drawing (DiskVertex i) (deck p))
    (Φ : OpenPartialHomeomorph (ℝ × ℝ) S) (ξ : ℕ → ℝ) (γ : DiskVertex i → ℝ → S)
    (L : DiskVertex i → ℝ) : Prop where
  mer : ∀ v ∈ A, ∃ m : Meridian i, Quot.mk _ m = v ∧ Turn (γ v) (L v) m.curve
  adj : ∀ v ∈ A, ∀ w ∈ A, (diskGraph i).Adj v w → ∀ s t, γ v s ≠ γ w t
  once : ∀ v ∈ A, ∀ w ∈ A, v ≠ w → ∀ (F : Type u) [TopologicalSpace F] [SimplyConnectedSpace F]
    (q : F → S), IsCoveringMap q → ∀ a b : ℝ → F, Continuous a → Continuous b →
    (∀ t, q (a t) = γ v t) → (∀ t, q (b t) = γ w t) → (range a ∩ range b).Subsingleton
  cls : ∀ v ∈ A, ∀ C z, d.cls v C z = classOf i (crv d Φ ξ γ L C v z '' Ico 0 (L v))
  cls_out : ∀ v ∉ A, ∀ C z, d.cls v C z = none

omit [T2Space S] in
theorem Turn.image {γ : ℝ → S} {L : ℝ} {c : Loop S} (T : Turn γ L c) :
    γ '' Ico 0 L = range c := by
  rw [← T.range_eq]
  ext P
  constructor
  · rintro ⟨t, -, rfl⟩; exact ⟨t, rfl⟩
  · rintro ⟨t, rfl⟩
    refine ⟨t - ⌊t / L⌋ * L, ⟨?_, ?_⟩, ?_⟩
    · have := Int.floor_le (t / L)
      rw [le_div_iff₀ T.pos] at this; linarith
    · have := Int.lt_floor_add_one (t / L)
      rw [div_lt_iff₀ T.pos] at this; linarith
    · have := (show Function.Periodic γ L from T.period).sub_int_mul_eq ⌊t / L⌋ (x := t)
      exact this

omit [T2Space S] [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- Without cuts the curve is the original one. -/
theorem crv_whole (h : ∀ c ∈ C, d.own c.1 ≠ v) : crv d Φ ξ γ L C v z = γ v := by
  funext t; exact drawn_off fun c hc => absurd hc.2.1 (h c hc.1)

omit [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
theorem Known.whole (K : Known i A d Φ ξ γ L) (hv : v ∈ A) (h : ∀ c ∈ C, d.own c.1 ≠ v) :
    d.cls v C z = some v := by
  obtain ⟨m, h1, T⟩ := K.mer v hv
  rw [K.cls v hv, crv_whole h, T.image]
  exact classOf_some.2 ⟨m, rfl, h1⟩

omit [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
theorem Scene.no_chord (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (h : d.Ok C x) :
    ∀ c ∈ C, d.own c.1 ≠ x := fun c hc e =>
  Z.guide_free c.1 (h.chord c hc e).2.1.1 e

omit [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- Condition 10. -/
theorem Known.congr (K : Known i A d Φ ξ γ L) (Z : Scene p i A x d Φ Φ' ξ γ γ' L)
    (h : d.Ok C v) (h' : d.Ok C' v) (e : ∀ c, d.Cap C v z c ↔ d.Cap C' v z' c)
    (j : ∀ c, d.Cap C v z c → (d.Ins c z ↔ d.Ins c z')) : d.cls v C z = d.cls v C' z' := by
  by_cases hv : v ∈ A
  · by_cases vx : v = x
    · subst vx
      rw [K.whole hv (Z.no_chord h), K.whole hv (Z.no_chord h')]
    · have q : crv d Φ ξ γ L C v z = crv d Φ ξ γ L C' v z' :=
        drawn_congr (Z.places v hv vx) h h' e j
      rw [K.cls v hv, K.cls v hv, q]
  · rw [K.cls_out v hv, K.cls_out v hv]

/-- Condition 14. -/
theorem Known.system (K : Known i A d Φ ξ γ L) (Z : Scene p i A x d Φ Φ' ξ γ γ' L)
    (h : d.Ok C v) {a b : DiskVertex i} (ha : d.cls v C z = some a) (hb : d.cls v C z' = some b) :
    Near (diskGraph i) a b := by
  by_cases hv : v ∈ A
  · by_cases vx : v = x
    · subst vx
      rw [K.whole hv (Z.no_chord h)] at ha hb
      exact Or.inl (Option.some_injective _ (ha.symm.trans hb))
    · rw [K.cls v hv] at ha hb
      by_cases s : d.Same C v z z'
      · have q : crv d Φ ξ γ L C v z = crv d Φ ξ γ L C v z' :=
          drawn_same (Z.places v hv vx) h s
        rw [← q, ha] at hb
        exact Or.inl (Option.some_injective _ hb)
      · refine near_of_disjoint ha hb (Set.disjoint_left.2 ?_)
        rintro P ⟨t, ht, rfl⟩ ⟨s', hs', e⟩
        exact drawn_disjoint (Z.places v hv vx) (Z.pos v hv vx) h s ht hs' e.symm
  · rw [K.cls_out v hv] at ha; cases ha

/-- Condition 16. -/
theorem Known.disjoint (K : Known i A d Φ ξ γ L) (Z : Scene p i A x d Φ Φ' ξ γ γ' L)
    (hv : v ∈ A) (hw : w ∈ A) (vx : v ≠ x) (wx : w ≠ x) (vw : v ≠ w) (h : d.Ok C v)
    (h' : d.Ok C w) (D : d.Dj C v z w z') {a b : DiskVertex i} (ha : d.cls v C z = some a)
    (hb : d.cls w C z' = some b) : Near (diskGraph i) a b := by
  rw [K.cls v hv] at ha
  rw [K.cls w hw] at hb
  refine near_of_disjoint ha hb (Set.disjoint_left.2 ?_)
  rintro P ⟨t, ht, rfl⟩ ⟨s, hs, e⟩
  exact Z.dj hv vx hw wx vw h h' D ht hs e.symm

/-- The curve of a region without strands across the guide is disjoint from the guide. -/
theorem Scene.guide_dj (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hp : IsCoveringMap p)
    (hi : IsEmbedding i) (dehn : DiskTheorems i) (hv : v ∈ A) (vx : v ≠ x) (h : d.Ok C v)
    (f : ∀ u, d.Hit v u → d.Surv C u → ¬ d.Same C v z (d.pl u)) {t r : ℝ}
    (ht : t ∈ Icc 0 (L v)) (hr : r ∈ Icc 0 (L x)) : crv d Φ ξ γ L C v z t ≠ γ x r := by
  intro e
  have G := Z.good hp hi dehn hv vx h (z := z)
  obtain ⟨g, hg⟩ := exists_deck hp (e := γ' x r) (e' := crv' d Φ' ξ γ' L C v z t)
    (by rw [Z.guide_lift, G.lift t ht, e])
  obtain ⟨u, a, b, c, -⟩ := (Z.guide_mem hp hi dehn hv vx h g hr).1 ⟨t, ht, hg.symm⟩
  exact f u a b c

/-- Condition 17. -/
theorem Known.off (K : Known i A d Φ ξ γ L) (Z : Scene p i A x d Φ Φ' ξ γ γ' L)
    (hp : IsCoveringMap p) (hi : IsEmbedding i) (dehn : DiskTheorems i) (hx : x ∈ A) (hv : v ∈ A)
    (h : d.Ok C v) (f : ∀ u, d.Hit v u → d.Surv C u → ¬ d.Same C v z (d.pl u))
    {a : DiskVertex i} (ha : d.cls v C z = some a) : Near (diskGraph i) x a := by
  by_cases vx : v = x
  · subst vx
    rw [K.whole hv (Z.no_chord h)] at ha
    exact Or.inl (Option.some_injective _ ha)
  · rw [K.cls v hv] at ha
    obtain ⟨m, h1, T⟩ := K.mer x hx
    refine near_of_disjoint (classOf_some.2 ⟨m, T.image.symm, h1⟩) ha (Set.disjoint_left.2 ?_)
    rintro P ⟨r, hr, rfl⟩ ⟨t, ht, e⟩
    exact Z.guide_dj hp hi dehn hv vx h f (Ico_subset_Icc_self ht) (Ico_subset_Icc_self hr) e

omit [T2Space S] [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- Condition 7. -/
theorem Scene.cr_inj (Z : Scene p i A x d Φ Φ' ξ γ γ' L) {s t s' t' : ℕ} (h : d.Cr v w s t)
    (h' : d.Cr v w s' t') : s = s' ↔ t = t' := by
  obtain ⟨⟨hv, hw, vx, wx, -⟩, -, -, a, b, e⟩ := (Z.cr _ _ _ _).1 h
  obtain ⟨-, -, -, a', b', e'⟩ := (Z.cr _ _ _ _).1 h'
  constructor
  · rintro rfl
    exact_mod_cast (Z.pos w hw wx).inj ⟨Nat.cast_nonneg _, b⟩ ⟨Nat.cast_nonneg _, b'⟩
      (e.symm.trans e')
  · rintro rfl
    exact_mod_cast (Z.pos v hv vx).inj ⟨Nat.cast_nonneg _, a⟩ ⟨Nat.cast_nonneg _, a'⟩
      (e.trans e'.symm)

omit [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E] in
/-- Condition 9. -/
theorem Known.guide_adj (K : Known i A d Φ ξ γ L) (Z : Scene p i A x d Φ Φ' ξ γ γ' L)
    (hx : x ∈ A) {u : ℕ} (hu : u < d.N) : ¬ (diskGraph i).Adj x (d.own u) := by
  intro h
  have hv := Z.own_mem u hu
  have vx := Z.guide_free u hu
  have cu := (Z.pos _ hv vx).coord u hu
  refine K.adj x hx _ hv h (ξ u) (d.pl u) ?_
  rw [(Z.guide _ cu).1, (Z.at_hit hv vx ⟨hu, rfl⟩).2.1]

end DiskGraphs

/-
Copyright (c) 2026. Released under the Apache 2.0 license.

Condition 23 of a picture: a trivial curve bounds a disk on the surface.
-/
import Pair
import Inside

open Set Topology

namespace DiskGraphs

universe u

variable {S M E F : Type u} [TopologicalSpace S] [T2Space S] [TopologicalSpace M]
  [TopologicalSpace E] [T2Space E] [SimplyConnectedSpace E] [LocallyPathConnectedSpace E]
  [TopologicalSpace F] [SimplyConnectedSpace F] [LocallyPathConnectedSpace F]
  {p : E → M} {i : C(S, M)} {A : Finset (DiskVertex i)} {x : DiskVertex i}
  {d : Drawing (DiskVertex i) (deck p)}
  {Φ : OpenPartialHomeomorph (ℝ × ℝ) S} {Φ' : ℝ × ℝ → E} {ξ : ℕ → ℝ} {γ : DiskVertex i → ℝ → S}
  {γ' : DiskVertex i → ℝ → E} {L : DiskVertex i → ℝ} {C : Finset (ℕ × ℕ)}
  {v w : DiskVertex i} {z z' : ℕ} {q : F → S} {ΦF : ℝ × ℝ → F}

/-- The height of a cap over a hit under it. -/
theorem Scene.capH_at (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hv : v ∈ A) (vx : v ≠ x)
    (h : d.Ok C v) {c : ℕ × ℕ} (hc : d.Cap C v z c) {r : ℝ} (hr : r ∈ Ioo (ξ c.1) (ξ c.2)) :
    ((d.Above c z ∧ 1 / 2 < capH d ξ z c r ∧ capH d ξ z c r < 1) ∨
      (¬ d.Above c z ∧ capH d ξ z c r < -(1 / 2) ∧ -1 < capH d ξ z c r)) ∧
    ∃ t ∈ Ico 0 (L v), t ∈ Cut d z c ∧ crv d Φ ξ γ L C v z t = Φ (r, capH d ξ z c r) := by
  have P := Z.places v hv vx
  have Q := Z.pos v hv vx
  have oc : On d C v c := ⟨hc.1, hc.2.1⟩
  obtain ⟨-, -, -, -, -, l, l'⟩ := chord_facts P Q.toTrack h oc
  obtain ⟨y0, y1⟩ := dep_mem (Q.coord _ (l.trans l')).1 (Q.coord _ l').2 hr.1.le hr.2.le
  have y2 : 0 < dep (ξ c.1) (ξ c.2) r := lt_min (by linarith [hr.1]) (by linarith [hr.2])
  refine ⟨?_, ?_⟩
  · unfold capH
    rcases sg_cases (d.Above c z) with ⟨a, b⟩ | ⟨a, b⟩ <;> rw [b]
    · exact Or.inl ⟨a, by linarith, by linarith⟩
    · exact Or.inr ⟨a, by linarith, by linarith⟩
  · obtain ⟨t, ht, mt, e⟩ := capX_surj P Q.toTrack h oc hr
    refine ⟨t, ht, mt, (drawn_cap P h hc (cut_subset z c mt)).trans ?_⟩
    rw [capPath_eq P Q.toTrack h oc, e]; rfl

omit [SimplyConnectedSpace E] [T2Space E] [LocallyPathConnectedSpace E] in
/-- Where the fiber through a hit of another curve meets the curve of a region. -/
theorem Scene.fib_on (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hv : v ∈ A) (vx : v ≠ x)
    (vw : v ≠ w) (h : d.Ok C v) {u : ℕ} (hu : d.Hit w u) {y : ℝ} (hy : |y| < 2)
    (e : Φ (ξ u, y) ∈ crv d Φ ξ γ L C v z '' Ico 0 (L v)) :
    ∃ c, d.Cap C v z c ∧ Drawing.Und c u ∧ y = capH d ξ z c (ξ u) := by
  have P := Z.places v hv vx
  have Q := Z.pos v hv vx
  obtain ⟨t, ht, e⟩ := e
  have ms : (ξ u, y) ∈ Strip := ⟨Q.coord u hu.1, (abs_lt.1 hy).1, (abs_lt.1 hy).2⟩
  rcases drawn_strip P Q h (Ico_subset_Icc_self ht) ms e with ⟨c, hc, mc, a, b, y', -⟩ |
    ⟨-, u', hu', -, qe, -⟩
  · refine ⟨c, hc, ?_, y'⟩
    obtain ⟨-, h1, h2, -⟩ := h.chord c hc.1 hc.2.1
    have n1 : u ≠ c.1 := fun r => vw (by rw [← h1.2, ← hu.2, r])
    have n2 : u ≠ c.2 := fun r => vw (by rw [← h2.2, ← hu.2, r])
    have a : ξ c.1 ≤ ξ u := a
    have b : ξ u ≤ ξ c.2 := b
    constructor
    · by_contra k
      have := Q.coord_lt _ _ (lt_of_le_of_ne (not_lt.1 k) n1) h1.1
      linarith
    · by_contra k
      have := Q.coord_lt _ _ (lt_of_le_of_ne (not_lt.1 k) n2.symm) hu.1
      linarith
  · have : ξ u = ξ u' := congrArg Prod.fst qe
    have : u = u' := by
      rcases lt_trichotomy u u' with k | k | k
      · exact absurd this (Q.coord_lt _ _ k hu'.1).ne
      · exact k
      · exact absurd this (Q.coord_lt _ _ k hu.1).ne'
    exact absurd (hu'.2.symm.trans (this ▸ hu.2)) vw

/-- Where an original curve meets the curve of a region. -/
theorem Scene.whole_on (Z : Scene p i A x d Φ Φ' ξ γ γ' L) (hv : v ∈ A) (vx : v ≠ x)
    (hw : w ∈ A) (wx : w ≠ x) (vw : v ≠ w) (h : d.Ok C v) {e : ℝ} (he : e ∈ Icc 0 (L w))
    (m : γ w e ∈ crv d Φ ξ γ L C v z '' Ico 0 (L v)) :
    (∃ a b : ℕ, e = b ∧ d.Cr v w a b ∧ d.Same C v z a) ∨
    (∃ c u, d.Cap C v z c ∧ d.Hit w u ∧ Drawing.Und c u ∧ |e - d.pl u| < 1 ∧
      sg (d.up u) * (e - d.pl u) = capH d ξ z c (ξ u)) := by
  have Q := Z.pos v hv vx
  have main : ∀ e ∈ Ico 0 (L w), γ w e ∈ crv d Φ ξ γ L C v z '' Ico 0 (L v) →
      (∃ a b : ℕ, e = b ∧ d.Cr v w a b ∧ d.Same C v z a) ∨
      (∃ c u, d.Cap C v z c ∧ d.Hit w u ∧ Drawing.Und c u ∧ |e - d.pl u| < 1 ∧
        sg (d.up u) * (e - d.pl u) = capH d ξ z c (ξ u)) := by
    rintro e he ⟨t, ht, k⟩
    rcases Z.meet_whole hv vx hw wx vw h ht he k with ⟨a, b, -, b1, c, f⟩ |
      ⟨c, u, -, -, hu, -, small⟩
    · exact Or.inl ⟨a, b, b1, c, f⟩
    · have ab : |sg (d.up u) * (e - d.pl u)| = |e - d.pl u| := by
        rw [abs_mul, Scene.sg_abs, one_mul]
      obtain ⟨c, hc, un, y⟩ := Z.fib_on (z := z) hv vx vw h hu (y := sg (d.up u) * (e - d.pl u))
        (by rw [ab]; linarith) (by
          rw [← (Z.fib hw wx hu (by linarith)).1]; exact ⟨t, ht, k⟩)
      refine Or.inr ⟨c, u, hc, hu, un, ?_, y⟩
      rw [← ab, y, abs_lt]
      have := (Z.capH_at hv vx h hc (r := ξ u) ⟨Q.coord_lt _ _ un.1 hu.1,
        Q.coord_lt _ _ un.2 (h.chord c hc.1 hc.2.1).2.2.1.1⟩).1
      rcases this with ⟨-, a, b⟩ | ⟨-, a, b⟩ <;> constructor <;> linarith
  rcases eq_or_lt_of_le he.2 with k | k
  · -- the base point of the curve
    have w0 : γ w e = γ w 0 := by rw [k, ← (Z.pos w hw wx).closed]
    rw [w0] at m
    rcases main 0 ⟨le_rfl, (Z.pos w hw wx).len⟩ m with ⟨a, b, b0, c, -⟩ | ⟨c, u, -, hu, -, small, -⟩
    · have : b = 0 := by exact_mod_cast b0.symm
      subst this
      have := ((Z.cr _ _ _ _).1 c).2.2.1
      omega
    · obtain ⟨m1, m2⟩ := (Z.places w hw wx).mod u hu
      have : (4 : ℝ) ≤ d.pl u := by exact_mod_cast (by omega : 4 ≤ d.pl u)
      have := (abs_lt.1 small).1
      linarith
  · exact main e ⟨he.1, k⟩ m

/-- An arc of a curve and a path in the strip with the same ends do not lie in one disk. -/
theorem Known.no_disk (K : Known i A d Φ ξ γ L) (Z : Scene p i A x d Φ Φ' ξ γ γ' L)
    (hx : x ∈ A) (hq : IsCoveringMap q) (cF : ContinuousOn ΦF Strip)
    (lF : ∀ r ∈ Strip, q (ΦF r) = Φ r) (hw : w ∈ A) (wx : w ≠ x) {U : Set S} {σ : S → F}
    (cσ : ContinuousOn σ U) (lσ : ∀ P ∈ U, q (σ P) = P) {a b : ℕ} (ha : d.Hit w a)
    (hb : d.Hit w b) (ab : a ≠ b) {η : ℝ → ℝ} (cη : Continuous η) {e₁ e₂ : ℝ} (e12 : e₁ ≤ e₂)
    (h1 : sg (d.up a) * (e₁ - d.pl a) = η (ξ a)) (h2 : sg (d.up b) * (e₂ - d.pl b) = η (ξ b))
    (s1 : |e₁ - d.pl a| < 2) (s2 : |e₂ - d.pl b| < 2) (inU : ∀ e ∈ Icc e₁ e₂, γ w e ∈ U)
    (st : ∀ r ∈ uIcc (ξ a) (ξ b), |η r| < 2) (inU' : ∀ r ∈ uIcc (ξ a) (ξ b), Φ (r, η r) ∈ U) :
    False := by
  have Q := Z.pos w hw wx
  have m1 := Q.coord a ha.1
  have m2 := Q.coord b hb.1
  have pw : γ w e₁ = Φ (ξ a, η (ξ a)) := by rw [← h1]; exact (Z.fib hw wx ha s1).1
  have pw' : γ w e₂ = Φ (ξ b, η (ξ b)) := by rw [← h2]; exact (Z.fib hw wx hb s2).1
  have strip : ∀ r ∈ uIcc (ξ a) (ξ b), (r, η r) ∈ Strip := by
    intro r hr
    refine ⟨?_, abs_lt.1 (st r hr)⟩
    rcases le_total (ξ a) (ξ b) with k | k
    · rw [uIcc_of_le k] at hr; exact ⟨m1.1.trans_le hr.1, hr.2.trans_lt m2.2⟩
    · rw [uIcc_of_ge k] at hr; exact ⟨m2.1.trans_le hr.1, hr.2.trans_lt m1.2⟩
  obtain ⟨α, hα⟩ := exists_deck hq (e := ΦF (ξ a, η (ξ a))) (e' := σ (Φ (ξ a, η (ξ a)))) (by
    rw [lF _ (strip _ left_mem_uIcc), lσ _ (inU' _ left_mem_uIcc)])
  have along : ∀ r ∈ uIcc (ξ a) (ξ b), σ (Φ (r, η r)) = α • ΦF (r, η r) := by
    refine hq.eqOn_of_comp_eqOn isPreconnected_uIcc ?_ ?_ (fun r hr => ?_) left_mem_uIcc hα.symm
    · refine cσ.comp ?_ inU'
      exact Φ.continuousOn.comp (by fun_prop) fun r hr => by rw [Z.strip]; exact strip r hr
    · exact (continuous_const_smul α).comp_continuousOn (cF.comp (by fun_prop) strip)
    · simp only [Function.comp]
      rw [lσ _ (inU' r hr), deck_proj (p := q), lF _ (strip r hr)]
  obtain ⟨f, cf, f1, lf⟩ := lift_line hq Q.cont e₁ (lσ _ (inU e₁ ⟨le_rfl, e12⟩))
  have eqf : ∀ e ∈ Icc e₁ e₂, f e = σ (γ w e) := by
    refine hq.eqOn_of_comp_eqOn isPreconnected_Icc cf.continuousOn
      (cσ.comp Q.cont.continuousOn inU) (fun e he => ?_) ⟨le_rfl, e12⟩ f1
    simp only [Function.comp]; rw [lf, lσ _ (inU e he)]
  -- down the fibers
  have down : ∀ {u : ℕ} {e : ℝ}, d.Hit w u → |e - d.pl u| < 2 →
      f e = α • ΦF (ξ u, sg (d.up u) * (e - d.pl u)) → f (d.pl u) = α • ΦF (ξ u, 0) := by
    intro u e hu small k
    have mem : ∀ t ∈ Ioo ((d.pl u : ℝ) - 2) (d.pl u + 2), |t - d.pl u| < 2 := fun t ht => by
      rw [abs_lt]; constructor <;> linarith [ht.1, ht.2]
    have := hq.eqOn_of_comp_eqOn (s := Ioo ((d.pl u : ℝ) - 2) (d.pl u + 2)) (g₁ := f)
      (g₂ := fun t => α • ΦF (ξ u, sg (d.up u) * (t - d.pl u))) isPreconnected_Ioo
      cf.continuousOn ((continuous_const_smul α).comp_continuousOn
        (cF.comp (by fun_prop) fun t ht => (Z.fib hw wx hu (mem t ht)).2)) (fun t ht => by
          simp only [Function.comp]
          rw [lf, deck_proj (p := q), lF _ (Z.fib hw wx hu (mem t ht)).2]
          exact (Z.fib hw wx hu (mem t ht)).1) (a := e)
      ⟨by linarith [(abs_lt.1 small).1], by linarith [(abs_lt.1 small).2]⟩ k
    have := this (x := (d.pl u : ℝ)) ⟨by linarith, by linarith⟩
    simpa using this
  have ne : ξ a ≠ ξ b := by
    rcases lt_or_gt_of_ne ab with k | k
    · exact (Q.coord_lt _ _ k hb.1).ne
    · exact (Q.coord_lt _ _ k ha.1).ne'
  refine K.two_points Z hx hq cF lF hw wx cf lf α m1 m2 ne
    (down ha s1 ?_) (down hb s2 ?_)
  · rw [f1, pw, h1]; exact along _ left_mem_uIcc
  · rw [eqf e₂ ⟨e12, le_rfl⟩, pw', h2]; exact along _ right_mem_uIcc

end DiskGraphs

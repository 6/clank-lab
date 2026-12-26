import Hurwitz.Rank

/-! Points in a fibre of `x ↦ (G_j(x))`. -/

open MvPolynomial

namespace Bez

variable {ι κ : Type} [Fintype ι] [Fintype κ] {G : κ → MvPolynomial ι ℂ}

noncomputable instance : IsIntegrallyClosed (AA G) :=
  inferInstanceAs (IsIntegrallyClosed (MvPolynomial ι ℂ))

/-- Evaluation at a point. -/
noncomputable def ev (x : ι → ℂ) : AA G →+* ℂ := (eval x : MvPolynomial ι ℂ →+* ℂ)

lemma ev_algebraMap (x : ι → ℂ) (Q : MvPolynomial κ ℂ) :
    ev (G := G) x (algebraMap _ _ Q) = eval (fun j => eval x (G j)) Q := by
  change eval x (aeval G Q) = _
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add]
  | mul_X p i hp => rw [map_mul, map_mul, hp, aeval_X, map_mul, eval_X]

lemma ev_minpoly {θ : AA G} {x : ι → ℂ} {y : κ → ℂ} (hx : ∀ j, eval x (G j) = y j) :
    ((minpoly (MvPolynomial κ ℂ) θ).map (eval y)).eval (ev x θ) = 0 := by
  have h1 : (ev (G := G) x).comp (algebraMap (MvPolynomial κ ℂ) (AA G)) = eval y := by
    refine RingHom.ext fun Q => ?_
    rw [RingHom.comp_apply, ev_algebraMap]
    exact congrArg (fun y => eval y Q) (funext hx)
  have h2 := congrArg (ev x) (minpoly.aeval (MvPolynomial κ ℂ) θ)
  rw [map_zero, Polynomial.aeval_def, Polynomial.hom_eval₂, h1] at h2
  rw [Polynomial.eval_map]; exact h2

section

variable [Module.Finite (MvPolynomial κ ℂ) (AA G)] [FaithfulSMul (MvPolynomial κ ℂ) (AA G)]

attribute [local instance] FractionRing.liftAlgebra

lemma natDegree_minpoly_le (θ : AA G) : (minpoly (MvPolynomial κ ℂ) θ).natDegree ≤
    Module.finrank (MvPolynomial κ ℂ) (AA G) := by
  have hi : IsIntegral (MvPolynomial κ ℂ) θ := Algebra.IsIntegral.isIntegral _
  have h1 := minpoly.isIntegrallyClosed_eq_field_fractions (FractionRing (MvPolynomial κ ℂ))
    (FractionRing (AA G)) hi
  have h2 : (minpoly (MvPolynomial κ ℂ) θ).natDegree = (minpoly (FractionRing (MvPolynomial κ ℂ))
      (algebraMap (AA G) (FractionRing (AA G)) θ)).natDegree := by
    rw [h1, (minpoly.monic hi).natDegree_map]
  rw [h2, ← IsFractionRing.finrank_eq (MvPolynomial κ ℂ) (FractionRing (MvPolynomial κ ℂ)) (AA G)
    (FractionRing (AA G))]
  have : Module.Finite (FractionRing (MvPolynomial κ ℂ)) (FractionRing (AA G)) := inferInstance
  exact minpoly.natDegree_le _

/-- A primitive integral element. -/
lemma exists_prim : ∃ θ : AA G, (minpoly (MvPolynomial κ ℂ) θ).natDegree =
      Module.finrank (MvPolynomial κ ℂ) (AA G) ∧
    ∃ δ : MvPolynomial κ ℂ, δ ≠ 0 ∧ ∀ y, eval y δ ≠ 0 →
      ((minpoly (MvPolynomial κ ℂ) θ).map (eval y)).Separable := by
  let B := MvPolynomial κ ℂ
  let F := FractionRing B
  let L := FractionRing (AA G)
  have hfin : Module.Finite F L := inferInstance
  obtain ⟨t, ht⟩ := Field.exists_primitive_element F L
  have halg : IsAlgebraic B t :=
    (IsFractionRing.isAlgebraic_iff B F L).2 (Algebra.IsAlgebraic.isAlgebraic t)
  obtain ⟨s, hs, hint⟩ := halg.exists_integral_multiple
  have hint' : IsIntegral (AA G) (s • t) := hint.tower_top
  obtain ⟨θ, hθ⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint'
  have hi : IsIntegral B θ := Algebra.IsIntegral.isIntegral _
  have h1 : minpoly F (algebraMap (AA G) L θ) = (minpoly B θ).map (algebraMap B F) :=
    minpoly.isIntegrallyClosed_eq_field_fractions F L hi
  have hsF : algebraMap B F s ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective B F)]; exact hs
  have hst : algebraMap (AA G) L θ = algebraMap B F s • t := by
    rw [hθ, algebraMap_smul]
  have htop : IntermediateField.adjoin F {algebraMap (AA G) L θ} = ⊤ := by
    rw [eq_top_iff, ← ht, IntermediateField.adjoin_simple_le_iff]
    have h2 := IntermediateField.smul_mem (IntermediateField.adjoin F {algebraMap (AA G) L θ})
      (x := (algebraMap B F s)⁻¹) (IntermediateField.mem_adjoin_simple_self F (algebraMap (AA G) L θ))
    rwa [hst, smul_smul, inv_mul_cancel₀ hsF, one_smul, ← hst] at h2
  refine ⟨θ, ?_, ?_⟩
  · rw [← (minpoly.monic hi).natDegree_map (algebraMap B F), ← h1,
      ← IsFractionRing.finrank_eq B F (AA G) L]
    have h3 := IntermediateField.adjoin.finrank (K := F) (x := algebraMap (AA G) L θ)
      (Algebra.IsIntegral.isIntegral _)
    rw [← h3, htop, IntermediateField.finrank_top']
  · have hsep : (minpoly F (algebraMap (AA G) L θ)).Separable := Algebra.IsSeparable.isSeparable F _
    rw [h1] at hsep
    obtain ⟨a, b, hab⟩ := hsep
    obtain ⟨s₁, hs₁, h4⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) a
    obtain ⟨s₂, hs₂, h5⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors B) b
    set a₀ := IsLocalization.integerNormalization (nonZeroDivisors B) a
    set b₀ := IsLocalization.integerNormalization (nonZeroDivisors B) b
    set μ := minpoly B θ
    have h6 : Polynomial.C s₂ * a₀ * μ + Polynomial.C s₁ * b₀ * μ.derivative =
        Polynomial.C (s₁ * s₂) := by
      apply Polynomial.map_injective _ (IsFractionRing.injective B F)
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, h4, h5]
      have h7 : ∀ (r : B) (p : Polynomial F), r • p = Polynomial.C (algebraMap B F r) * p := by
        intro r p
        rw [← Polynomial.smul_eq_C_mul, algebraMap_smul]
      change _ * (s₁ • a) * _ + _ * (s₂ • b) * _ = _
      rw [h7, h7, map_mul, map_mul, ← mul_one (Polynomial.C _ * Polynomial.C _), ← hab,
        Polynomial.derivative_map]
      ring
    refine ⟨s₁ * s₂, mul_ne_zero (nonZeroDivisors.ne_zero hs₁) (nonZeroDivisors.ne_zero hs₂),
      fun y hy => ?_⟩
    have h8 := congrArg (Polynomial.map (eval y)) h6
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      ← Polynomial.derivative_map] at h8
    set c := eval y (s₁ * s₂)
    refine ⟨Polynomial.C c⁻¹ * (Polynomial.C (eval y s₂) * a₀.map (eval y)),
      Polynomial.C c⁻¹ * (Polynomial.C (eval y s₁) * b₀.map (eval y)), ?_⟩
    rw [mul_assoc (Polynomial.C c⁻¹), mul_assoc (Polynomial.C c⁻¹), ← mul_add, h8, ← Polynomial.C_mul, inv_mul_cancel₀ hy, Polynomial.C_1]

/-- Every root of the specialized minimal polynomial comes from a point of the fibre. -/
lemma exists_point (θ : AA G) (y : κ → ℂ) {t : ℂ}
    (ht : ((minpoly (MvPolynomial κ ℂ) θ).map (eval y)).eval t = 0) :
    ∃ x : ι → ℂ, (∀ j, eval x (G j) = y j) ∧ ev x θ = t := by
  let B := MvPolynomial κ ℂ
  let φ : Polynomial B →ₐ[B] AA G := Polynomial.aeval θ
  let _ : Algebra (Polynomial B) (AA G) := φ.toRingHom.toAlgebra
  have : IsScalarTower B (Polynomial B) (AA G) := IsScalarTower.of_algebraMap_eq fun b =>
    (φ.commutes b).symm
  have : Algebra.IsIntegral (Polynomial B) (AA G) := ⟨fun a =>
    (Algebra.IsIntegral.isIntegral (R := B) a).tower_top⟩
  let ψ : Polynomial B →+* ℂ := Polynomial.eval₂RingHom (eval y) t
  have hψC : ∀ b : B, ψ (Polynomial.C b) = eval y b := fun b => Polynomial.eval₂_C _ _
  have hψX : ψ Polynomial.X = t := Polynomial.eval₂_X _ _
  have hψ : Function.Surjective ψ := fun z => ⟨Polynomial.C (C z), (hψC _).trans (eval_C z)⟩
  have hmax : (RingHom.ker ψ).IsMaximal := RingHom.ker_isMaximal_of_surjective ψ hψ
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := AA G) (RingHom.ker ψ) (by
    intro p hp
    have h1 : Polynomial.aeval θ p = 0 := hp
    obtain ⟨q, rfl⟩ := minpoly.isIntegrallyClosed_dvd (Algebra.IsIntegral.isIntegral (R := B) θ) h1
    rw [RingHom.mem_ker, map_mul]
    have : ψ (minpoly B θ) = 0 := by
      rw [← ht, Polynomial.eval_map]; rfl
    rw [this, zero_mul])
  obtain ⟨x, hx⟩ := (isMaximal_iff_eq_vanishingIdeal_singleton (σ := ι) (K := ℂ)
    (I := (Q : Ideal (MvPolynomial ι ℂ)))).1 hQ
  have key : ∀ p : Polynomial B, ψ p = 0 → ev x (φ p) = 0 := by
    intro p hp
    have h1 : p ∈ Q.under (Polynomial B) := by rw [hQP]; exact hp
    have h2 : φ p ∈ Q := h1
    have h3 : (φ p : MvPolynomial ι ℂ) ∈ vanishingIdeal ℂ {x} := by rw [← hx]; exact h2
    have h4 := (mem_vanishingIdeal_singleton_iff x _).1 h3
    have h5 : ∀ q : MvPolynomial ι ℂ, aeval x q = eval x q := fun q => by rw [aeval_def, eval₂_eq_eval_map]; simp
    exact (h5 _).symm.trans h4
  refine ⟨x, fun j => ?_, ?_⟩
  · have h1 := key (Polynomial.C (X j - C (y j))) (by
      refine (hψC _).trans ?_
      rw [map_sub, eval_X, eval_C, sub_self])
    have h2 : φ (Polynomial.C (X j - C (y j))) = algebraMap B (AA G) (X j - C (y j)) :=
      Polynomial.aeval_C _ _
    rw [h2, ev_algebraMap] at h1
    simpa [sub_eq_zero] using h1
  · have h1 := key (Polynomial.X - Polynomial.C (C t)) (by
      refine (map_sub ψ _ _).trans ?_
      rw [hψC, hψX]; exact sub_eq_zero.2 (eval_C t).symm)
    have h2 : φ (Polynomial.X - Polynomial.C (C t)) = θ - algebraMap B (AA G) (C t) := by
      simp only [φ, map_sub, Polynomial.aeval_X, Polynomial.aeval_C]
    rw [h2, map_sub, ev_algebraMap, eval_C] at h1
    exact sub_eq_zero.1 h1

/-- At most `rank` points in a fibre. -/
lemma card_fiber_le (y : κ → ℂ) (s : Finset (ι → ℂ)) (hs : ∀ x ∈ s, ∀ j, eval x (G j) = y j) :
    s.card ≤ Module.finrank (MvPolynomial κ ℂ) (AA G) := by
  classical
  -- a linear form separating the points
  let P : MvPolynomial ι ℂ := ∏ p ∈ s.offDiag, ∑ i, X i * C (p.1 i - p.2 i)
  have hP : P ≠ 0 := by
    refine Finset.prod_ne_zero_iff.2 fun p hp h0 => ?_
    refine (Finset.mem_offDiag.1 hp).2.2 (funext fun i => ?_)
    have := congrArg (eval (Pi.single i 1)) h0
    simp only [map_sum, map_mul, eval_X, eval_C, map_zero] at this
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)] at this
    simpa [sub_eq_zero] using this
  obtain ⟨a, ha⟩ : ∃ a, eval a P ≠ 0 := by
    by_contra h
    push Not at h
    exact hP (MvPolynomial.funext fun x => by rw [h x, map_zero])
  let θ : AA G := mk (∑ i, C (a i) * X i)
  have hθ : ∀ x, ev x θ = ∑ i, a i * x i := fun x => by
    change eval x (∑ i, C (a i) * X i) = _
    simp
  have hinj : Set.InjOn (fun x => ev x θ) (s : Set (ι → ℂ)) := by
    intro x hx x' hx' h
    by_contra hne
    have h1 : eval a P = 0 := by
      rw [map_prod]
      refine Finset.prod_eq_zero (i := (x, x')) (Finset.mem_offDiag.2 ⟨hx, hx', hne⟩) ?_
      have h' : ev x θ = ev x' θ := h
      rw [hθ, hθ] at h'
      simp only [map_sum, map_mul, eval_X, eval_C, mul_sub, Finset.sum_sub_distrib]
      rw [h', sub_self]
    exact ha h1
  set μ := (minpoly (MvPolynomial κ ℂ) θ).map (eval y) with hμ
  have hmon : (minpoly (MvPolynomial κ ℂ) θ).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  have h1 : s.image (fun x => ev x θ) ⊆ μ.roots.toFinset := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hmon.map _).ne_zero]
    exact ev_minpoly (hs x hx)
  calc s.card = (s.image fun x => ev x θ).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ μ.roots.toFinset.card := Finset.card_le_card h1
    _ ≤ μ.roots.card := Multiset.toFinset_card_le _
    _ ≤ μ.natDegree := Polynomial.card_roots' _
    _ = (minpoly (MvPolynomial κ ℂ) θ).natDegree := hmon.natDegree_map _
    _ ≤ _ := natDegree_minpoly_le θ

/-- Generic fibres have at least `rank` points. -/
lemma exists_generic_points : ∃ δ : MvPolynomial κ ℂ, δ ≠ 0 ∧ ∀ y, eval y δ ≠ 0 →
    ∃ x : Fin (Module.finrank (MvPolynomial κ ℂ) (AA G)) → ι → ℂ, Function.Injective x ∧
      ∀ i j, eval (x i) (G j) = y j := by
  classical
  obtain ⟨θ, hdeg, δ, hδ, hsep⟩ := exists_prim (G := G)
  refine ⟨δ, hδ, fun y hy => ?_⟩
  have hmon : (minpoly (MvPolynomial κ ℂ) θ).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral _)
  set μ := (minpoly (MvPolynomial κ ℂ) θ).map (eval y) with hμ
  have h1 : μ.roots.toFinset.card = Module.finrank (MvPolynomial κ ℂ) (AA G) := by
    rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots (hsep y hy)),
      Polynomial.splits_iff_card_roots.1 (IsAlgClosed.splits _), hmon.natDegree_map, hdeg]
  have h2 : ∀ t : μ.roots.toFinset, ∃ x : ι → ℂ, (∀ j, eval x (G j) = y j) ∧ ev x θ = t := fun t =>
    exists_point θ y (Polynomial.isRoot_of_mem_roots (Multiset.mem_toFinset.1 t.2))
  choose x hx hxt using h2
  let e := (Finset.equivFinOfCardEq h1).symm
  refine ⟨fun i => x (e i), fun i j hij => ?_, fun i j => hx _ j⟩
  exact e.injective (Subtype.ext (by rw [← hxt (e i), ← hxt (e j)]; exact congrArg (fun z => ev z θ) hij))

end

end Bez

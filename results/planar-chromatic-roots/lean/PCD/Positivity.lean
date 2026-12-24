import Mathlib

/-!
# A Perron–Frobenius lemma for nonnegative pairings

If `C * M ^ N * B` has nonnegative entries for every `N`, with `C` and `B` invertible, then every
complex eigenvalue `z` of the real matrix `M` is bounded in modulus by a real eigenvalue.
-/

set_option linter.unusedSimpArgs false

namespace PCD

open Matrix Filter Topology

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrices that pair nonnegatively after multiplication by any power of `M`, together with
everything needed to be closed under products: the closed cone spanned by the powers of `M`. -/
noncomputable def cone (M : Matrix n n ℝ) : Subsemiring (Matrix n n ℝ) :=
  (Algebra.adjoin NNReal {M}).toSubsemiring.topologicalClosure

lemma self_mem_cone (M : Matrix n n ℝ) : M ∈ cone M :=
  Subsemiring.le_topologicalClosure _ (Algebra.subset_adjoin rfl)

lemma smul_one_mem_cone (M : Matrix n n ℝ) {r : ℝ} (hr : 0 ≤ r) :
    r • (1 : Matrix n n ℝ) ∈ cone M := by
  apply Subsemiring.le_topologicalClosure
  have h1 := (Algebra.adjoin NNReal {M}).smul_mem
    (Algebra.adjoin NNReal {M}).one_mem (r.toNNReal)
  have e : r.toNNReal • (1 : Matrix n n ℝ) = r • (1 : Matrix n n ℝ) := by
    rw [NNReal.smul_def, Real.coe_toNNReal r hr]
  rw [e] at h1
  exact h1

lemma isClosed_cone (M : Matrix n n ℝ) : IsClosed (cone M : Set (Matrix n n ℝ)) :=
  Subsemiring.isClosed_topologicalClosure _

lemma nonneg_of_mem_cone {C M B : Matrix n n ℝ} (h : ∀ N i j, 0 ≤ (C * M ^ N * B) i j)
    {A : Matrix n n ℝ} (hA : A ∈ cone M) (i j : n) : 0 ≤ (C * A * B) i j := by
  have hcl : IsClosed {A : Matrix n n ℝ | 0 ≤ (C * A * B) i j} := by
    apply isClosed_le continuous_const
    exact ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).matrix_elem i j
  refine closure_minimal ?_ hcl hA
  intro A hA
  have hA' : A ∈ Algebra.adjoin NNReal {M} := hA
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hA'
  obtain ⟨p, rfl⟩ := hA'
  simp only [Set.mem_ofPred_eq]
  change 0 ≤ (C * (Polynomial.aeval M p) * B) i j
  rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
  refine Finset.sum_nonneg fun N _ => ?_
  have : (C * (p.coeff N • M ^ N) * B) i j = (p.coeff N : ℝ) * (C * M ^ N * B) i j := by
    rw [show (p.coeff N • M ^ N : Matrix n n ℝ) = (p.coeff N : ℝ) • M ^ N from rfl]
    simp [Matrix.mul_smul, Matrix.smul_mul]
  rw [this]
  exact mul_nonneg (p.coeff N).2 (h N i j)

/-- Resolvent step: if `S` is a right inverse of `s₀ - M` in the cone, then so is the inverse of
`s - M` for `s` slightly smaller. -/
lemma geom_mem_cone {M A : Matrix n n ℝ} (hA : A ∈ cone M) (h1 : ‖A‖ < 1) :
    ∃ T ∈ cone M, T * (1 - A) = 1 := by
  refine ⟨∑' k : ℕ, A ^ k, ?_, geom_series_mul_neg A h1⟩
  have hs : Summable fun k : ℕ => A ^ k := summable_geometric_of_norm_lt_one h1
  refine (isClosed_cone M).mem_of_tendsto hs.hasSum.tendsto_sum_nat (Eventually.of_forall ?_)
  intro N
  exact Subsemiring.sum_mem _ fun k _ => Subsemiring.pow_mem _ hA k

lemma step_down {M : Matrix n n ℝ} {s₀ s : ℝ} {S : Matrix n n ℝ} (hS : S ∈ cone M)
    (hinv : S * (s₀ • (1 : Matrix n n ℝ) - M) = 1) (hs : s ≤ s₀) (hlt : (s₀ - s) * ‖S‖ < 1) :
    ∃ T ∈ cone M, T * (s • (1 : Matrix n n ℝ) - M) = 1 := by
  have hA : (s₀ - s) • S ∈ cone M := by
    have := Subsemiring.mul_mem _ (smul_one_mem_cone M (sub_nonneg.2 hs)) hS
    simpa using this
  have hn : ‖(s₀ - s) • S‖ < 1 := by
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hs)]; exact hlt
  obtain ⟨T, hT, hT1⟩ := geom_mem_cone hA hn
  refine ⟨T * S, Subsemiring.mul_mem _ hT hS, ?_⟩
  have : S * (s • (1 : Matrix n n ℝ) - M) = 1 - (s₀ - s) • S := by
    have e : s • (1 : Matrix n n ℝ) - M = (s₀ • (1 : Matrix n n ℝ) - M) - (s₀ - s) • 1 := by
      module
    rw [e, mul_sub, hinv]; simp
  rw [mul_assoc, this, hT1]

/-- If no real number `≥ R` is an eigenvalue, the resolvent at `R` lies in the cone. -/
lemma resolvent_mem_cone (M : Matrix n n ℝ) {R : ℝ}
    (hdet : ∀ s : ℝ, R ≤ s → IsUnit (s • (1 : Matrix n n ℝ) - M).det) :
    ∃ T ∈ cone M, T * (R • (1 : Matrix n n ℝ) - M) = 1 := by
  set b : ℝ := max R (‖M‖ + 1) with hb
  have hb0 : 0 < b := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hRb : R ≤ b := le_max_left _ _
  -- the start
  have start : ∃ T ∈ cone M, T * (b • (1 : Matrix n n ℝ) - M) = 1 := by
    have hA : b⁻¹ • M ∈ cone M := by
      have := Subsemiring.mul_mem _ (smul_one_mem_cone M (inv_nonneg.2 hb0.le)) (self_mem_cone M)
      simpa using this
    have hn : ‖b⁻¹ • M‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hb0.le), inv_mul_lt_one₀ hb0]
      exact lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    obtain ⟨T, hT, hT1⟩ := geom_mem_cone hA hn
    refine ⟨T * (b⁻¹ • 1), Subsemiring.mul_mem _ hT (smul_one_mem_cone M (inv_nonneg.2 hb0.le)), ?_⟩
    rw [mul_assoc]
    have : (b⁻¹ • (1 : Matrix n n ℝ)) * (b • (1 : Matrix n n ℝ) - M) = 1 - b⁻¹ • M := by
      rw [mul_sub, smul_mul_smul_comm, inv_mul_cancel₀ hb0.ne', smul_mul_assoc, one_mul, one_mul,
        one_smul]
    rw [this, hT1]
  -- a uniform bound for the resolvent
  have hcont : ContinuousOn (fun s : ℝ => (s • (1 : Matrix n n ℝ) - M)⁻¹) (Set.Icc R b) := by
    intro s hs
    have h1 : Continuous fun s : ℝ => s • (1 : Matrix n n ℝ) - M := by fun_prop
    have h2 : ContinuousAt (fun s : ℝ => (s • (1 : Matrix n n ℝ) - M)⁻¹) s := by
      simp only [Matrix.inv_def]
      have hd : ContinuousAt (fun s : ℝ => (s • (1 : Matrix n n ℝ) - M).det) s :=
        (h1.matrix_det).continuousAt
      have : ContinuousAt (fun s : ℝ => Ring.inverse (s • (1 : Matrix n n ℝ) - M).det) s := by
        simp only [Ring.inverse_eq_inv']
        exact hd.inv₀ (hdet s hs.1).ne_zero
      exact this.smul (h1.matrix_adjugate).continuousAt
    exact h2.continuousWithinAt
  obtain ⟨K, hK⟩ := (isCompact_Icc.image_of_continuousOn hcont).isBounded.exists_norm_le
  have hK' : ∀ s ∈ Set.Icc R b, ‖(s • (1 : Matrix n n ℝ) - M)⁻¹‖ ≤ K := fun s hs =>
    hK _ ⟨s, hs, rfl⟩
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK' b ⟨hRb, le_rfl⟩)
  set δ : ℝ := 1 / (K + 1) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδK : δ * K < 1 := by
    rw [hδ, one_div, inv_mul_lt_one₀ (by positivity)]; linarith
  have key : ∀ N : ℕ, ∀ s ∈ Set.Icc R b, b - s ≤ N * δ →
      ∃ T ∈ cone M, T * (s • (1 : Matrix n n ℝ) - M) = 1 := by
    intro N
    induction N with
    | zero =>
      intro s hs h
      have : s = b := le_antisymm hs.2 (by simpa using h)
      rw [this]; exact start
    | succ N ih =>
      intro s hs h
      push_cast at h
      set s₀ := min b (s + δ) with hs₀
      have h1 : s ≤ s₀ := le_min hs.2 (by linarith)
      have h2 : s₀ ∈ Set.Icc R b := ⟨hs.1.trans h1, min_le_left _ _⟩
      have h3 : b - s₀ ≤ N * δ := by
        rcases min_choice b (s + δ) with h' | h'
        · rw [hs₀, h']; simp; positivity
        · rw [hs₀, h']; linarith
      obtain ⟨S, hS, hS1⟩ := ih s₀ h2 h3
      have hSe : S = (s₀ • (1 : Matrix n n ℝ) - M)⁻¹ := (Matrix.inv_eq_left_inv hS1).symm
      refine step_down hS hS1 h1 ?_
      have h4 : s₀ - s ≤ δ := by have := min_le_right b (s + δ); linarith
      calc (s₀ - s) * ‖S‖ ≤ δ * K := by
            apply mul_le_mul h4 _ (norm_nonneg _) hδ0.le
            rw [hSe]; exact hK' _ h2
        _ < 1 := hδK
  obtain ⟨N, hN⟩ := exists_nat_ge ((b - R) / δ)
  exact key N R ⟨le_rfl, hRb⟩ (by rwa [div_le_iff₀ hδ0] at hN)

/-- **Positivity lemma.** -/
theorem exists_real_eigenvalue_ge {C M B : Matrix n n ℝ} (hC : IsUnit C.det) (hB : IsUnit B.det)
    (h : ∀ N i j, 0 ≤ (C * M ^ N * B) i j) {z : ℂ} (hz : z ≠ 0) {v : n → ℂ} (hv : v ≠ 0)
    (hMv : (M.map (algebraMap ℝ ℂ)) *ᵥ v = z • v) :
    ∃ s : ℝ, ‖z‖ ≤ s ∧ (s • (1 : Matrix n n ℝ) - M).det = 0 := by
  by_contra hcon
  push Not at hcon
  have hR0 : 0 < ‖z‖ := norm_pos_iff.2 hz
  set R := ‖z‖ with hR
  obtain ⟨T, hT, hT1⟩ := resolvent_mem_cone M (R := R) fun s hs => (hcon s hs).isUnit
  let c : Matrix n n ℝ →+* Matrix n n ℂ := (algebraMap ℝ ℂ).mapMatrix
  have hc : ∀ A : Matrix n n ℝ, c A = A.map (algebraMap ℝ ℂ) := fun _ => rfl
  have hBu : c B * c B⁻¹ = 1 := by rw [← map_mul, Matrix.mul_nonsing_inv _ hB, map_one]
  have hCu : c C⁻¹ * c C = 1 := by rw [← map_mul, Matrix.nonsing_inv_mul _ hC, map_one]
  set w : n → ℂ := c B⁻¹ *ᵥ v with hw
  have hBw : c B *ᵥ w = v := by rw [hw, Matrix.mulVec_mulVec, hBu, Matrix.one_mulVec]
  set u : n → ℂ := c C *ᵥ v with hu
  have hu0 : u ≠ 0 := by
    intro h0
    apply hv
    have : c C⁻¹ *ᵥ u = v := by rw [hu, Matrix.mulVec_mulVec, hCu, Matrix.one_mulVec]
    rw [← this, h0, Matrix.mulVec_zero]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu0
  have hpow : ∀ N : ℕ, c (M ^ N) *ᵥ v = z ^ N • v := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [pow_succ, map_mul, ← Matrix.mulVec_mulVec, hc M, hMv, Matrix.mulVec_smul, ih, smul_smul,
        pow_succ, mul_comm]
  -- the basic inequality
  have hineq : ∀ N : ℕ, R ^ N * ‖u i‖ ≤ ∑ k, (C * M ^ N * B) i k * ‖w k‖ := by
    intro N
    have e : (c (C * M ^ N * B) *ᵥ w) i = z ^ N * u i := by
      rw [map_mul, map_mul, ← Matrix.mulVec_mulVec, hBw, ← Matrix.mulVec_mulVec, hpow,
        Matrix.mulVec_smul]
      rfl
    calc R ^ N * ‖u i‖ = ‖z ^ N * u i‖ := by rw [norm_mul, norm_pow]
      _ = ‖∑ k, (c (C * M ^ N * B)) i k * w k‖ := by rw [← e]; rfl
      _ ≤ ∑ k, ‖(c (C * M ^ N * B)) i k * w k‖ := norm_sum_le _ _
      _ = ∑ k, (C * M ^ N * B) i k * ‖w k‖ := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [norm_mul, hc, Matrix.map_apply]
          simp [abs_of_nonneg (h N i k)]
  -- partial sums of the resolvent
  have htel : ∀ N : ℕ, ∑ k ∈ Finset.range N, (R⁻¹) ^ (k + 1) • M ^ k
      = T - (R⁻¹) ^ N • (T * M ^ N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih]
      have e : M ^ N = T * (R • M ^ N - M ^ (N + 1)) := by
        have : R • M ^ N - M ^ (N + 1) = (R • (1 : Matrix n n ℝ) - M) * M ^ N := by
          rw [sub_mul, smul_mul_assoc, one_mul, pow_succ']
        rw [this, ← mul_assoc, hT1, one_mul]
      have e2 : (R⁻¹) ^ (N + 1) • M ^ N
          = (R⁻¹) ^ N • (T * M ^ N) - (R⁻¹) ^ (N + 1) • (T * M ^ (N + 1)) := by
        conv_lhs => rw [e]
        rw [mul_sub, smul_sub, mul_smul_comm, smul_smul, pow_succ, mul_assoc,
          inv_mul_cancel₀ hR0.ne', mul_one]
      rw [e2]; abel
  have hbound : ∀ N : ℕ, (N : ℝ) * (R⁻¹ * ‖u i‖) ≤ ∑ k, (C * T * B) i k * ‖w k‖ := by
    intro N
    have h1 : ∀ k, ∑ j ∈ Finset.range N, (R⁻¹) ^ (j + 1) * (C * M ^ j * B) i k
        ≤ (C * T * B) i k := by
      intro k
      have e : ∑ j ∈ Finset.range N, (R⁻¹) ^ (j + 1) * (C * M ^ j * B) i k
          = (C * (∑ j ∈ Finset.range N, (R⁻¹) ^ (j + 1) • M ^ j) * B) i k := by
        rw [Finset.mul_sum, Finset.sum_mul, Matrix.sum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp [Matrix.mul_smul, Matrix.smul_mul]
      rw [e, htel]
      have h2 : 0 ≤ (C * (T * M ^ N) * B) i k :=
        nonneg_of_mem_cone h
          (Subsemiring.mul_mem _ hT (Subsemiring.pow_mem _ (self_mem_cone M) N)) i k
      have h3 : (C * (T - (R⁻¹) ^ N • (T * M ^ N)) * B) i k
          = (C * T * B) i k - (R⁻¹) ^ N * (C * (T * M ^ N) * B) i k := by
        simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
      rw [h3]
      have : 0 ≤ (R⁻¹) ^ N := by positivity
      nlinarith [mul_nonneg this h2]
    calc (N : ℝ) * (R⁻¹ * ‖u i‖) = ∑ j ∈ Finset.range N, R⁻¹ ^ (j + 1) * (R ^ j * ‖u i‖) := by
          rw [Finset.sum_congr rfl (g := fun _ => R⁻¹ * ‖u i‖)]
          · simp
          · intro j _
            rw [pow_succ, inv_pow]
            field_simp
      _ ≤ ∑ j ∈ Finset.range N, R⁻¹ ^ (j + 1) * ∑ k, (C * M ^ j * B) i k * ‖w k‖ := by
          gcongr with j _
          exact hineq j
      _ = ∑ k, (∑ j ∈ Finset.range N, R⁻¹ ^ (j + 1) * (C * M ^ j * B) i k) * ‖w k‖ := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
      _ ≤ ∑ k, (C * T * B) i k * ‖w k‖ := by
          gcongr with k _
          exact h1 k
  have hpos : 0 < R⁻¹ * ‖u i‖ := by
    have : 0 < ‖u i‖ := norm_pos_iff.2 hi
    positivity
  obtain ⟨N, hN⟩ := exists_nat_gt ((∑ k, (C * T * B) i k * ‖w k‖) / (R⁻¹ * ‖u i‖))
  rw [div_lt_iff₀ hpos] at hN
  exact absurd (hbound N) (not_le.2 hN)

end PCD

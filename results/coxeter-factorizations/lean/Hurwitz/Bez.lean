import Mathlib

/-! A graded spanning lemma: if homogeneous polynomials `G_j` have only the common zero `0`, then
every polynomial of degree `≤ m` is a combination of products `x^α G^β` with `|α|` bounded and
total degree `≤ m`. -/

open MvPolynomial

namespace Bez

/-- Weighted degree of an exponent. -/
def wt {ι : Type*} [Fintype ι] (w : ι → ℕ) (α : ι →₀ ℕ) : ℕ := ∑ i, w i * α i

lemma wt_add {ι : Type*} [Fintype ι] (w : ι → ℕ) (α β : ι →₀ ℕ) : wt w (α + β) = wt w α + wt w β := by
  simp [wt, mul_add, Finset.sum_add_distrib]

lemma wt_single {ι : Type*} [Fintype ι] (w : ι → ℕ) (i : ι) (k : ℕ) :
    wt w (Finsupp.single i k) = w i * k := by
  classical
  rw [wt, Finset.sum_eq_single i (fun j _ hj => by simp [Finsupp.single_apply, hj.symm]) (by simp)]
  simp

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

lemma hc_mul {g q : MvPolynomial ι ℂ} {D m : ℕ} (hg : g.IsHomogeneous D) :
    homogeneousComponent m (g * q) = if D ≤ m then g * homogeneousComponent (m - D) q else 0 := by
  have h1 : ∀ i, homogeneousComponent m (g * homogeneousComponent i q) =
      if D + i = m then g * homogeneousComponent i q else 0 := fun i => by
    have h := homogeneousComponent_of_mem (m := m)
      ((mem_homogeneousSubmodule _ _).2 (hg.mul (homogeneousComponent_isHomogeneous i q)))
    rw [h]
    simp only [eq_comm]
  conv_lhs => rw [← sum_homogeneousComponent q, Finset.mul_sum, map_sum]
  simp only [h1]
  split_ifs with hD
  · by_cases hr : m - D ∈ Finset.range (q.totalDegree + 1)
    · rw [Finset.sum_eq_single_of_mem _ hr (fun i _ hi => ite_eq_right (by omega)), ite_eq_left (by omega)]
    · rw [Finset.sum_eq_zero fun i hi => ite_eq_right (by rintro h; exact hr (by rwa [show m - D = i by omega]))]
      rw [homogeneousComponent_eq_zero _ _ (by rw [Finset.mem_range] at hr; omega), mul_zero]
  · exact Finset.sum_eq_zero fun i _ => ite_eq_right (by omega)

variable (G : κ → MvPolynomial ι ℂ) (D : κ → ℕ)

/-- The span of `x^α G^β` with `|α| ≤ K` and total degree at most `m`. -/
noncomputable def Sp (K m : ℕ) : Submodule ℂ (MvPolynomial ι ℂ) :=
  Submodule.span ℂ {p | ∃ (α : ι →₀ ℕ) (β : κ →₀ ℕ), wt 1 α ≤ K ∧ wt 1 α + wt D β ≤ m ∧
    p = monomial α 1 * aeval G (monomial β (1 : ℂ))}

variable {G D}

lemma Sp_mono {K m m' : ℕ} (h : m ≤ m') : Sp G D K m ≤ Sp G D K m' :=
  Submodule.span_mono fun _ ⟨α, β, h1, h2, h3⟩ => ⟨α, β, h1, h2.trans h, h3⟩

lemma mul_G_mem {K m : ℕ} {q : MvPolynomial ι ℂ} (hq : q ∈ Sp G D K m) (j : κ) :
    G j * q ∈ Sp G D K (m + D j) := by
  induction hq using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨α, β, h1, h2, rfl⟩ := hp
    refine Submodule.subset_span ⟨α, β + Finsupp.single j 1, h1, ?_, ?_⟩
    · rw [wt_add, wt_single]; omega
    · rw [show monomial (β + Finsupp.single j 1) (1 : ℂ) = monomial β 1 * X j by
        rw [X, monomial_mul_monomial, one_mul], map_mul, aeval_X]; ring
  | zero => rw [mul_zero]; exact Submodule.zero_mem _
  | add p q _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
  | smul r p _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h

lemma wt_one_eq (α : ι →₀ ℕ) : wt 1 α = ∑ i ∈ α.support, α i := by
  rw [wt]; simp only [Pi.one_apply, one_mul]
  exact (Finset.sum_subset (Finset.subset_univ _) (by simp)).symm

lemma exists_bound (hz : ∀ x : ι → ℂ, (∀ j, eval x (G j) = 0) → x = 0) :
    ∃ K, ∀ α : ι →₀ ℕ, K < wt 1 α → monomial α (1 : ℂ) ∈ Ideal.span (Set.range G) := by
  classical
  have h1 : ∀ i, ∃ N, (X i : MvPolynomial ι ℂ) ^ N ∈ Ideal.span (Set.range G) := by
    intro i
    have h : (X i : MvPolynomial ι ℂ) ∈ (Ideal.span (Set.range G)).radical := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ), mem_vanishingIdeal_iff]
      intro x hx
      have hx0 := hz x fun j => by
        have := (mem_zeroLocus_iff.1 hx) (G j) (Ideal.subset_span ⟨j, rfl⟩)
        simpa using this
      simp [hx0]
    exact h
  choose N hN using h1
  refine ⟨∑ i, N i, fun α hα => ?_⟩
  obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, N i < α i := by
    refine Finset.exists_lt_of_sum_lt (hα.trans_eq ?_)
    simp [wt]
  have h2 : monomial α (1 : ℂ) = monomial (α - Finsupp.single i (N i)) 1 * X i ^ N i := by
    rw [X_pow_eq_monomial, monomial_mul_monomial, one_mul]
    congr 1
    rw [tsub_add_cancel_of_le]
    exact Finsupp.single_le_iff.2 hi.le
  rw [h2]
  exact Ideal.mul_mem_left _ _ (hN i)

/-- **Graded spanning.** -/
theorem exists_span (hhom : ∀ j, (G j).IsHomogeneous (D j)) (hD : ∀ j, 0 < D j)
    (hz : ∀ x : ι → ℂ, (∀ j, eval x (G j) = 0) → x = 0) :
    ∃ K, ∀ m, ∀ q : MvPolynomial ι ℂ, q.totalDegree ≤ m → q ∈ Sp G D K m := by
  classical
  obtain ⟨K, hK⟩ := exists_bound hz
  refine ⟨K, fun m => ?_⟩
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    -- monomials are enough
    have key : ∀ α : ι →₀ ℕ, wt 1 α ≤ m → monomial α (1 : ℂ) ∈ Sp G D K m := by
      intro α hα
      rcases le_or_gt (wt 1 α) K with h | h
      · refine Submodule.subset_span ⟨α, 0, h, ?_, by simp⟩
        simpa [wt] using hα
      · obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.1 (hK α h)
        have h1 : monomial α (1 : ℂ) = ∑ j, homogeneousComponent (wt 1 α) (G j * a j) := by
          rw [← map_sum]
          have h2 : (monomial α (1 : ℂ)).IsHomogeneous (wt 1 α) := by
            refine isHomogeneous_monomial _ ?_
            rw [wt_one_eq]; rfl
          rw [show ∑ j, G j * a j = monomial α 1 by rw [← ha]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _]
          exact (homogeneousComponent_eq_self h2).symm
        rw [h1]
        refine Submodule.sum_mem _ fun j _ => ?_
        rw [hc_mul (hhom j)]
        split_ifs with hj
        · have h3 := ih (wt 1 α - D j) (by have := hD j; omega)
            (homogeneousComponent (wt 1 α - D j) (a j))
            (homogeneousComponent_isHomogeneous _ _).totalDegree_le
          exact Sp_mono (by omega) (mul_G_mem h3 j)
        · exact Submodule.zero_mem _
    intro q hq
    rw [q.as_sum]
    refine Submodule.sum_mem _ fun α hα => ?_
    rw [show monomial α (q.coeff α) = q.coeff α • monomial α (1 : ℂ) by rw [smul_monomial]; simp]
    refine Submodule.smul_mem _ _ (key α ?_)
    rw [wt_one_eq]
    exact (le_totalDegree hα).trans hq

end Bez

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Finsupp.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped BigOperators Polynomial
open Polynomial

namespace RadauLP

/-- The quadrature has the pole 1 of weight 1 / M and e interior nodes. -/
structure Inputs (e : ℕ) where
  P : Module.Basis ℕ ℝ ℝ[X]
  degree_P : ∀ l, (P l).degree = l
  normalized : ∀ l, (P l).eval 1 = 1
  node : Fin e → ℝ
  node_interior : ∀ i, node i ∈ Set.Ioo (-1 : ℝ) 1
  weight : Fin e → ℝ
  M : ℝ
  M_pos : 0 < M
  weight_pos : ∀ i, 0 < weight i
  exact_constant : (∑ i, weight i) + 1 / M = 1
  exact_low : ∀ l, 0 < l → l ≤ 2 * e →
    (∑ i, weight i * (P l).eval (node i)) + 1 / M = 0
  test_nonneg : ∀ l, 2 * e < l →
    0 ≤ (∑ i, weight i * (P l).eval (node i)) + 1 / M

namespace Inputs

variable {e : ℕ} (I : Inputs e)

noncomputable def polynomial (f : ℕ →₀ ℝ) : ℝ[X] :=
  ∑ l ∈ f.support, C (f l) * I.P l

noncomputable def value (f : ℕ →₀ ℝ) (t : ℝ) : ℝ :=
  ∑ l ∈ f.support, f l * (I.P l).eval t

noncomputable def quadrature (g : ℝ → ℝ) : ℝ :=
  (∑ i, I.weight i * g (I.node i)) + (1 / I.M) * g 1

noncomputable def test (l : ℕ) : ℝ :=
  I.quadrature (I.P l).eval

def Admissible (f : ℕ →₀ ℝ) : Prop :=
  0 < f 0 ∧ (∀ i, 0 ≤ I.value f (I.node i)) ∧ (∀ l, 2 * e < l → f l ≤ 0)

/-- The spherical-design LP requires nonnegativity throughout the interval. -/
def IntervalAdmissible (f : ℕ →₀ ℝ) : Prop :=
  0 < f 0 ∧
    (∀ t ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ I.value f t) ∧
    (∀ l, 2 * e < l → f l ≤ 0)

theorem admissible_of_interval (f : ℕ →₀ ℝ) (hf : I.IntervalAdmissible f) :
    I.Admissible f :=
  ⟨hf.1, fun i => hf.2.1 _ ⟨(I.node_interior i).1.le, (I.node_interior i).2.le⟩, hf.2.2⟩

noncomputable def objective (f : ℕ →₀ ℝ) : ℝ := I.value f 1 / f 0

theorem eval_polynomial (f : ℕ →₀ ℝ) (t : ℝ) :
    (I.polynomial f).eval t = I.value f t := by
  simp [polynomial, value, Polynomial.eval_finsetSum]

theorem value_one (f : ℕ →₀ ℝ) :
    I.value f 1 = ∑ l ∈ f.support, f l := by
  simp [value, I.normalized]

theorem expand_quadrature (f : ℕ →₀ ℝ) :
    I.quadrature (I.value f) = ∑ l ∈ f.support, f l * I.test l := by
  simp only [test, quadrature, value, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  congr 1
  · apply Finset.sum_congr rfl
    intro l _
    apply Finset.sum_congr rfl
    intro i _
    ring
  · apply Finset.sum_congr rfl
    intro l _
    ring

theorem P_zero : I.P 0 = 1 := by
  have hconst := Polynomial.eq_C_of_natDegree_eq_zero
    (Polynomial.natDegree_eq_of_degree_eq_some (I.degree_P 0))
  have hvalue := I.normalized 0
  rw [hconst, Polynomial.eval_C] at hvalue
  rw [hconst, hvalue, Polynomial.C_1]

theorem test_zero : I.test 0 = 1 := by
  simpa [test, quadrature, I.P_zero] using I.exact_constant

theorem test_small {l : ℕ} (hl : 0 < l) (hcut : l ≤ 2 * e) : I.test l = 0 := by
  simpa [test, quadrature, I.normalized] using I.exact_low l hl hcut

theorem test_large {l : ℕ} (hcut : 2 * e < l) : 0 ≤ I.test l := by
  simpa [test, quadrature, I.normalized] using I.test_nonneg l hcut

theorem sum_zero_row (f : ℕ →₀ ℝ) :
    (∑ l ∈ f.support, if l = 0 then f l else 0) = f 0 := by
  by_cases h : 0 ∈ f.support
  · simp [Finset.sum_ite_eq', h]
  · simp [Finset.sum_ite_eq', h, Finsupp.notMem_support_iff.mp h]

theorem quadrature_le (f : ℕ →₀ ℝ) (hf : I.Admissible f) :
    I.quadrature (I.value f) ≤ f 0 := by
  rw [I.expand_quadrature, ← sum_zero_row f]
  apply Finset.sum_le_sum
  intro l _
  by_cases hl : l = 0
  · simp [hl, I.test_zero]
  · simp only [hl, ite_false]
    by_cases hcut : l ≤ 2 * e
    · rw [I.test_small (Nat.pos_of_ne_zero hl) hcut, mul_zero]
    · exact mul_nonpos_of_nonpos_of_nonneg (hf.2.2 l (lt_of_not_ge hcut))
        (I.test_large (lt_of_not_ge hcut))

/-- Every finite admissible zonal expansion has objective at most M. -/
theorem objective_le (f : ℕ →₀ ℝ) (hf : I.Admissible f) :
    I.objective f ≤ I.M := by
  have hInterior : 0 ≤ ∑ i, I.weight i * I.value f (I.node i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (I.weight_pos i).le (hf.2.1 i)
  have hQ := I.quadrature_le f hf
  unfold quadrature at hQ
  have hpole : (1 / I.M) * I.value f 1 ≤ f 0 := by linarith
  have hval : I.value f 1 ≤ f 0 * I.M := by
    apply (div_le_iff₀ I.M_pos).mp
    simpa [div_eq_mul_inv, mul_comm] using hpole
  exact (div_le_iff₀ hf.1).mpr (by simpa only [mul_comm] using hval)

theorem interval_objective_le (f : ℕ →₀ ℝ) (hf : I.IntervalAdmissible f) :
    I.objective f ≤ I.M :=
  I.objective_le f (I.admissible_of_interval f hf)

/-- A feasible expansion attaining M realizes the maximum over all feasible expansions. -/
theorem maximizes_of_eq (f : ℕ →₀ ℝ) (hf : I.Admissible f)
    (heq : I.objective f = I.M) :
    IsGreatest {r | ∃ g : ℕ →₀ ℝ, I.Admissible g ∧ I.objective g = r} (I.objective f) := by
  refine ⟨⟨f, hf, rfl⟩, ?_⟩
  rintro r ⟨g, hg, rfl⟩
  rw [heq]
  exact I.objective_le g hg

/-- Every interval-admissible expansion attaining M is a maximizer in the LP. -/
theorem interval_maximizes_of_eq (f : ℕ →₀ ℝ) (hf : I.IntervalAdmissible f)
    (heq : I.objective f = I.M) :
    IsGreatest {r | ∃ g : ℕ →₀ ℝ, I.IntervalAdmissible g ∧ I.objective g = r} I.M := by
  refine ⟨⟨f, hf, heq⟩, ?_⟩
  rintro r ⟨g, hg, rfl⟩
  exact I.interval_objective_le g hg

theorem quadrature_exact_of_support (f : ℕ →₀ ℝ)
    (hcut : ∀ l, 2 * e < l → f l = 0) :
    I.quadrature (I.value f) = f 0 := by
  rw [I.expand_quadrature, ← sum_zero_row f]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hl : l = 0
  · simp [hl, I.test_zero]
  · simp only [hl, ite_false]
    by_cases hle : l ≤ 2 * e
    · rw [I.test_small (Nat.pos_of_ne_zero hl) hle, mul_zero]
    · rw [hcut l (lt_of_not_ge hle), zero_mul]

/-- Exactness and zero interior values force the objective to attain M. -/
theorem objective_eq_of_vanishing (f : ℕ →₀ ℝ)
    (hcut : ∀ l, 2 * e < l → f l = 0)
    (hvan : ∀ i, I.value f (I.node i) = 0)
    (h0 : 0 < f 0) : I.objective f = I.M := by
  have heq := I.quadrature_exact_of_support f hcut
  simp only [quadrature, hvan, mul_zero, Finset.sum_const_zero, zero_add] at heq
  have hval : I.value f 1 = f 0 * I.M := by
    apply (div_eq_iff I.M_pos.ne').mp
    simpa [div_eq_mul_inv, mul_comm] using heq
  unfold objective
  exact (div_eq_iff h0.ne').mpr (by simpa only [mul_comm] using hval)


/-- In a degree-ordered polynomial basis, the largest supported index contributes the
whole leading coefficient. -/
theorem support_le_of_natDegree_le (f : ℕ →₀ ℝ) {d : ℕ}
    (hdegree : (I.polynomial f).natDegree ≤ d) {l : ℕ} (hl : d < l) : f l = 0 := by
  by_contra hfl
  have hlmem : l ∈ f.support := Finsupp.mem_support_iff.mpr hfl
  let m := f.support.max' ⟨l, hlmem⟩
  have hmem : m ∈ f.support := f.support.max'_mem _
  have hmax : ∀ k ∈ f.support, k ≤ m := fun k hk => f.support.le_max' k hk
  have hm : d < m := hl.trans_le (hmax l hlmem)
  have hcoeff : (I.polynomial f).coeff m = f m * (I.P m).coeff m := by
    simp only [polynomial, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    apply Finset.sum_eq_single m
    · intro k hk hkm
      have hlt : k < m := lt_of_le_of_ne (hmax k hk) hkm
      have hzero : (I.P k).coeff m = 0 := by
        apply Polynomial.coeff_eq_zero_of_degree_lt
        simpa only [I.degree_P, Nat.cast_lt] using hlt
      rw [hzero, mul_zero]
    · exact fun hn => (hn hmem).elim
  have hPpos : (I.P m).coeff m ≠ 0 := by
    have hnat := Polynomial.natDegree_eq_of_degree_eq_some (I.degree_P m)
    have hlead : (I.P m).coeff m = (I.P m).leadingCoeff :=
      (congrArg (I.P m).coeff hnat.symm).trans Polynomial.coeff_natDegree
    rw [hlead, Polynomial.leadingCoeff_ne_zero]
    exact Polynomial.degree_ne_bot.mp (by simp [I.degree_P m])
  exact (mul_ne_zero (Finsupp.mem_support_iff.mp hmem) hPpos) <|
    hcoeff.symm.trans (Polynomial.coeff_eq_zero_of_natDegree_lt (hdegree.trans_lt hm))

noncomputable def coefficients (q : ℝ[X]) : ℕ →₀ ℝ := I.P.repr q

theorem polynomial_coefficients (q : ℝ[X]) : I.polynomial (I.coefficients q) = q := by
  simpa [polynomial, coefficients, Polynomial.smul_eq_C_mul, Finsupp.linearCombination_apply,
    Finsupp.sum] using I.P.linearCombination_repr q

/-- The square of a degree-at-most-e polynomial vanishing at the interior nodes
attains the maximum if its value at the pole is nonzero. -/
theorem square_maximizes (p : ℝ[X]) (hp : p.natDegree ≤ e)
    (hroot : ∀ i, p.eval (I.node i) = 0) (hpole : p.eval 1 ≠ 0) :
    I.IntervalAdmissible (I.coefficients (p ^ 2)) ∧
      I.objective (I.coefficients (p ^ 2)) = I.M ∧
      IsGreatest {r | ∃ g : ℕ →₀ ℝ, I.IntervalAdmissible g ∧ I.objective g = r} I.M := by
  let f := I.coefficients (p ^ 2)
  have hpoly : I.polynomial f = p ^ 2 := I.polynomial_coefficients _
  have hcut : ∀ l, 2 * e < l → f l = 0 := by
    intro l hl
    apply I.support_le_of_natDegree_le f _ hl
    rw [hpoly]
    exact Polynomial.natDegree_pow_le_of_le 2 hp
  have heval (t : ℝ) : I.value f t = p.eval t ^ 2 := by
    rw [← I.eval_polynomial, hpoly, Polynomial.eval_pow]
  have hvan (i : Fin e) : I.value f (I.node i) = 0 := by
    simp [heval, hroot]
  have hquad := I.quadrature_exact_of_support f hcut
  simp only [quadrature, hvan, mul_zero, Finset.sum_const_zero, zero_add, heval] at hquad
  have h0 : 0 < f 0 := hquad ▸ mul_pos (one_div_pos.mpr I.M_pos) (sq_pos_of_ne_zero hpole)
  have hadm : I.IntervalAdmissible f :=
    ⟨h0, fun t _ => (heval t).symm ▸ sq_nonneg _, fun l hl => (hcut l hl).le⟩
  have hobj := I.objective_eq_of_vanishing f hcut hvan h0
  exact ⟨hadm, hobj, I.interval_maximizes_of_eq f hadm hobj⟩

noncomputable def nodePolynomial : ℝ[X] := ∏ i, (X - C (I.node i))

/-- The Radau node polynomial squared is an explicit maximizer for the
interval-nonnegative LP, conditional on the inputs. -/
theorem main_of_inputs :
    I.IntervalAdmissible (I.coefficients (I.nodePolynomial ^ 2)) ∧
      I.objective (I.coefficients (I.nodePolynomial ^ 2)) = I.M ∧
      IsGreatest {r | ∃ g : ℕ →₀ ℝ, I.IntervalAdmissible g ∧ I.objective g = r} I.M := by
  apply I.square_maximizes
  · exact (Polynomial.natDegree_prod_le _ _).trans (by simp)
  · intro i
    rw [nodePolynomial, Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  · rw [nodePolynomial, Polynomial.eval_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => by
      simpa using (sub_pos.mpr (I.node_interior i).2).ne'


end Inputs

end RadauLP

#print axioms RadauLP.Inputs.objective_le
#print axioms RadauLP.Inputs.maximizes_of_eq
#print axioms RadauLP.Inputs.objective_eq_of_vanishing
#print axioms RadauLP.Inputs.square_maximizes
#print axioms RadauLP.Inputs.interval_objective_le
#print axioms RadauLP.Inputs.interval_maximizes_of_eq
#print axioms RadauLP.Inputs.main_of_inputs

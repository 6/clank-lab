import PadicCircuits.DerivativeGauss

/-! The logarithmic derivative and its common critical numerator. -/

noncomputable section

namespace LocalFewnomial

open Polynomial

variable {p m : ℕ} [Fact p.Prime]

/-- The outside and inside variables for the coordinate centered at `a`. -/
def normalizedAnnularVariables (A : Fin m → ℚ_[p]) (a : ℚ_[p]) (s : Finset (Fin m)) :
    Bool × Fin m → ℚ_[p]
  | (true, i) => if i ∈ s then 0 else -(A i - a)⁻¹
  | (false, i) => if i ∈ s then -(A i - a) else 0

private theorem ratFunc_X_sub_C_ne_zero (b : ℚ_[p]) :
    (RatFunc.X : RatFunc ℚ_[p]) - RatFunc.C b ≠ 0 := by
  rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
  exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero b)

/-- Flatness cancels the constant difference between the inside terms and the
corresponding master fractions, including at a zero inside shift. -/
theorem annularLogDerivative_normalized (A : Fin m → ℚ_[p]) (e : Fin m → ℤ)
    (a : ℚ_[p]) (s : Finset (Fin m)) (hflat : ∑ i ∈ s, e i = 0)
    (hout : ∀ i ∉ s, A i - a ≠ 0) :
    annularLogDerivative (normalizedAnnularVariables A a s) (fun k ↦ e k.2) =
      RatFunc.X * (∑ i, RatFunc.C (e i : ℚ_[p]) / (RatFunc.X - RatFunc.C (A i - a))) := by
  classical
  let x : RatFunc ℚ_[p] := RatFunc.X
  let v := normalizedAnnularVariables A a s
  let term (k : Bool × Fin m) : RatFunc ℚ_[p] :=
    RatFunc.C ((if k.1 then e k.2 else -e k.2 : ℤ) : ℚ_[p]) *
      (annularVariable (v k) k.1 / (1 + annularVariable (v k) k.1))
  let c (i : Fin m) : RatFunc ℚ_[p] := RatFunc.C (A i - a)
  let w (i : Fin m) : RatFunc ℚ_[p] := RatFunc.C (e i : ℚ_[p])
  let correction (i : Fin m) : RatFunc ℚ_[p] := if i ∈ s then w i else 0
  have hx : x ≠ 0 := RatFunc.X_ne_zero
  have hterm (i : Fin m) :
      term (false, i) + term (true, i) = x * (w i / (x - c i)) - correction i := by
    have hd : x - c i ≠ 0 := ratFunc_X_sub_C_ne_zero _
    by_cases hi : i ∈ s
    · have hy : 1 + (-c i * x⁻¹) = (x - c i) / x := by
        rw [sub_div, div_self hx, sub_eq_add_neg, div_eq_mul_inv, neg_mul]
      simp only [term, v, normalizedAnnularVariables, hi, ite_true,
        Bool.false_eq_true, ite_false, annularVariable, Int.cast_neg, map_neg, map_zero,
        zero_mul, zero_div, mul_zero, add_zero, correction]
      change -w i * ((-c i * x⁻¹) / (1 + (-c i * x⁻¹))) = _
      rw [hy]
      field_simp [hx, hd]
      ring
    · have hc : c i ≠ 0 := by
        simpa only [map_zero] using RatFunc.C_injective.ne (hout i hi)
      have hy : 1 + (-(c i)⁻¹ * x) = -(x - c i) / c i := by
        rw [neg_sub, sub_div, div_self hc, div_eq_mul_inv]
        ring
      simp only [term, v, normalizedAnnularVariables, hi, ite_false,
        Bool.false_eq_true, ite_true, annularVariable, map_neg, map_inv₀, map_zero,
        zero_mul, zero_div, mul_zero, zero_add, correction, sub_zero]
      change w i * ((-(c i)⁻¹ * x) / (1 + (-(c i)⁻¹ * x))) = _
      rw [hy]
      field_simp [hc, hd]
  have hcorrection : ∑ i, correction i = 0 := by
    have hs : (Finset.univ : Finset (Fin m)).filter (· ∈ s) = s := by
      ext i
      simp
    change (∑ i, if i ∈ s then w i else 0) = 0
    rw [← Finset.sum_filter, hs]
    simp only [w, ← map_sum, ← Int.cast_sum, hflat, Int.cast_zero, map_zero]
  change (∑ k, term k) = x * (∑ i, w i / (x - c i))
  rw [Fintype.sum_prod_type, show (Finset.univ : Finset Bool) = {false, true} by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton, ← Finset.sum_add_distrib]
  simp_rw [hterm]
  rw [Finset.sum_sub_distrib, hcorrection, sub_zero, Finset.mul_sum]

/-- The common polynomial denominator of the master sum. -/
def criticalDenominator (A : Fin m → ℚ_[p]) : ℚ_[p][X] :=
  ∏ i, (X - C (A i))

/-- The single polynomial numerator before any translation of the centers. -/
def criticalNumerator (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) : ℚ_[p][X] :=
  ∑ i, C (e i : ℚ_[p]) * ∏ j ∈ Finset.univ.erase i, (X - C (A j))

theorem criticalDenominator_ne_zero (A : Fin m → ℚ_[p]) :
    criticalDenominator A ≠ 0 := by
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ X_sub_C_ne_zero (A i)

/-- The master sum has the stated common numerator and denominator. -/
theorem masterSum_eq_criticalNumerator_div (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) :
    (∑ i, RatFunc.C (e i : ℚ_[p]) / (RatFunc.X - RatFunc.C (A i))) =
      algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (criticalNumerator A e) /
        algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (criticalDenominator A) := by
  let φ := algebraMap ℚ_[p][X] (RatFunc ℚ_[p])
  apply (eq_div_iff (RatFunc.algebraMap_ne_zero (criticalDenominator_ne_zero A))).2
  change (∑ i, RatFunc.C (e i : ℚ_[p]) / (RatFunc.X - RatFunc.C (A i))) *
    φ (criticalDenominator A) = φ (criticalNumerator A e)
  rw [Finset.sum_mul, criticalNumerator, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hsplit : φ (criticalDenominator A) = (RatFunc.X - RatFunc.C (A i)) *
      φ (∏ j ∈ Finset.univ.erase i, (X - C (A j))) := by
    rw [criticalDenominator, ← Finset.mul_prod_erase _ (fun j ↦ X - C (A j))
      (Finset.mem_univ i)]
    simp only [map_mul, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C, φ]
  rw [hsplit, ← mul_assoc, div_mul_cancel₀ _ (ratFunc_X_sub_C_ne_zero _), map_mul,
    RatFunc.algebraMap_C]

theorem criticalNumerator_natDegree_le (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) :
    (criticalNumerator A e).natDegree ≤ m - 1 := by
  unfold criticalNumerator
  apply natDegree_sum_le_of_forall_le
  intro i _
  calc
    _ ≤ ∑ j ∈ Finset.univ.erase i, (X - C (A j)).natDegree :=
      (natDegree_C_mul_le _ _).trans (natDegree_prod_le _ _)
    _ = m - 1 := by simp

theorem criticalNumerator_degree_le (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) :
    (criticalNumerator A e).degree ≤ ((m - 1 : ℕ) : WithBot ℕ) :=
  degree_le_natDegree.trans (by exact_mod_cast criticalNumerator_natDegree_le A e)

/-- Evaluation at a center eliminates every summand except its own. -/
theorem criticalNumerator_eval_center (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) (i : Fin m) :
    (criticalNumerator A e).eval (A i) = (e i : ℚ_[p]) *
      ∏ j ∈ Finset.univ.erase i, (A i - A j) := by
  simp only [criticalNumerator, eval_finsetSum, eval_mul, eval_C, eval_prod, eval_sub, eval_X]
  apply Finset.sum_eq_single_of_mem i (Finset.mem_univ i)
  intro j _ hji
  rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji.symm, Finset.mem_univ i⟩)
    (sub_self (A i)), mul_zero]

theorem criticalNumerator_ne_zero (A : Fin m → ℚ_[p]) (e : Fin m → ℤ)
    (hA : Function.Injective A) (he : ∃ i, e i ≠ 0) :
    criticalNumerator A e ≠ 0 := by
  obtain ⟨i, hi⟩ := he
  have hprod : (∏ j ∈ Finset.univ.erase i, (A i - A j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (hA.ne (Finset.ne_of_mem_erase hj).symm)
  have hval : (criticalNumerator A e).eval (A i) ≠ 0 := by
    rw [criticalNumerator_eval_center]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hi) hprod
  exact fun h ↦ hval (by rw [h, eval_zero])

private theorem linearFactor_translate (b a : ℚ_[p]) :
    (X - C b).comp (X + C a) = X - C (b - a) := by
  rw [sub_comp, X_comp, C_comp, map_sub]
  ring

theorem criticalDenominator_translate (A : Fin m → ℚ_[p]) (a : ℚ_[p]) :
    criticalDenominator (fun i ↦ A i - a) = (criticalDenominator A).comp (X + C a) := by
  simp only [criticalDenominator, prod_comp, linearFactor_translate]

theorem criticalNumerator_translate (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) (a : ℚ_[p]) :
    criticalNumerator (fun i ↦ A i - a) e = (criticalNumerator A e).comp (X + C a) := by
  simp only [criticalNumerator, sum_comp, mul_comp, C_comp, prod_comp,
    linearFactor_translate]

theorem annularLogDerivative_eq_translated_criticalNumerator_div
    (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) (a : ℚ_[p]) (s : Finset (Fin m))
    (hflat : ∑ i ∈ s, e i = 0) (hout : ∀ i ∉ s, A i - a ≠ 0) :
    annularLogDerivative (normalizedAnnularVariables A a s) (fun k ↦ e k.2) =
      RatFunc.X *
        (algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) ((criticalNumerator A e).comp (X + C a)) /
          algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) ((criticalDenominator A).comp (X + C a))) := by
  rw [annularLogDerivative_normalized A e a s hflat hout,
    masterSum_eq_criticalNumerator_div (fun i ↦ A i - a) e,
    criticalNumerator_translate, criticalDenominator_translate]

end LocalFewnomial

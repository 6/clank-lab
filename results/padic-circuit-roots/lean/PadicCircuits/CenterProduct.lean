import PadicCircuits.CriticalNumerator
import PadicCircuits.MarkedClusters

/-! Factor the master polynomial powers around a center, retaining all signed weights. -/

noncomputable section
open scoped Classical

namespace LocalFewnomial
variable {p m : ℕ} [Fact p.Prime]

def outsideFactor (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) (a : ℚ_[p]) (s : Finset (Fin m)) :
    ℚ_[p] := ∏ i, if i ∈ s then 1 else (-(A i - a)) ^ e i

/-- The leading power and the two principal-unit sides, with no restriction on the inside weight. -/
theorem center_product_factor (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) (a w c : ℚ_[p])
    (s : Finset (Fin m)) (hw : w ≠ 0) (hout : ∀ i ∉ s, A i - a ≠ 0) :
    c * ∏ i, (a + w - A i) ^ e i =
      (c * outsideFactor A e a s) * w ^ (∑ i ∈ s, e i) *
      ∏ k, (1 + annularIncrements (normalizedAnnularVariables A a s) w k) ^ e k.2 := by
  let v := normalizedAnnularVariables A a s
  let y := annularIncrements v w
  let L (i : Fin m) := (if i ∈ s then w else -(A i - a))
  have hlin (i : Fin m) : a + w - A i = L i * ((1 + y (false,i)) * (1 + y (true,i))) := by
    by_cases hi : i ∈ s
    · simp only [L, hi, ite_true, y, v, annularIncrements, normalizedAnnularVariables,
        Bool.false_eq_true, ite_false, zero_mul, add_zero, mul_one]
      field_simp
      ring
    · have hi' := hout i hi
      simp only [L, hi, ite_false, y, v, annularIncrements, normalizedAnnularVariables,
        Bool.false_eq_true, ite_true, zero_mul, add_zero, one_mul]
      field_simp
      ring
  have hlead (T : Finset (Fin m)) : (∏ i ∈ T, (if i ∈ s then w else -(A i - a)) ^ e i) =
      (∏ i ∈ T, if i ∈ s then 1 else (-(A i - a)) ^ e i) * w ^ (∑ i ∈ T, if i ∈ s then e i else 0) := by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert i T hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi, ih]
      by_cases hs : i ∈ s <;> simp only [hs, ite_true, ite_false, zero_add, one_mul, zpow_add₀ hw] <;> ring
  have hfilter : (Finset.univ : Finset (Fin m)).filter (· ∈ s) = s := by ext i; simp
  have hL : (∏ i, L i ^ e i) = outsideFactor A e a s * w ^ (∑ i ∈ s, e i) := by
    simpa only [L, outsideFactor, ← Finset.sum_filter, hfilter] using hlead Finset.univ
  change _ = _ * ∏ k, (1 + y k) ^ e k.2
  simp_rw [hlin, mul_zpow]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hL, Fintype.prod_prod_type,
    show (Finset.univ : Finset Bool) = {false, true} by decide,
    Finset.prod_insert (by decide), Finset.prod_singleton]
  ring

/-- Every nonconstant increment has norm below one on an ordinary center annulus. -/
theorem normalizedIncrements_small (A : Fin m → ℚ_[p]) (a w : ℚ_[p]) (s : Finset (Fin m))
    (hin : ∀ i ∈ s, ‖A i - a‖ < ‖w‖) (hout : ∀ i ∉ s, ‖w‖ < ‖A i - a‖) :
    ∀ k, ‖annularIncrements (normalizedAnnularVariables A a s) w k‖ ≤ ‖(p : ℚ_[p])‖ := by
  rintro ⟨b,i⟩
  let v := normalizedAnnularVariables A a s
  have reduce (x : ℚ_[p]) (hx : ‖x‖ < 1) : ‖x‖ ≤ ‖(p : ℚ_[p])‖ := by
    have h := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one x 0).mp (by simpa using hx)
    simpa [Padic.norm_p] using h
  apply reduce
  cases b <;> by_cases hi : i ∈ s <;>
    simp only [annularIncrements, normalizedAnnularVariables, hi,
      Bool.false_eq_true, ite_false, ite_true, norm_mul, norm_neg, norm_inv, norm_zero, zero_mul,
      zero_lt_one]
  · rw [← div_eq_mul_inv, div_lt_one (lt_of_le_of_lt (norm_nonneg _) (hin i hi))]
    exact hin i hi
  · rw [← div_eq_inv_mul, div_lt_one (lt_of_le_of_lt (norm_nonneg _) (hout i hi))]
    exact hout i hi

/-- The annular factors all have absolute value one. -/
theorem annularUnitProduct_norm (v : Bool × Fin m → ℚ_[p]) (e : Fin m → ℤ) (w : ℚ_[p])
    (hy : ∀ k, ‖annularIncrements v w k‖ ≤ ‖(p : ℚ_[p])‖) :
    ‖∏ k, (1 + annularIncrements v w k) ^ e k.2‖ = 1 := by
  rw [norm_prod]
  apply Finset.prod_eq_one
  intro i _
  have hl := (hy i).trans_lt (Padic.norm_p_lt_one (p := p))
  have hd : ‖(1 : ℚ_[p])‖ ≠ ‖annularIncrements v w i‖ := by simpa using hl.ne'
  rw [norm_zpow, Padic.add_eq_max_of_ne hd, norm_one, max_eq_left hl.le, one_zpow]

/-- On an ordinary annulus with nonzero inside weight, roots occupy at most one depth. -/
theorem ordinary_valuation_eq_of_nonflat (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) (a c : ℚ_[p])
    (s : Finset (Fin m)) (he : ∑ i ∈ s, e i ≠ 0) (w z : ℚ_[p]) (hw : w ≠ 0) (hz : z ≠ 0)
    (hwI : ∀ i ∈ s, ‖A i - a‖ < ‖w‖) (hwO : ∀ i ∉ s, ‖w‖ < ‖A i - a‖)
    (hzI : ∀ i ∈ s, ‖A i - a‖ < ‖z‖) (hzO : ∀ i ∉ s, ‖z‖ < ‖A i - a‖)
    (hrw : c * ∏ i, (a + w - A i) ^ e i = 1)
    (hrz : c * ∏ i, (a + z - A i) ^ e i = 1) : w.valuation = z.valuation := by
  let K := c * outsideFactor A e a s
  let E := ∑ i ∈ s, e i
  have hnorm (x : ℚ_[p]) (hx : x ≠ 0) (hin : ∀ i ∈ s, ‖A i - a‖ < ‖x‖)
      (hout : ∀ i ∉ s, ‖x‖ < ‖A i - a‖) (hr : c * ∏ i, (a + x - A i) ^ e i = 1) :
      ‖K‖ * ‖x‖ ^ E = 1 := by
    rw [center_product_factor A e a x c s hx
      (fun i hi => norm_pos_iff.mp ((norm_nonneg _).trans_lt (hout i hi)))] at hr
    have h := congrArg norm hr
    simpa only [norm_mul, norm_zpow, annularUnitProduct_norm _ e x (normalizedIncrements_small A a x s hin hout),
      mul_one, norm_one, K, E] using h
  have h₁ := hnorm w hw hwI hwO hrw
  have h₂ := hnorm z hz hzI hzO hrz
  have hK : ‖K‖ ≠ 0 := by intro h; rw [h, zero_mul] at h₁; exact zero_ne_one h₁
  have h := mul_left_cancel₀ hK (h₁.trans h₂.symm)
  rw [Padic.norm_eq_zpow_neg_valuation hw, Padic.norm_eq_zpow_neg_valuation hz,
    ← zpow_mul, ← zpow_mul] at h
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hi := (zpow_right_inj₀ (zero_lt_one.trans hp) hp.ne').mp h
  exact neg_inj.mp (mul_right_cancel₀ he hi)

/-- On a flat annulus at least one side has a nonvanishing finite moment. -/
theorem normalizedMoments_nonempty (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) (a : ℚ_[p])
    (s : Finset (Fin m)) (hA : Function.Injective A) (hm : 0 < m) (he : ∀ i, e i ≠ 0)
    (hs : ∑ i ∈ s, e i = 0) (hout : ∀ i ∉ s, A i - a ≠ 0) :
    (activeMoments (normalizedAnnularVariables A a s) (fun k => e k.2)).Nonempty := by
  have hcast (i : Fin m) : (e i : ℚ_[p]) ≠ 0 := Int.cast_ne_zero.mpr (he i)
  by_cases ho : ∃ i, i ∉ s
  · obtain ⟨k, hk⟩ := ho
    apply activeMoments_nonempty_of_side _ _ true
    · intro i hi j hj hij
      have hi' : i ∉ s := by
        intro h
        exact hi (by simp [normalizedAnnularVariables, h])
      have hj' : j ∉ s := by
        intro h
        exact hj (by simp [normalizedAnnularVariables, h])
      apply hA
      simpa [normalizedAnnularVariables, hi', hj'] using hij
    · use k
      simpa [normalizedAnnularVariables, hk] using mul_ne_zero (hcast k) (neg_ne_zero.mpr (inv_ne_zero (hout k hk)))
  · push Not at ho
    have hk : ∃ i, A i - a ≠ 0 := by
      by_contra! ha
      let j : Fin m := ⟨0, hm⟩
      have heq (i : Fin m) : i = j := hA ((sub_eq_zero.mp (ha i)).trans (sub_eq_zero.mp (ha j)).symm)
      have hsingle : ∑ i ∈ s, e i = e j :=
        Finset.sum_eq_single j (fun i _ hij => (hij (heq i)).elim)
          (fun hj => (hj (ho j)).elim)
      exact he j (hsingle.symm.trans hs)
    obtain ⟨k, hk⟩ := hk
    apply activeMoments_nonempty_of_side _ _ false
    · intro i _ j _ hij
      apply hA
      simpa [normalizedAnnularVariables, ho] using hij
    · use k
      simpa [normalizedAnnularVariables, ho] using mul_ne_zero (hcast k) (neg_ne_zero.mpr hk)

end LocalFewnomial

import CuspCenters

namespace KPR
open Filter Topology

noncomputable section

/-- Take the integer part of the horizontal scale requested by a positive height. -/
def cuspRound (h t r : ℝ) : ℕ :=
  ⌊Real.sqrt (t / r) / h⌋₊

/-- The horizontal scale diverges as the original heights tend to zero. -/
private theorem sqrt_ratio_tendsto {t : ℝ} (ht : 0 < t) {r : ℕ → ℝ}
    (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => Real.sqrt (t / r n)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have hb : 0 < b ^ 2 + 1 := by positivity
  filter_upwards [hrlim.eventually (gt_mem_nhds (div_pos ht hb))] with n hn
  have hmul := (lt_div_iff₀ hb).mp hn
  have hsq : b ^ 2 ≤ t / r n := by
    apply (le_div_iff₀ (hr n)).2
    nlinarith [hr n]
  calc
    b ≤ |b| := le_abs_self b
    _ = Real.sqrt (b ^ 2) := (Real.sqrt_sq_eq_abs b).symm
    _ ≤ Real.sqrt (t / r n) := Real.sqrt_le_sqrt hsq

/-- Pointwise rounding estimate and height comparison at small positive heights. -/
theorem cuspRound_bounds {h t r : ℝ} (hh : 0 < h) (ht : 0 < t)
    (hr : 0 < r) (hr1 : r ≤ 1) (hsmall : 2 * h ≤ Real.sqrt (t / r)) :
    let y := (cuspCenter h (cuspRound h t r)).im
    |r / y - t| ≤ (1 + 2 * h * Real.sqrt t) * Real.sqrt (t + 1) * Real.sqrt y ∧
      (1 / (t + 1)) * r ≤ y ∧ y ≤ (4 / t) * r := by
  let a := Real.sqrt (t / r)
  let x := (cuspRound h t r : ℝ) * h
  let y := (cuspCenter h (cuspRound h t r)).im
  change |r / y - t| ≤ _ ∧ _ ≤ y ∧ y ≤ _
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) hh.le
  have hxa : x ≤ a := by
    change (⌊a / h⌋₊ : ℝ) * h ≤ a
    exact (le_div_iff₀ hh).1 (Nat.floor_le (div_nonneg ha hh.le))
  have hax : a < x + h := by
    have hf := (div_lt_iff₀ hh).1 (Nat.lt_floor_add_one (a / h))
    change a < (⌊a / h⌋₊ : ℝ) * h + h
    linarith
  have hhalf : a / 2 ≤ x := by
    change 2 * h ≤ a at hsmall
    linarith
  have hra : r * a ^ 2 = t := by
    change r * (Real.sqrt (t / r)) ^ 2 = t
    rw [Real.sq_sqrt (div_nonneg ht.le hr.le)]
    field_simp
  have hy : 0 < y := cuspCenter_pos _ _
  have hratio : r / y = r * (x ^ 2 + 1) := by
    simp [y, x, cuspCenter_im, div_eq_mul_inv]
  have hupper : r * x ^ 2 ≤ t := by
    have hs : x ^ 2 ≤ a ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hxa) (add_nonneg hx ha)]
    rw [← hra]
    exact mul_le_mul_of_nonneg_left hs hr.le
  have hlower : t / 4 ≤ r * x ^ 2 := by
    have hs : a ^ 2 / 4 ≤ x ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hhalf) (add_nonneg hx (div_nonneg ha (by norm_num : (0 : ℝ) ≤ 2)))]
    have hm := mul_le_mul_of_nonneg_left hs hr.le
    linarith [show r * (a ^ 2 / 4) = t / 4 by rw [← mul_div_assoc, hra]]
  have hratioUpper : r / y ≤ t + 1 := by rw [hratio]; linarith
  have hratioLower : t / 4 ≤ r / y := by rw [hratio]; linarith
  have hgap : t - r * x ^ 2 ≤ 2 * h * (r * a) := by
    have hdiff : 0 ≤ a - x := sub_nonneg.mpr hxa
    have hsum : 0 ≤ a + x := add_nonneg ha hx
    calc
      t - r * x ^ 2 = r * ((a - x) * (a + x)) := by rw [← hra]; ring
      _ ≤ r * (h * (2 * a)) := by
        apply mul_le_mul_of_nonneg_left _ hr.le
        exact mul_le_mul (by linarith) (by linarith) hsum hh.le
      _ = 2 * h * (r * a) := by ring
  have habs : |r / y - t| ≤ r + 2 * h * (r * a) := by
    rw [hratio, abs_le]
    constructor <;> nlinarith [mul_nonneg (by positivity : 0 ≤ 2 * h) (mul_nonneg hr.le ha)]
  have hsqr : 0 < Real.sqrt r := Real.sqrt_pos.2 hr
  have hrsqrt : r ≤ Real.sqrt r := by
    have hs1 : Real.sqrt r ≤ 1 := Real.sqrt_le_one.2 hr1
    nlinarith [Real.sq_sqrt hr.le, mul_nonneg hsqr.le (sub_nonneg.mpr hs1)]
  have hrasqrt : r * a = Real.sqrt t * Real.sqrt r := by
    change r * Real.sqrt (t / r) = _
    rw [Real.sqrt_div ht.le]
    calc
      r * (Real.sqrt t / Real.sqrt r) =
          (Real.sqrt r * Real.sqrt r) * (Real.sqrt t / Real.sqrt r) := by
        rw [Real.mul_self_sqrt hr.le]
      _ = _ := by field_simp
  have hsqrt : Real.sqrt r ≤ Real.sqrt (t + 1) * Real.sqrt y := by
    rw [← Real.sqrt_mul (by positivity : 0 ≤ t + 1)]
    exact Real.sqrt_le_sqrt ((div_le_iff₀ hy).1 hratioUpper)
  refine ⟨?_, ?_, ?_⟩
  · calc
      |r / y - t| ≤ r + 2 * h * (r * a) := habs
      _ ≤ (1 + 2 * h * Real.sqrt t) * Real.sqrt r := by
        rw [hrasqrt]
        linarith
      _ ≤ (1 + 2 * h * Real.sqrt t) * (Real.sqrt (t + 1) * Real.sqrt y) :=
        mul_le_mul_of_nonneg_left hsqrt (by positivity)
      _ = (1 + 2 * h * Real.sqrt t) * Real.sqrt (t + 1) * Real.sqrt y := by ring
  · rw [one_div, ← div_eq_inv_mul]
    apply (div_le_iff₀ (show 0 < t + 1 by positivity)).2
    simpa [mul_comm] using (div_le_iff₀ hy).1 hratioUpper
  · have hm := (le_div_iff₀ hy).1 hratioLower
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ ht).2
    linarith

/-- Along any positive sequence tending to zero, the rounded indices diverge. -/
theorem cuspRound_tendsto {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {r : ℕ → ℝ}
    (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => cuspRound h t (r n)) atTop atTop := by
  refine tendsto_atTop.2 fun N => ?_
  filter_upwards [(tendsto_atTop.1 (sqrt_ratio_tendsto ht hr hrlim)) ((N : ℝ) * h)] with n hn
  exact Nat.le_floor ((le_div_iff₀ hh).2 hn)

/-- The integer rounding produces the desired relative-height error and
two-sided comparability for all sufficiently late terms. -/
theorem cuspCenter_rounding {h t : ℝ} (hh : 0 < h) (ht : 0 < t) {r : ℕ → ℝ}
    (hr : ∀ n, 0 < r n) (hrlim : Tendsto r atTop (𝓝 0)) :
    ∃ j : ℕ → ℕ, Tendsto j atTop atTop ∧
      ∃ D c C : ℝ, 0 < D ∧ 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop,
        let y := (cuspCenter h (j n)).im
        |r n / y - t| ≤ D * Real.sqrt y ∧ c * r n ≤ y ∧ y ≤ C * r n := by
  refine ⟨fun n => cuspRound h t (r n), cuspRound_tendsto hh ht hr hrlim,
    (1 + 2 * h * Real.sqrt t) * Real.sqrt (t + 1), 1 / (t + 1), 4 / t,
    by positivity, by positivity, by positivity, ?_⟩
  filter_upwards [hrlim.eventually (gt_mem_nhds zero_lt_one),
    (tendsto_atTop.1 (sqrt_ratio_tendsto ht hr hrlim)) (2 * h)] with n hn hs
  exact cuspRound_bounds hh ht (hr n) hn.le hs

#print axioms cuspRound
#print axioms sqrt_ratio_tendsto
#print axioms cuspRound_bounds
#print axioms cuspRound_tendsto
#print axioms cuspCenter_rounding

end
end KPR

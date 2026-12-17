import Seed

namespace KPR

noncomputable section

open Filter
open scoped Topology

/-- First columns in the parabolic iteration, starting with `(ST)^k`. -/
def shimizuCol (h : ℝ) (k : ℕ) : ℕ → ℝ × ℝ
  | 0 => col h k
  | n + 1 =>
    let p := shimizuCol h k n
    (1 - h * p.1 * p.2, -h * p.2 ^ 2)

def shimizuA (h : ℝ) (k n : ℕ) : ℝ := (shimizuCol h k n).1

def shimizuC (h : ℝ) (k n : ℕ) : ℝ := (shimizuCol h k n).2

def shimizuQ (h : ℝ) (k : ℕ) : ℝ := h * |(col h k).2|

/-- The translation scale in the small letter at the next iteration. -/
def shimizuRho (h : ℝ) (k n : ℕ) : ℝ := h * (shimizuA h k n ^ 2 - 1)

theorem shimizuA_succ (h : ℝ) (k n : ℕ) :
    shimizuA h k (n + 1) = 1 - h * shimizuA h k n * shimizuC h k n := rfl

theorem shimizuC_succ (h : ℝ) (k n : ℕ) :
    shimizuC h k (n + 1) = -h * shimizuC h k n ^ 2 := rfl

/-- Exact doubly exponential lower-left entry. -/
theorem shimizuC_rate {h : ℝ} (hh : 0 < h) (k n : ℕ) :
    h * |shimizuC h k n| = shimizuQ h k ^ (2 ^ n) := by
  induction n with
  | zero => simp [shimizuC, shimizuCol, shimizuQ]
  | succ n ih =>
    rw [shimizuC_succ, abs_mul, abs_neg, abs_of_pos hh, abs_pow,
      pow_succ (2 : ℕ), pow_mul, ← ih]
    ring

theorem shimizuC_ne_zero {h : ℝ} (hh : 0 < h) {k : ℕ}
    (hq : 0 < shimizuQ h k) (n : ℕ) : shimizuC h k n ≠ 0 := by
  have hp : 0 < h * |shimizuC h k n| := by
    rw [shimizuC_rate hh]
    positivity
  intro hz
  simp [hz] at hp

theorem shimizuC_succ_neg {h : ℝ} (hh : 0 < h) {k : ℕ}
    (hq : 0 < shimizuQ h k) (n : ℕ) : shimizuC h k (n + 1) < 0 := by
  rw [shimizuC_succ]
  exact mul_neg_of_neg_of_pos (neg_neg_of_pos hh) (sq_pos_of_ne_zero (shimizuC_ne_zero hh hq n))

private theorem shimizuC_le_q {h : ℝ} (hh : 0 < h) {k : ℕ}
    (hq : shimizuQ h k < 1) (n : ℕ) : h * |shimizuC h k n| ≤ shimizuQ h k := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [shimizuC_succ, abs_mul, abs_neg, abs_of_pos hh, abs_pow]
    have hn : 0 ≤ h * |shimizuC h k n| := by positivity
    have hl : h * |shimizuC h k n| ≤ 1 := le_trans ih hq.le
    calc
      h * (h * |shimizuC h k n| ^ 2) = (h * |shimizuC h k n|)^2 := by ring
      _ ≤ h * |shimizuC h k n| := by nlinarith [mul_nonneg hn (sub_nonneg.mpr hl)]
      _ ≤ shimizuQ h k := ih

/-- Uniform boundedness of the upper-left entry. -/
theorem shimizuA_bounded {h : ℝ} (hh : 0 < h) {k : ℕ}
    (hq : shimizuQ h k < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, |shimizuA h k n| ≤ M := by
  let q := shimizuQ h k
  have hden : 0 < 1 - q := sub_pos.mpr hq
  let M := |shimizuA h k 0| + 1 / (1 - q)
  have hM : 0 < M := by
    dsimp [M]
    positivity
  have hbudget : 1 ≤ M * (1 - q) := by
    dsimp [M]
    rw [add_mul, div_mul_cancel₀ _ hden.ne']
    linarith [mul_nonneg (abs_nonneg (shimizuA h k 0)) hden.le]
  refine ⟨M, hM, ?_⟩
  intro n
  induction n with
  | zero =>
    dsimp [M]
    linarith [div_pos (by norm_num : (0 : ℝ) < 1) hden]
  | succ n ih =>
    rw [shimizuA_succ]
    calc
      |1 - h * shimizuA h k n * shimizuC h k n|
          ≤ |(1 : ℝ)| + |h * shimizuA h k n * shimizuC h k n| :=
            by simpa only [sub_eq_add_neg, abs_neg] using
              abs_add_le (1 : ℝ) (-(h * shimizuA h k n * shimizuC h k n))
      _ = 1 + |shimizuA h k n| * (h * |shimizuC h k n|) := by
        simp only [abs_one, abs_mul, abs_of_pos hh]
        ring
      _ ≤ 1 + M * q := by
        exact add_le_add_right
          (mul_le_mul ih (shimizuC_le_q hh hq n) (by positivity) hM.le) 1
      _ ≤ M := by nlinarith

theorem shimizuA_error {h : ℝ} (hh : 0 < h) (k n : ℕ) :
    |shimizuA h k (n + 1) - 1| =
      |shimizuA h k n| * shimizuQ h k ^ (2 ^ n) := by
  rw [shimizuA_succ, ← shimizuC_rate hh k n]
  rw [show 1 - h * shimizuA h k n * shimizuC h k n - 1 =
    -(h * shimizuA h k n * shimizuC h k n) by ring]
  simp only [abs_neg, abs_mul, abs_of_pos hh]
  ring

private theorem shimizuQ_tendsto_zero {h : ℝ} {k : ℕ}
    (hq : 0 < shimizuQ h k) (hq' : shimizuQ h k < 1) :
    Tendsto (fun n : ℕ => shimizuQ h k ^ (2 ^ n)) atTop (𝓝 0) := by
  have hexp : Tendsto (fun n : ℕ => 2 ^ n) atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    refine ⟨b, fun n hn => ?_⟩
    have hpow (m : ℕ) : m ≤ 2 ^ m := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]
        have hp : 0 < 2 ^ m := by positivity
        omega
    exact hn.trans (hpow n)
  exact (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq').comp hexp

theorem shimizuC_tendsto_zero {h : ℝ} (hh : 0 < h) {k : ℕ}
    (hq : 0 < shimizuQ h k) (hq' : shimizuQ h k < 1) :
    Tendsto (fun n => h * |shimizuC h k n|) atTop (𝓝 0) := by
  simpa only [shimizuC_rate hh] using shimizuQ_tendsto_zero hq hq'

/-- The first column approaches `(1,0)`. -/
theorem shimizuA_tendsto_one {h : ℝ} (hh : 0 < h) {k : ℕ}
    (hq : 0 < shimizuQ h k) (hq' : shimizuQ h k < 1) :
    Tendsto (shimizuA h k) atTop (𝓝 1) := by
  obtain ⟨M, hM, hbound⟩ := shimizuA_bounded hh hq'
  have ht : Tendsto (fun n : ℕ => M * shimizuQ h k ^ (2 ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul (shimizuQ_tendsto_zero hq hq')
  rw [Metric.tendsto_atTop] at ht ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ht ε hε
  refine ⟨N + 1, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Real.dist_eq, shimizuA_error hh]
  have hm := hN m (by omega)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hbound m) (by positivity)) hm

theorem shimizuC_limit {h : ℝ} (hh : 0 < h) {k : ℕ}
    (hq : 0 < shimizuQ h k) (hq' : shimizuQ h k < 1) :
    Tendsto (shimizuC h k) atTop (𝓝 0) := by
  have ht := shimizuC_tendsto_zero hh hq hq'
  rw [Metric.tendsto_atTop] at ht ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := ht (h * ε) (mul_pos hh hε)
  refine ⟨N, fun n hn => ?_⟩
  have hm := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hm
  rw [Real.dist_eq, sub_zero]
  exact (mul_lt_mul_iff_right₀ hh).mp hm

/-- Exact factorization, retaining the previous lower-left entry. -/
theorem shimizuRho_succ (h : ℝ) (k n : ℕ) :
    shimizuRho h k (n + 1) =
      -h ^ 2 * shimizuA h k n * (shimizuA h k (n + 1) + 1) * shimizuC h k n := by
  unfold shimizuRho
  rw [shimizuA_succ]
  ring

/-- The translation scale is bounded above at a doubly exponential rate. -/
theorem shimizuRho_rate {h : ℝ} (hh : 0 < h) {k : ℕ}
    (hq : shimizuQ h k < 1) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ,
      |shimizuRho h k (n + 1)| ≤ M * shimizuQ h k ^ (2 ^ n) := by
  obtain ⟨M, hM, hb⟩ := shimizuA_bounded hh hq
  refine ⟨h * M * (M + 1), by positivity, fun n => ?_⟩
  have ha : |shimizuA h k (n + 1) + 1| ≤ M + 1 := by
    calc
      |shimizuA h k (n + 1) + 1| ≤ |shimizuA h k (n + 1)| + |(1 : ℝ)| :=
        abs_add_le _ _
      _ ≤ M + 1 := by simpa using add_le_add_right (hb (n + 1)) 1
  calc
    |shimizuRho h k (n + 1)| =
        h * |shimizuA h k (n + 1) - 1| * |shimizuA h k (n + 1) + 1| := by
          unfold shimizuRho
          rw [show shimizuA h k (n + 1) ^ 2 - 1 =
            (shimizuA h k (n + 1) - 1) * (shimizuA h k (n + 1) + 1) by ring,
            abs_mul, abs_mul, abs_of_pos hh]
          ring
    _ = h * (|shimizuA h k n| * shimizuQ h k ^ (2 ^ n)) *
        |shimizuA h k (n + 1) + 1| := by rw [shimizuA_error hh]
    _ ≤ h * (M * shimizuQ h k ^ (2 ^ n)) * (M + 1) := by
      have hq0 : 0 ≤ shimizuQ h k := by unfold shimizuQ; positivity
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hb n) (by positivity)) hh.le)
        ha (abs_nonneg _) (by positivity)
    _ = (h * M * (M + 1)) * shimizuQ h k ^ (2 ^ n) := by ring

/-- The ratio to the preceding lower-left entry has a nonzero limit. -/
theorem shimizuRho_normalized {h : ℝ} (hh : 0 < h) {k : ℕ}
    (hq : 0 < shimizuQ h k) (hq' : shimizuQ h k < 1) :
    Tendsto (fun n => shimizuRho h k (n + 1) / shimizuC h k n)
      atTop (𝓝 (-2 * h ^ 2)) := by
  have ha := shimizuA_tendsto_one hh hq hq'
  have ha' : Tendsto (fun n => shimizuA h k (n + 1)) atTop (𝓝 1) := by
    exact ha.comp (tendsto_add_atTop_nat 1)
  have ht : Tendsto
      (fun n => -h ^ 2 * shimizuA h k n * (shimizuA h k (n + 1) + 1))
      atTop (𝓝 (-h ^ 2 * 1 * (1 + 1))) :=
    ((tendsto_const_nhds (x := -h ^ 2)).mul ha).mul
      (ha'.add (tendsto_const_nhds (x := (1 : ℝ))))
  have he : (fun n => shimizuRho h k (n + 1) / shimizuC h k n) =
      (fun n => -h ^ 2 * shimizuA h k n * (shimizuA h k (n + 1) + 1)) := by
    funext n
    rw [shimizuRho_succ, mul_div_cancel_right₀ _ (shimizuC_ne_zero hh hq n)]
  rw [he]
  rw [show -2 * h ^ 2 = -h ^ 2 * 1 * (1 + 1) by ring]
  exact ht


/-- Explicit eventual two-sided comparison with the preceding entry. -/
theorem shimizuRho_eventual_bounds {h : ℝ} (hh : 0 < h) {k : ℕ}
    (hq : 0 < shimizuQ h k) (hq' : shimizuQ h k < 1) :
    ∀ᶠ n in atTop,
      h ^ 2 * |shimizuC h k n| ≤ |shimizuRho h k (n + 1)| ∧
      |shimizuRho h k (n + 1)| ≤ 3 * h ^ 2 * |shimizuC h k n| := by
  have hl := shimizuRho_normalized hh hq hq'
  rw [Metric.tendsto_atTop] at hl
  obtain ⟨N, hN⟩ := hl (h ^ 2) (by positivity)
  filter_upwards [eventually_ge_atTop N] with n hn
  have he := hN n hn
  rw [Real.dist_eq, abs_lt] at he
  have hp : 0 < h ^ 2 := by positivity
  have hneg : shimizuRho h k (n + 1) / shimizuC h k n < 0 := by linarith [he.2]
  have ha : h ^ 2 ≤ |shimizuRho h k (n + 1) / shimizuC h k n| ∧
      |shimizuRho h k (n + 1) / shimizuC h k n| ≤ 3 * h ^ 2 := by
    rw [abs_of_neg hneg]
    constructor <;> linarith [he.1, he.2]
  rw [abs_div] at ha
  have hd : 0 < |shimizuC h k n| := abs_pos.mpr (shimizuC_ne_zero hh hq n)
  exact ⟨(le_div_iff₀ hd).mp ha.1, (div_le_iff₀ hd).mp ha.2⟩

theorem shimizuRho_tendsto_zero {h : ℝ} (hh : 0 < h) {k : ℕ}
    (hq : 0 < shimizuQ h k) (hq' : shimizuQ h k < 1) :
    Tendsto (shimizuRho h k) atTop (𝓝 0) := by
  have ha := shimizuA_tendsto_one hh hq hq'
  have ht := ((ha.pow 2).sub (tendsto_const_nhds (x := (1 : ℝ)))).const_mul h
  change Tendsto (fun n => h * (shimizuA h k n ^ 2 - 1)) atTop (𝓝 0)
  simpa using ht

theorem shimizuRho_eventually_ne_zero {h : ℝ} (hh : 0 < h) {k : ℕ}
    (hq : 0 < shimizuQ h k) (hq' : shimizuQ h k < 1) :
    ∀ᶠ n in atTop, shimizuRho h k (n + 1) ≠ 0 := by
  filter_upwards [shimizuRho_eventual_bounds hh hq hq'] with n hn
  have hp : 0 < h ^ 2 * |shimizuC h k n| := by
    exact mul_pos (by positivity) (abs_pos.mpr (shimizuC_ne_zero hh hq n))
  exact abs_pos.mp (hp.trans_le hn.1)

/-- The current lower-left entry is negligible on the translation scale. -/
theorem shimizuC_over_rho {h : ℝ} (hh : 0 < h) {k : ℕ}
    (hq : 0 < shimizuQ h k) (hq' : shimizuQ h k < 1) :
    Tendsto (fun n => shimizuC h k (n + 1) / shimizuRho h k (n + 1))
      atTop (𝓝 0) := by
  have ht := ((tendsto_const_nhds (x := -h)).mul (shimizuC_limit hh hq hq')).div
    (shimizuRho_normalized hh hq hq') (mul_ne_zero (by norm_num) (pow_ne_zero _ hh.ne') : -2 * h ^ 2 ≠ 0)
  have ht' : Tendsto
      (fun n => (-h * shimizuC h k n) /
        (shimizuRho h k (n + 1) / shimizuC h k n)) atTop (𝓝 0) := by
    change Tendsto (fun n => (-h * shimizuC h k n) /
      (shimizuRho h k (n + 1) / shimizuC h k n)) atTop
      (𝓝 ((-h * 0) / (-2 * h ^ 2))) at ht
    simpa only [mul_zero, zero_div] using ht
  apply ht'.congr'
  filter_upwards [shimizuRho_eventually_ne_zero hh hq hq'] with n hn
  rw [shimizuC_succ]
  field_simp [shimizuC_ne_zero hh hq n, hn]


/-- The current entry is negligible at the current translation scale, with
no shift in the indexing. -/
theorem shimizuC_over_rho_limit {h : ℝ} (hh : 0 < h) {k : ℕ}
    (hq : 0 < shimizuQ h k) (hq' : shimizuQ h k < 1) :
    Tendsto (fun n => shimizuC h k n / shimizuRho h k n) atTop (𝓝 0) :=
  (tendsto_add_atTop_iff_nat 1).mp (shimizuC_over_rho hh hq hq')

open scoped Matrix

/-- The matrix `G_(n+1)` in section 3, obtained from the first column of
`G_n` by parabolic conjugation. -/
def shimizuGNext (h : ℝ) (k n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let a := shimizuA h k n
  let c := shimizuC h k n
  !![1 - h * a * c, h * a ^ 2; -h * c ^ 2, 1 + h * a * c]

/-- The basic small letter `G_(n+1) T⁻¹`, before a fixed conjugation. -/
def shimizuSmallLetter (h : ℝ) (k n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  shimizuGNext h k n * !![1, -h; 0, 1]

/-- Section 3's normalized limit for the basic small letter. The indexing
uses `G_(n+1)`, so its scale is `h * (a_n^2 - 1)`. -/
theorem shimizuSmallLetter_normalized {h : ℝ} (hh : 0 < h) {k : ℕ}
    (hq : 0 < shimizuQ h k) (hq' : shimizuQ h k < 1) :
    Tendsto (fun n => (shimizuRho h k n)⁻¹ •
      (shimizuSmallLetter h k n - 1))
      atTop (𝓝 (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ)) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  let u (n : ℕ) := h * shimizuA h k (n + 1) *
    (shimizuC h k (n + 1) / shimizuRho h k (n + 1))
  let v (n : ℕ) := h * shimizuC h k (n + 1) *
    (shimizuC h k (n + 1) / shimizuRho h k (n + 1))
  have ha : Tendsto (fun n => shimizuA h k (n + 1)) atTop (𝓝 1) :=
    (shimizuA_tendsto_one hh hq hq').comp (tendsto_add_atTop_nat 1)
  have hc : Tendsto (fun n => shimizuC h k (n + 1)) atTop (𝓝 0) :=
    (shimizuC_limit hh hq hq').comp (tendsto_add_atTop_nat 1)
  have hr := shimizuC_over_rho hh hq hq'
  have hu : Tendsto u atTop (𝓝 0) := by
    simpa only [u, mul_zero] using (ha.const_mul h).mul hr
  have hv : Tendsto v atTop (𝓝 0) := by
    simpa only [v, mul_zero] using (hc.const_mul h).mul hr
  have hb : Tendsto (fun n => 1 + h * u n) atTop (𝓝 1) := by
    simpa only [mul_zero, add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add (hu.const_mul h)
  have hd : Tendsto (fun n => u n + h * v n) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hu.add (hv.const_mul h)
  have hne := shimizuRho_eventually_ne_zero hh hq hq'
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_pi_nhds.mpr
  intro j
  fin_cases i <;> fin_cases j
  · change Tendsto (fun n => ((shimizuRho h k (n + 1))⁻¹ •
      (shimizuSmallLetter h k (n + 1) - 1)) 0 0) atTop (𝓝 0)
    have ht : Tendsto (fun n => -u n) atTop (𝓝 0) := by simpa using hu.neg
    apply ht.congr'
    filter_upwards with n
    simp [u, shimizuSmallLetter, shimizuGNext, div_eq_mul_inv]
    ring
  · change Tendsto (fun n => ((shimizuRho h k (n + 1))⁻¹ •
      (shimizuSmallLetter h k (n + 1) - 1)) 0 1) atTop (𝓝 1)
    apply hb.congr'
    filter_upwards [hne] with n hn
    simp [u, shimizuSmallLetter, shimizuGNext, div_eq_mul_inv]
    field_simp [hn]
    simp only [shimizuRho]
    ring
  · change Tendsto (fun n => ((shimizuRho h k (n + 1))⁻¹ •
      (shimizuSmallLetter h k (n + 1) - 1)) 1 0) atTop (𝓝 0)
    have ht : Tendsto (fun n => -v n) atTop (𝓝 0) := by simpa using hv.neg
    apply ht.congr'
    filter_upwards with n
    simp [v, shimizuSmallLetter, shimizuGNext, div_eq_mul_inv]
    ring
  · change Tendsto (fun n => ((shimizuRho h k (n + 1))⁻¹ •
      (shimizuSmallLetter h k (n + 1) - 1)) 1 1) atTop (𝓝 0)
    apply hd.congr'
    filter_upwards with n
    simp [u, v, shimizuSmallLetter, shimizuGNext, div_eq_mul_inv]
    ring

end

#print axioms shimizuA_succ
#print axioms shimizuC_succ
#print axioms shimizuC_rate
#print axioms shimizuC_ne_zero
#print axioms shimizuC_succ_neg
#print axioms shimizuA_bounded
#print axioms shimizuA_error
#print axioms shimizuC_tendsto_zero
#print axioms shimizuA_tendsto_one
#print axioms shimizuC_limit
#print axioms shimizuRho_succ
#print axioms shimizuRho_rate
#print axioms shimizuRho_normalized
#print axioms shimizuRho_eventual_bounds
#print axioms shimizuRho_tendsto_zero
#print axioms shimizuRho_eventually_ne_zero
#print axioms shimizuC_over_rho
#print axioms shimizuC_over_rho_limit
#print axioms shimizuSmallLetter_normalized

end KPR

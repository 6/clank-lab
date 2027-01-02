import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact speed scales and outer measure of the union of departure exceptions

The base speed is real. No rounding of the base, upper cutoff on the speed,
measurability of the exceptional sets, or independence between scales is used.
-/

noncomputable section
namespace SixSeven.Flight
open Filter MeasureTheory
open scoped Topology ENNReal

def scale (v : ℝ) (j : ℕ) : ℝ := 2 ^ j * v

@[simp] lemma scale_zero (v : ℝ) : scale v 0 = v := by simp [scale]

lemma scale_succ (v : ℝ) (j : ℕ) : scale v (j+1) = 2 * scale v j := by
  unfold scale
  rw [pow_succ]
  ring

lemma le_scale {v : ℝ} (hv : 0 ≤ v) (j : ℕ) : v ≤ scale v j :=
  le_mul_of_one_le_left hv (one_le_pow₀ one_le_two)

lemma scale_pos {v : ℝ} (hv : 0 < v) (j : ℕ) : 0 < scale v j :=
  hv.trans_le (le_scale hv.le j)

lemma scale_strictMono {v : ℝ} (hv : 0 < v) : StrictMono (scale v) := by
  apply strictMono_nat_of_lt_succ
  intro j
  rw [scale_succ]
  linarith [scale_pos hv j]

/-- The half-open speed bin is unique even at an exact power of two. -/
lemma existsUnique_scale {v w : ℝ} (hv : 0 < v) (hw : v ≤ w) :
    ∃! j : ℕ, scale v j ≤ w ∧ w < 2 * scale v j := by
  obtain ⟨j, hj, hj'⟩ := exists_nat_pow_near ((one_le_div hv).mpr hw) (one_lt_two : (1:ℝ) < 2)
  have h₁ : scale v j ≤ w := (le_div_iff₀ hv).mp hj
  have h₂ : w < scale v (j+1) := (div_lt_iff₀ hv).mp hj'
  refine ⟨j, ⟨h₁, by rwa [← scale_succ]⟩, ?_⟩
  rintro i ⟨hi, hi'⟩
  rw [← scale_succ] at hi'
  exact le_antisymm (Nat.le_of_lt_succ ((scale_strictMono hv).lt_iff_lt.mp (hi.trans_lt h₂)))
    (Nat.le_of_lt_succ ((scale_strictMono hv).lt_iff_lt.mp (h₁.trans_lt hi')))

/-- Exact sum for the decaying power, including its dependence on the base. -/
theorem hasSum_scale {v r : ℝ} (hv : 0 < v) (hr : r < 0) (C : ℝ) :
    HasSum (fun j => C * scale v j ^ r) ((1 - (2:ℝ) ^ r)⁻¹ * (C * v ^ r)) := by
  have H := (hasSum_geometric_of_lt_one (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) r)
    (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two hr)).mul_right (C * v ^ r)
  convert H using 1
  funext j
  rw [scale, Real.mul_rpow (by positivity) hv.le,
    ← Real.rpow_pow_comm (by norm_num : (0:ℝ) ≤ 2)]
  ring

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {bad : ℝ → Set X}

/-- The exceptional set includes arbitrarily large ejection speeds. -/
def exceptions (bad : ℝ → Set X) (v : ℝ) := ⋃ j : ℕ, bad (scale v j)

theorem measure_exceptions_le {v r C : ℝ} (hv : 0 < v) (hr : r < 0) (hC : 0 ≤ C)
    (h : ∀ w ≥ v, μ (bad w) ≤ ENNReal.ofReal (C * w ^ r)) :
    μ (exceptions bad v) ≤ ENNReal.ofReal ((1 - (2:ℝ) ^ r)⁻¹ * (C * v ^ r)) := by
  have H := hasSum_scale hv hr C
  rw [← H.tsum_eq, ENNReal.ofReal_tsum_of_nonneg
    (fun j => mul_nonneg hC (Real.rpow_nonneg (scale_pos hv j).le r)) H.summable]
  exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun j => h _ (le_scale hv.le j))

theorem tendsto_measure_exceptions {r C : ℝ} (hr : r < 0) (hC : 0 ≤ C)
    (h : ∀ᶠ w in atTop, μ (bad w) ≤ ENNReal.ofReal (C * w ^ r)) :
    Tendsto (fun v => μ (exceptions bad v)) atTop (𝓝 0) := by
  have hpow : Tendsto (fun v : ℝ => v ^ r) atTop (𝓝 0) := by
    simpa using tendsto_rpow_neg_atTop (neg_pos.mpr hr)
  have hlim := ENNReal.tendsto_ofReal ((hpow.const_mul C).const_mul (1 - (2:ℝ) ^ r)⁻¹)
  simp only [mul_zero, ENNReal.ofReal_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  obtain ⟨a, ha⟩ := eventually_atTop.1 h
  filter_upwards [eventually_gt_atTop 0, eventually_ge_atTop a] with v hv hva
  exact measure_exceptions_le hv hr hC fun w hw => ha w (hva.trans hw)

/-- Use one third of the strict margin to absorb any fixed log loss. The
remaining two thirds pay for the threshold and its exceptional volume. -/
lemma log_cost_le {r : ℝ} (hr : r < 0) (p : ℝ) :
    ∀ᶠ v : ℝ in atTop, Real.log v ^ p * v ^ r ≤ v ^ (r / 3) * v ^ (r / 3) := by
  have hh := (isLittleO_log_rpow_rpow_atTop p (show 0 < -r/3 by linarith)).bound one_pos
  filter_upwards [hh, eventually_gt_atTop 0] with v h hv
  rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hv.le _)] at h
  calc
    _ ≤ v ^ (-r/3) * v ^ r :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans h) (Real.rpow_nonneg hv.le _)
    _ = _ := by rw [← Real.rpow_add hv, ← Real.rpow_add hv]; ring_nf

/-- A weighted outer measure estimate, as supplied by occupation, suffices.
The same positive threshold is charged to every bad orbit at a given speed. -/
theorem measure_bad_le {r C p : ℝ} (hr : r < 0) (hC : 0 ≤ C)
    (h : ∀ᶠ v in atTop, ENNReal.ofReal (v ^ (r / 3)) * μ (bad v) ≤
      ENNReal.ofReal (C * (Real.log v ^ p * v ^ r))) :
    ∀ᶠ v in atTop, μ (bad v) ≤ ENNReal.ofReal (C * v ^ (r / 3)) := by
  filter_upwards [h, log_cost_le hr p, eventually_gt_atTop 0] with v hv hl hv₀
  have ht := Real.rpow_pos_of_pos hv₀ (r / 3)
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr ht).ne'
    ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul ht.le]
  refine hv.trans (ENNReal.ofReal_le_ofReal ?_)
  exact (mul_le_mul_of_nonneg_left hl hC).trans_eq (by ring)

/-- Simultaneous exclusion for the whole dyadic family, with no measurability
assumption on the sets of orbits. -/
theorem dyadic_occupation_limit {r C p : ℝ} (hr : r < 0) (hC : 0 ≤ C)
    (h : ∀ᶠ v in atTop, ENNReal.ofReal (v ^ (r / 3)) * μ (bad v) ≤
      ENNReal.ofReal (C * (Real.log v ^ p * v ^ r))) :
    Tendsto (fun v => μ (exceptions bad v)) atTop (𝓝 0) :=
  tendsto_measure_exceptions (by linarith : r / 3 < 0) hC (measure_bad_le hr hC h)

/-- Outside that union the thresholds for all speeds are bounded by the
threshold at the base. -/
lemma threshold_le {v r : ℝ} (hv : 0 < v) (hr : r < 0) (j : ℕ) :
    scale v j ^ (r / 3) ≤ v ^ (r / 3) :=
  Real.rpow_le_rpow_of_nonpos hv (le_scale hv.le j) (by linarith)

end SixSeven.Flight

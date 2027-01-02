import Flight.Dyadic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
# Crossing payments

All the intervals are charged to one integral. Half-open intervals allow
for a common endpoint. The rate is the one in the departure lemma, including
the square of the speed ratio.
-/

noncomputable section
namespace SixSeven.Flight
open MeasureTheory Set
open scoped ENNReal

variable {ι : Type*} {J : Finset ι} {a b : ι → ℝ} {T : ℝ}

theorem sum_intervals_le (f : ℝ → ℝ≥0∞)
    (hd : (J : Set ι).PairwiseDisjoint fun i => Ioc (a i) (b i))
    (hr : ∀ i ∈ J, 0 ≤ a i ∧ b i ≤ T) :
    ∑ i ∈ J, (∫⁻ t in Ioc (a i) (b i), f t) ≤ ∫⁻ t in Icc 0 T, f t := by
  rw [← lintegral_biUnion_finset hd (fun _ _ => measurableSet_Ioc)]
  apply lintegral_mono_set
  exact iUnion₂_subset fun i hi =>
    Ioc_subset_Icc_self.trans (Icc_subset_Icc (hr i hi).1 (hr i hi).2)

theorem sum_lengths_le (hT : 0 ≤ T)
    (hd : (J : Set ι).PairwiseDisjoint fun i => Ioc (a i) (b i))
    (hr : ∀ i ∈ J, 0 ≤ a i ∧ b i ≤ T) :
    ∑ i ∈ J, (b i - a i) ≤ T := by
  have h := sum_intervals_le (fun _ => 1) hd hr
  simp only [setLIntegral_const, one_mul, Real.volume_Ioc, Real.volume_Icc, sub_zero] at h
  refine (ENNReal.ofReal_le_ofReal_iff hT).mp (le_trans ?_ h)
  calc
    _ ≤ ENNReal.ofReal (∑ i ∈ J, max (b i - a i) 0) :=
      ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun _ _ => le_max_left _ _)
    _ = _ := by
      rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => le_max_right _ _)]
      simp

/-- Apply to the incoming subintervals, one per completed visit. -/
theorem visit_count_le {v s C : ℝ} (hT : 0 ≤ T) (hs : 0 < s)
    (hd : (J : Set ι).PairwiseDisjoint fun i => Ioc (a i) (b i))
    (hr : ∀ i ∈ J, 0 ≤ a i ∧ b i ≤ T)
    (hCv : 0 ≤ C * v) (ht : ∀ i ∈ J, s ≤ C * v * (b i - a i)) :
    (J.card : ℝ) ≤ C * T * v / s := by
  rw [le_div_iff₀ hs]
  calc
    _ = ∑ _i ∈ J, s := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ J, C * v * (b i - a i) := Finset.sum_le_sum ht
    _ = C * v * ∑ i ∈ J, (b i - a i) := by rw [Finset.mul_sum]
    _ ≤ C * v * T := mul_le_mul_of_nonneg_left (sum_lengths_le hT hd hr) hCv
    _ = _ := by ring

def weight (s v p : ℝ) : ℝ := p / s * (p / v) ^ 2

lemma weight_mono {s v p w : ℝ} (hs : 0 < s) (hv : 0 < v) (hw : 0 ≤ w) (hp : w ≤ p) :
    weight s v w ≤ weight s v p := by
  unfold weight
  have := hw.trans hp
  gcongr

/-- The full exit shell at momentum comparable to w pays a multiple of
(w/v)². In particular w = v pays a constant independent of the shell. -/
theorem crossing_payment {s v w C l r : ℝ} (hs : 0 < s) (hv : 0 < v) (hw : 0 < w)
    (hC : 0 < C) (ht : s ≤ C * w * (r - l)) {f : ℝ → ℝ≥0∞}
    (hf : ∀ t ∈ Ioc l r, ENNReal.ofReal (weight s v (w / 2)) ≤ f t) :
    ENNReal.ofReal ((w / v) ^ 2 / (8 * C)) ≤ ∫⁻ t in Ioc l r, f t := by
  refine le_trans ?_ (setLIntegral_mono' measurableSet_Ioc hf)
  have hn : 0 ≤ weight s v (w/2) := by unfold weight; positivity
  rw [setLIntegral_const, Real.volume_Ioc, ← ENNReal.ofReal_mul hn]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ = weight s v (w/2) * (s / (C*w)) := by unfold weight; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((div_le_iff₀' (by positivity : 0 < C*w)).mpr ht) hn

theorem sum_crossing_payments {s v C : ℝ} {w : ι → ℝ} {f : ℝ → ℝ≥0∞}
    (hs : 0 < s) (hv : 0 < v) (hC : 0 < C)
    (hd : (J : Set ι).PairwiseDisjoint fun i => Ioc (a i) (b i))
    (hr : ∀ i ∈ J, 0 ≤ a i ∧ b i ≤ T)
    (hw : ∀ i ∈ J, 0 < w i)
    (ht : ∀ i ∈ J, s ≤ C * w i * (b i - a i))
    (hf : ∀ i ∈ J, ∀ t ∈ Ioc (a i) (b i), ENNReal.ofReal (weight s v (w i / 2)) ≤ f t) :
    ENNReal.ofReal ((∑ i ∈ J, (w i / v) ^ 2) / (8 * C)) ≤ ∫⁻ t in Icc 0 T, f t := by
  rw [Finset.sum_div, ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  exact (Finset.sum_le_sum fun i hi =>
    crossing_payment hs hv (hw i hi) hC (ht i hi) (hf i hi)).trans (sum_intervals_le f hd hr)

end SixSeven.Flight

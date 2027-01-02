import Flight.Fraction
import Flight.Adjacent

/-! # Joint measure from a projected bound and one momentum restriction

Only the restricting window needs to be measurable. The projection may
itself have been obtained by existentially quantifying over momenta. -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set MeasureTheory Metric
open scoped ENNReal
set_option synthInstance.maxSize 3072
variable [Setting] {ι : Type} [Fintype ι] {i j : ι} {U P R θ A : ℝ}
local notation "d" => Setting.d

def fee (θ : ℝ) := ballVolume d + 2 * (4/|θ|)^(d-1) * ballVolume (d-1)

lemma fee_nn (θ : ℝ) : 0 ≤ fee θ :=
  add_nonneg (ballVolume_nonneg _) (mul_nonneg (by positivity) (ballVolume_nonneg _))

lemma fraction {k : ℕ} (hk : k ≤ d-1) (hd : 1 ≤ d) {x : Space} (u : Space)
    (hu : 0 < U) (hx : U/2 < ‖x‖) (hp : 0 < P) (hr : 0 < R) (hθ : θ ≠ 0) :
    volume (edgeWindow x u θ P R) ≤
      ENNReal.ofReal (fee θ * P^d * (min 1 (R/U/P))^k) := by
  have hn : 0 < ‖x‖ := by linarith
  have hb := ballVolume_nonneg (d-1)
  have hb' := ballVolume_nonneg d
  have ht : 0 < |θ| := abs_pos.mpr hθ
  apply (edge_volume u hn hθ hp.le hr.le).trans
  rcases le_total 1 (R/U/P) with h|h
  · apply min_le_of_left_le
    rw [min_eq_left h,one_pow,mul_one,mul_comm (P^d)]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  apply min_le_of_right_le
  rw [← ENNReal.ofReal_mul (by positivity), min_eq_right h]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ 2*P*((4/|θ| *(R/U))^(d-1)*ballVolume (d-1)) := by
      have : 2*(R/|θ|)/‖x‖ ≤ 4/|θ| *(R/U) := by field_simp; linarith
      gcongr
    _ = (2*(4/|θ|)^(d-1)*ballVolume (d-1))*P^d*(R/U/P)^(d-1) := by
      rw [show P^d = P^(d-1)*P by rw [←pow_succ,Nat.sub_add_cancel hd],mul_pow,div_pow (R/U)]
      field_simp
    _ ≤ _ := mul_le_mul
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hb') (by positivity))
      (pow_le_pow_of_le_one (by positivity) h hk) (by positivity)
      (mul_nonneg (fee_nn _) (by positivity))

def test (i j : ι) (θ P U R : ℝ) : Set (FullPhase ι × Space) :=
  {a | U/2 < ‖a.1.1 j-a.1.1 i‖ ∧ a.2 ∈ edgeWindow (a.1.1 j-a.1.1 i) (a.1.2 j-a.1.2 i) θ P R}

lemma test_measurable : MeasurableSet (test i j θ P U R) := by
  rw [test, ofPred_and]
  refine MeasurableSet.inter (isOpen_lt continuous_const (by fun_prop)).measurableSet ?_
  change MeasurableSet {a : FullPhase ι × Space | ‖a.2‖ ≤ P ∧ ∀ b c : Space, ‖b‖ = 1 → ‖c‖ = 1 →
    |wedge (a.1.1 j-a.1.1 i) (a.1.2 j-a.1.2 i + θ • a.2) b c| ≤ R}
  simp only [ofPred_and,ofPred_forall]
  apply IsClosed.measurableSet
  refine (isClosed_le (by fun_prop) continuous_const).inter ?_
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_le (by unfold wedge; fun_prop) continuous_const

lemma charge {S : Set (FullPhase ι × Space)} {T : Set (FullPhase ι)} {k : ℕ}
    (hk : k ≤ d-1) (hd : 1 ≤ d) (hu : 0 < U) (hp : 0 < P) (hr : 0 < R) (hθ : θ ≠ 0)
    (ht : volume T ≤ ENNReal.ofReal A)
    (hs : ∀ a ∈ S, a.1 ∈ T ∧ a ∈ test i j θ P U R) :
    volume S ≤ ENNReal.ofReal (fee θ * P^d * (min 1 (R/U/P))^k * A) := by
  let T' := toMeasurable volume T
  have hm : MeasurableSet T' := measurableSet_toMeasurable _ _
  let E := (Prod.fst ⁻¹' T') ∩ test i j θ P U R
  have he : MeasurableSet E := (measurable_fst hm).inter test_measurable
  have hf := fee_nn θ
  apply le_trans (measure_mono (show S ⊆ E from fun a h =>
    ⟨subset_toMeasurable _ _ (hs _ h).1,(hs _ h).2⟩))
  rw [Measure.volume_eq_prod,Measure.prod_apply he, ENNReal.ofReal_mul (by positivity)]
  have ht' : volume T' ≤ ENNReal.ofReal A := by simpa only [T',measure_toMeasurable] using ht
  apply le_trans _ (mul_le_mul_right ht' _)
  rw [← lintegral_indicator_const hm]
  apply lintegral_mono
  intro z
  by_cases h : z ∈ T' ∧ U/2 < ‖z.1 j-z.1 i‖
  · rw [indicator_of_mem h.1]
    apply le_trans _ (fraction hk hd (z.2 j-z.2 i) hu h.2 hp hr hθ)
    exact measure_mono fun p h => h.2.2
  · have : Prod.mk z ⁻¹' E = ∅ := eq_empty_iff_forall_notMem.mpr fun _ he => h ⟨he.1,he.2.1⟩
    dsimp only
    rw [this,measure_empty]
    exact bot_le

end SixSeven.Flight.Twin

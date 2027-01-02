import Flight.Physical
import Flight.ScatterVolume

/-! # Integrated tube after removing the shear at fixed scattered momentum -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set MeasureTheory Metric Module
open scoped ENNReal RealInnerProductSpace
set_option synthInstance.maxSize 4096

variable [Setting] {n : ℕ} {v z : ℝ}

def tube (n : ℕ) (v z : ℝ) : Set (Space × Space) := {r | InTube n v z r.1 r.2}

lemma measurable_tube (n : ℕ) (v z : ℝ) : MeasurableSet (tube n v z) := by
  have he : tube n v z = {r : Space × Space | 0 < ‖r.2‖ ∧ ‖r.2‖ ≤ radius v z ∧
      |along r.1 r.2| ≤ span n v z ∧ ‖r.1 - along r.1 r.2 • r.2‖ ≤ aperture n v z} :=
    Set.ext fun _ => ⟨fun h => ⟨h.pos,h.cap,h.time,h.perp⟩,fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩⟩
  rw [he]
  simp only [ofPred_and]
  exact (measurableSet_lt measurable_const measurable_snd.norm).inter
    ((measurableSet_le measurable_snd.norm measurable_const).inter
      ((measurableSet_le (continuous_abs.measurable.comp along_measurable) measurable_const).inter
        (measurableSet_le (measurable_fst.sub (along_measurable.smul measurable_snd)).norm
          measurable_const)))

def tubeCost (n : ℕ) (v z : ℝ) :=
  radius v z * (2*span n v z) * (aperture n v z ^ (Setting.d-1) * ballVolume (Setting.d-1))

lemma tubeCost_nn (n : ℕ) (hv : 0 < v) (z : ℝ) : 0 ≤ tubeCost n v z := by
  have := ballVolume_nonneg (Setting.d-1)
  unfold tubeCost radius span aperture
  positivity

lemma tube_slice (hv : 0 < v) (z : ℝ) (n : ℕ) (p : Space) :
    volume ((fun y => (y,p)) ⁻¹' tube n v z) ≤ ENNReal.ofReal (tubeCost n v z) := by
  let S := (fun y => (y,p)) ⁻¹' tube n v z
  have hs : MeasurableSet S := measurable_prodMk_right (measurable_tube n v z)
  rcases S.eq_empty_or_nonempty with he|⟨y,hy⟩
  · change volume S ≤ _; rw [he,measure_empty]; exact bot_le
  change InTube n v z y p at hy
  let I := Icc (-span n v z) (span n v z)
  have ht : 0 ≤ span n v z := (Real.rpow_pos_of_pos hv _).le
  have ha : 0 ≤ aperture n v z := (Real.rpow_pos_of_pos hv _).le
  have hu := tube_integral hy.pos ha ((measurable_const (a := (1:ℝ≥0∞))).indicator hs) (I.indicator (fun _ => 1)) (by
    intro y
    by_cases h : y ∈ S
    · rw [indicator_of_mem h]
      change InTube n v z y p at h
      rw [indicator_of_mem (mem_closedBall_zero_iff.mpr h.perp),indicator_of_mem
        (show along y p ∈ I from abs_le.mp h.time)]
    · rw [indicator_of_notMem h]; exact bot_le)
  rw [lintegral_indicator hs,lintegral_indicator measurableSet_Icc,setLIntegral_const,
    setLIntegral_const,one_mul,one_mul,Real.volume_Icc,sub_neg_eq_add,←two_mul] at hu
  unfold tubeCost
  rw [ENNReal.ofReal_mul (mul_nonneg ((norm_nonneg _).trans hy.cap) (by positivity)),
    ENNReal.ofReal_mul ((norm_nonneg _).trans hy.cap),mul_assoc]
  exact hu.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hy.cap) _)

lemma tube_average (hv : 0 < v) (z : ℝ) (n : ℕ) {g : Space → ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ r, (tube n v z).indicator (g ∘ Prod.snd) r) ≤
      ENNReal.ofReal (tubeCost n v z) * ∫⁻ p, g p := by
  rw [Measure.volume_eq_prod,lintegral_prod_symm _ ((hg.comp measurable_snd).indicator
    (measurable_tube n v z)).aemeasurable,←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun p => ?_
  change (∫⁻ y, ((fun x => (x,p)) ⁻¹' tube n v z).indicator (fun _ => g p) y) ≤ _
  rw [lintegral_indicator (measurable_prodMk_right (measurable_tube n v z)),setLIntegral_const,mul_comm]
  exact mul_le_mul_left (tube_slice hv z n p) _

end SixSeven.Flight.Twin

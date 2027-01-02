import Flight.Fiber
import Flight.InternalShell

/-! # Energy width integrated over the hard binary -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody MeasureTheory Set Metric
open scoped ENNReal
variable [Setting]
local notation "D" => Setting.d

def power := ((D:ℝ)+2)/2
def binaryCoeff (B W : ℝ) :=
  (D*ballVolume D*B^(D-2)*(2*W)) * ((D:ℝ)*ballVolume D/power)

lemma power_pos : 0 < power := by unfold power; positivity

lemma binaryCoeff_nn {B W : ℝ} (hb : 0 ≤ B) (hw : 0 ≤ W) : 0 ≤ binaryCoeff B W := by
  have := power_pos
  have := ballVolume_nonneg D
  unfold binaryCoeff
  positivity

theorem binary_slice {r B W : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ B) (hw : 0 ≤ W)
    {S : Set (Space × Space)} (hs : MeasurableSet S)
    (h : ∀ x k, (x,k) ∈ S → 0 < ‖x‖ ∧ ‖x‖ ≤ r ∧ ‖k‖ ≤ B * ‖x‖ ^ (-(1/2:ℝ)))
    (hk : ∀ x k k', (x,k) ∈ S → (x,k') ∈ S → ‖k‖^2 - ‖k'‖^2 ≤ W) :
    volume S ≤ ENNReal.ofReal (binaryCoeff B W * r^power) := by
  let e := (D:ℝ)-power
  let C := D*ballVolume D*B^(D-2)*(2*W)
  have hc : 0 ≤ C := by have := ballVolume_nonneg D; unfold C; positivity
  have he : e < D := sub_lt_self _ power_pos
  rw [Measure.volume_eq_prod,Measure.prod_apply hs]
  refine le_trans (b := ∫⁻ x in closedBall (0:Space) r,
    ENNReal.ofReal C * ENNReal.ofReal (‖x‖ ^ (-e))) ?_ ?_
  · rw [← lintegral_indicator measurableSet_closedBall]
    refine lintegral_mono fun x => ?_
    let A := Prod.mk x ⁻¹' S
    rcases A.eq_empty_or_nonempty with hem|⟨k,hk'⟩
    · change volume A ≤ _; rw [hem,measure_empty]; exact bot_le
    obtain ⟨hx,hr',_⟩ := h x k hk'
    rw [indicator_of_mem (by simpa using hr')]
    refine (annulus_width (by positivity : 0 ≤ B*‖x‖^(-(1/2:ℝ))) hw
      (fun k h' => (h x k h').2.2) (fun k h' j hj => hk x k j h' hj)).trans_eq ?_
    rw [← ENNReal.ofReal_mul hc,mul_pow]
    have hpow : (‖x‖ ^ (-(1/2:ℝ)))^(D-2) = ‖x‖ ^ (-e) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hx.le,Nat.cast_sub Setting.two_le,Nat.cast_ofNat]
      unfold e power
      congr 1
      ring
    rw [hpow]
    unfold C
    congr 1
    ring
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (lintegral_rpow_ball he hr) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hc,show (D:ℝ)-e = power by unfold e; ring,←mul_assoc]
  rfl

end SixSeven.Flight.Twin

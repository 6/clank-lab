import Flight.Fraction
import Flight.InternalShell

/-! # Internal phase volume with transverse momentum control

Allow a radial bound P / √|y|. A constant speed cap L on a ball of
radius r is covered by P = L √r. This one integral handles both the
slow torque test and constant speed tests. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory Metric
open scoped ENNReal
variable [Setting]
local notation "d" => Setting.d

lemma annulus_width {b W : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ W)
    {S : Set Space} (h : ∀ k ∈ S, ‖k‖ ≤ b)
    (hk : ∀ k ∈ S, ∀ k' ∈ S, ‖k‖^2 - ‖k'‖^2 ≤ W) :
    volume S ≤ ENNReal.ofReal (d * ballVolume d * b^(d-2) * (2*W)) := by
  rcases S.eq_empty_or_nonempty with hS|⟨k,he⟩
  · simp [hS]
  refine le_trans (measure_mono ?_) (annulus_volume hb (by positivity : 0 ≤ 2*W) (‖k‖^2-W))
  intro k' hk'
  exact ⟨h _ hk',by linarith [hk _ he _ hk'],by linarith [hk _ hk' _ he]⟩

def sliceCoeff (W : ℝ) :=
  (d * ballVolume d * (2*W)) * 2 * 2^(d-1) * ballVolume (d-1) *
    (d * ballVolume d / (1/2))

lemma sliceCoeff_nonneg {W : ℝ} (hw : 0 ≤ W) : 0 ≤ sliceCoeff W := by
  have := ballVolume_nonneg d
  have := ballVolume_nonneg (d-1)
  unfold sliceCoeff
  positivity

lemma spin_slice {r b W P J : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) (hw : 0 ≤ W)
    (hp : 0 ≤ P) (hj : 0 ≤ J) {S : Set (Space × Space × Space)} (hs : MeasurableSet S)
    (h : ∀ y p k, (y,p,k) ∈ S → ‖y‖ ≤ r ∧ ‖k‖ ≤ b ∧
      ‖p‖ * Real.sqrt ‖y‖ ≤ P ∧ ∀ a c : Space, ‖a‖ = 1 → ‖c‖ = 1 → |wedge y p a c| ≤ J)
    (hk : ∀ y p k k', (y,p,k) ∈ S → (y,p,k') ∈ S → ‖k‖^2 - ‖k'‖^2 ≤ W) :
    volume S ≤ ENNReal.ofReal (sliceCoeff W * b^(d-2) * P * J^(d-1) * Real.sqrt r) := by
  let e := (d:ℝ)-1/2
  have he : e < d := by unfold e; linarith
  let A := d * ballVolume d * b^(d-2) * (2*W)
  let C := A * (2*P) * ((2*J)^(d-1)*ballVolume (d-1))
  have := ballVolume_nonneg d
  have := ballVolume_nonneg (d-1)
  have hA : 0 ≤ A := by unfold A; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  rw [Measure.volume_eq_prod,Measure.prod_apply hs]
  refine le_trans (b := ∫⁻ y in closedBall (0:Space) r,
    ENNReal.ofReal C * ENNReal.ofReal (‖y‖ ^ (-e))) ?_ ?_
  · rw [← lintegral_indicator measurableSet_closedBall]
    apply lintegral_mono_ae
    have ha : ∀ᵐ y : Space, y ≠ 0 := by simp [ae_iff]
    filter_upwards [ha] with y hy
    have hy' := norm_pos_iff.mpr hy
    let B := Prod.mk y ⁻¹' S
    rcases B.eq_empty_or_nonempty with hem|⟨⟨p,k⟩,hpk⟩
    · rw [show Prod.mk y ⁻¹' S = ∅ from hem,measure_empty]; exact bot_le
    rw [indicator_of_mem (mem_closedBall_zero_iff.mpr (h y p k hpk).1)]
    let L := P / Real.sqrt ‖y‖
    have hl : 0 ≤ L := by unfold L; positivity
    have hB : volume B ≤ ENNReal.ofReal A * volume (edgeWindow y 0 1 L J) := by
      refine product_cap (measurable_prodMk_left hs) (closed_edgeWindow _ _ _ _ _).measurableSet ?_ ?_
      · intro p k hpk
        obtain ⟨_,_,hv,hj'⟩ := h y p k hpk
        exact ⟨(le_div_iff₀ (Real.sqrt_pos.mpr hy')).mpr hv,by simpa using hj'⟩
      intro p _
      exact annulus_width hb hw (fun k hk => (h y p k hk).2.1)
        (fun k he k' he' => hk y p k k' he he')
    refine hB.trans ((mul_le_mul_right ((edge_volume 0 hy' one_ne_zero hl hj).trans
      (min_le_right _ _)) _).trans_eq ?_)
    rw [abs_one,div_one,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hA,
      ← ENNReal.ofReal_mul hC]
    have heq : ‖y‖ ^ (-e) = (Real.sqrt ‖y‖ * ‖y‖^(d-1))⁻¹ := by
      rw [Real.rpow_neg hy'.le,Real.sqrt_eq_rpow,← Real.rpow_natCast,← Real.rpow_add hy']
      have : 1 ≤ d := by have := Setting.two_le; omega
      rw [Nat.cast_sub this,Nat.cast_one]
      unfold e
      congr 3
      ring
    rw [heq]
    unfold C L
    rw [← mul_div_assoc,div_pow]
    congr 1
    ring
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (lintegral_rpow_ball he hr) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hC,show (d:ℝ)-e = 1/2 by unfold e; ring,← Real.sqrt_eq_rpow]
  unfold sliceCoeff C A
  rw [mul_pow (2:ℝ) J]
  congr 1
  ring

end SixSeven.Flight

import Common.PairShell

/-! # The full internal momentum shell, with or without a speed weight

Slice first in binary momentum at fixed third momentum. Only differences
of squared norms on a fiber matter, so the center need not be measurable.
Both momenta have the same inverse square-root bound in binary separation. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory Metric
open scoped ENNReal

lemma product_cap {X Y : Type*} [MeasureSpace X] [MeasureSpace Y] [SFinite (volume : Measure Y)]
    {S : Set (X × Y)} (hs : MeasurableSet S) {A : Set X} (ha : MeasurableSet A)
    (hx : ∀ x y, (x,y) ∈ S → x ∈ A) {B : ℝ≥0∞}
    (hy : ∀ x ∈ A, volume (Prod.mk x ⁻¹' S) ≤ B) : volume S ≤ B * volume A := by
  rw [Measure.volume_eq_prod,Measure.prod_apply hs,← setLIntegral_const,← lintegral_indicator ha]
  apply lintegral_mono
  intro x
  by_cases h : x ∈ A
  · rw [indicator_of_mem h]; exact hy x h
  have he : Prod.mk x ⁻¹' S = ∅ := eq_empty_of_forall_notMem fun y e => h (hx x y e)
  simp [he]

variable [Setting]
local notation "d" => Setting.d

def shellCoeff (W : ℝ) := d * ballVolume d * (2*W) * ballVolume d * ballVolume d

lemma momentum_slice {r b W : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ b) (hw : 0 ≤ W)
    {S : Set (Space × Space × Space)} (hs : MeasurableSet S)
    (h : ∀ y p k, (y,p,k) ∈ S → ‖y‖ ≤ r ∧ ‖p‖ ≤ b ∧ ‖k‖ ≤ b)
    (hk : ∀ y p k k', (y,p,k) ∈ S → (y,p,k') ∈ S → ‖k‖^2 - ‖k'‖^2 ≤ W) :
    volume S ≤ ENNReal.ofReal (shellCoeff W * r^d * b^(d-2) * b^d) := by
  have hc := ballVolume_nonneg d
  let B := ENNReal.ofReal (d * ballVolume d * b^(d-2) * (2*W))
  have ha (y : Space) (p : Space) : volume {k | (y,p,k) ∈ S} ≤ B := by
    by_cases he : ∃ k, (y,p,k) ∈ S
    · obtain ⟨k,he⟩ := he
      refine le_trans (measure_mono ?_) (annulus_volume hb (by positivity : 0 ≤ 2*W) (‖k‖^2-W))
      intro k' hk'
      exact ⟨(h _ _ _ hk').2.2,by linarith [hk _ _ _ _ he hk'],by linarith [hk _ _ _ _ hk' he]⟩
    have hem : {k | (y,p,k) ∈ S} = ∅ := eq_empty_of_forall_notMem fun k e => he ⟨k,e⟩
    simp [hem]
  have hp (y : Space) : volume (Prod.mk y ⁻¹' S) ≤ B * volume (closedBall (0:Space) b) := by
    refine product_cap (measurable_prodMk_left hs) measurableSet_closedBall ?_ (fun p _ => ha y p)
    intro p k hpk
    simpa using (h y p k hpk).2.1
  refine (product_cap hs (measurableSet_closedBall (x := (0:Space)) (ε := r))
    (fun y z hy => by simpa using (h y z.1 z.2 hy).1) (fun y _ => hp y)).trans_eq ?_
  rw [volume_closed_ball finrank_space _ hb,volume_closed_ball finrank_space _ hr]
  unfold B shellCoeff
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

def internalCoeff (W B f : ℝ) :=
  shellCoeff W * B^(d-2) * B^d * (d * ballVolume d / (1-f))

lemma internalCoeff_nonneg {W B f : ℝ} (hw : 0 ≤ W) (hb : 0 ≤ B) (hf : f < 1) :
    0 ≤ internalCoeff W B f := by
  have := ballVolume_nonneg d
  have := sub_pos.mpr hf
  unfold internalCoeff shellCoeff
  positivity

abbrev Internal := Space × Space × Space × Space

theorem internal_shell {r B W f : ℝ} (hr : 0 ≤ r) (hb : 0 ≤ B) (hw : 0 ≤ W) (hf : f < 1)
    {S : Set Internal} (hs : MeasurableSet S)
    (h : ∀ x y p k, (x,y,p,k) ∈ S → 0 < ‖x‖ ∧ ‖x‖ ≤ r ∧ ‖y‖ ≤ r ∧
      ‖p‖ ≤ B * ‖x‖ ^ (-(1/2:ℝ)) ∧ ‖k‖ ≤ B * ‖x‖ ^ (-(1/2:ℝ)))
    (hk : ∀ x y p k k', (x,y,p,k) ∈ S → (x,y,p,k') ∈ S → ‖k‖^2 - ‖k'‖^2 ≤ W) :
    (∫⁻ z in S, ENNReal.ofReal (‖z.1‖ ^ (-f))) ≤
      ENNReal.ofReal (internalCoeff W B f * r^d * r^(1-f)) := by
  let C := shellCoeff W * r^d * B^(d-2) * B^d
  have hc : 0 ≤ C := by
    have := ballVolume_nonneg d
    unfold C shellCoeff
    positivity
  let e := (d:ℝ)-1+f
  have he : e < d := by unfold e; linarith
  have hm : Measurable (fun z : Internal => ENNReal.ofReal (‖z.1‖ ^ (-f))) := by fun_prop
  rw [← lintegral_indicator hs,Measure.volume_eq_prod,lintegral_prod _ (hm.indicator hs).aemeasurable]
  refine le_trans (b := ∫⁻ x in closedBall (0:Space) r,
    ENNReal.ofReal C * ENNReal.ofReal (‖x‖ ^ (-e))) ?_ ?_
  · rw [← lintegral_indicator measurableSet_closedBall]
    apply lintegral_mono
    intro x
    let A := Prod.mk x ⁻¹' S
    have ha : MeasurableSet A := measurable_prodMk_left hs
    change (∫⁻ y, A.indicator (fun _ => ENNReal.ofReal (‖x‖ ^ (-f))) y) ≤ _
    rw [lintegral_indicator ha,setLIntegral_const]
    rcases A.eq_empty_or_nonempty with hem|⟨⟨y,p,k⟩,hx⟩
    · simp [hem]
    obtain ⟨hx',hr',_⟩ := h x y p k hx
    rw [indicator_of_mem (by simpa using hr')]
    have hvol := momentum_slice hr (by positivity : 0 ≤ B * ‖x‖ ^ (-(1/2:ℝ))) hw ha
      (fun y p k hy => (h x y p k hy).2.2) (hk x)
    refine (mul_le_mul_right hvol _).trans_eq ?_
    have hsc : 0 ≤ shellCoeff W := by have := ballVolume_nonneg d; unfold shellCoeff; positivity
    rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hc,mul_pow,mul_pow]
    have hpow : ‖x‖ ^ (-f) * (‖x‖ ^ (-(1/2:ℝ)))^(d-2) * (‖x‖ ^ (-(1/2:ℝ)))^d =
        ‖x‖ ^ (-e) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hx'.le,← Real.rpow_natCast,← Real.rpow_mul hx'.le,
        ← Real.rpow_add hx',← Real.rpow_add hx',Nat.cast_sub Setting.two_le,Nat.cast_ofNat]
      unfold e
      congr 1
      ring
    rw [← hpow]
    unfold C
    congr 1
    ring
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (lintegral_rpow_ball he hr) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hc,show (d:ℝ)-e = 1-f by unfold e; ring]
  unfold internalCoeff C
  congr 1
  ring

end SixSeven.Flight

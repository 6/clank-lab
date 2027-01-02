import Flight.Port

/-! # Cost including the flight rate in a single speed bin -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set Filter MeasureTheory
open scoped ENNReal Classical
set_option synthInstance.maxSize 4096

variable [Setting] {n : ℕ} {K v z H c C : ℝ}
local notation "D" => Setting.d

def price (n : ℕ) (v z : ℝ) := weight (s n v) v (radius v z)

lemma scalar_price (n : ℕ) (hK : 0 ≤ K) :
    ∀ᶠ v in atTop, ∀ z, Bin n v z →
      ENNReal.ofReal (price n v z) * (ENNReal.ofReal (K*v^(-((D:ℝ)+2))) *
        ((2:ℝ≥0∞)^D * (ENNReal.ofReal (tubeCost n v z) * ENNReal.ofReal (v^(outerPower n D z))))) ≤
      ENNReal.ofReal (v^(-0.019:ℝ)) := by
  filter_upwards [up_const K hK,up_const ((2:ℝ)^D) (by positivity),
    up_const _ (ballVolume_nonneg (D-1))] with v hk htwo hball z b
  have ht := b.um (b.um b.p (b.um b.two (b.up (-SixSeven.a n-z+0.0003))))
    (b.um (b.un (b.up (-1+eps n-z+0.0006)) (D-1)) hball)
  have hw := b.um (b.ud b.p (b.down (-SixSeven.a n))) (b.us (b.ud b.p b.low))
  have he := b.um hk (b.up (-((D:ℝ)+2)))
  have hb := b.um hw (b.um he (b.um htwo (b.um ht (b.up (outerPower n D z)))))
  have hd : Up v (price n v z * (K*v^(-((D:ℝ)+2)) *
      ((2:ℝ)^D * (tubeCost n v z * v^(outerPower n D z))))) (-0.019) := by
    refine b.upper hb ?_
    rcases b.lowDim with ⟨rfl,h|h⟩|⟨rfl,h⟩ <;> rw [h] <;>
      norm_num [SixSeven.a,eps,outerPower,basePower] <;> linarith [b.lo]
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hd.2)
  rw [ENNReal.ofReal_mul (show 0 ≤ price n v z from hw.1),ENNReal.ofReal_mul he.1,ENNReal.ofReal_mul htwo.1,
    ENNReal.ofReal_mul (show 0 ≤ tubeCost n v z from ht.1),ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

variable (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)

def outerBox (H C v z : ℝ) :=
  toMeasurable volume (outer n (d.mass hm) (frameBound H C) (offset d hm) v z)

def window (H c C v z : ℝ) :=
  entry d hm H c C v (payload (d.my hm) n (c*speedCut v/(d.my hm).μ) v z (outerBox d hm H C v z))

def chargeBin (H c C v z : ℝ) :=
  (window d hm H c C v z).indicator (fun _ => ENNReal.ofReal (price n v z))

lemma measurable_window : MeasurableSet (window d hm H c C v z) :=
  measurable_entry d hm (measurable_payload (measurableSet_toMeasurable _ _))

lemma measurable_charge : Measurable (chargeBin d hm H c C v z) :=
  measurable_const.indicator (measurable_window d hm)

lemma frameBound_pos (hH : 1 ≤ H) (hC : 0 < C) : 0 < frameBound H C := by
  have : 0 < H := zero_lt_one.trans_le hH
  unfold frameBound enlarged
  positivity

theorem charge_price (hα : α = 1) (hl : Low n D) (hH : 1 ≤ H) (hc : 0 < c) (hC : 0 < C)
    (ho : OO n (d.mass hm) (frameBound H C)) :
    ∀ᶠ v in atTop, ∀ z, Bin n v z →
      (∫⁻ r, chargeBin d hm H c C v z r) ≤ ENNReal.ofReal (v^(-0.019:ℝ)) := by
  obtain ⟨K,hK,h⟩ := entry_volume d hm (C := C) hα (zero_le_one.trans hH) hc
  have hd : Fintype.card d.Merged = n-2 := by have := d.card_merged; omega
  filter_upwards [scalar_price n hK,pay_all (d.mass_pos hm) hl hd (frameBound_pos hH hC)
    (offset_ne d hm) ho] with v he hg z b
  have hv := b.pos
  have ha : MeasurableSet (outerBox d hm H C v z) := measurableSet_toMeasurable _ _
  have hw : 0 < c*speedCut v/(d.my hm).μ :=
    div_pos (mul_pos hc (Real.rpow_pos_of_pos hv _)) (d.my hm).μ_pos
  have hu : volume (outerBox d hm H C v z) ≤ ENNReal.ofReal (v^(outerPower n D z)) := by
    rw [outerBox,measure_toMeasurable]
    exact hg z b
  rw [chargeBin,lintegral_indicator (measurable_window d hm),setLIntegral_const]
  refine le_trans ?_ (he z b)
  exact mul_le_mul_right ((h v hv _ (measurable_payload ha)).trans
    (mul_le_mul_right ((payload_volume hα hw hv ha).trans (mul_le_mul_right
      (mul_le_mul_right hu _) _)) _)) _

end SixSeven.Flight.Twin

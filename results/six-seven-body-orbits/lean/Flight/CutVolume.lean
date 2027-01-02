import Flight.Fiber
import Flight.SpinPower

/-! # Integrating the visit slice against an outer angular-volume bound -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory Metric
open scoped ENNReal
set_option synthInstance.maxSize 4096

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {v H B r P J A : ℝ}
local notation "D" => Setting.d

def mergedAt (S : Set (FullPhase (Fin n))) (x : Space) : Set (FullPhase d.Merged) :=
  {z | ∃ w ∈ S, d.x w.1 = x ∧ (d.merged hm w.1,d.merged hm w.2) = z}

structure CutTest (H B v r P J : ℝ) (z : FullPhase (Fin n)) : Prop where
  energy : |totalEnergy m z.1 z.2| ≤ H
  positive : 0 < ‖d.x z.1‖
  small : ‖d.x z.1‖ ≤ 1
  third : ‖d.y hm z.1‖ ≤ r
  binary : ‖d.px hm z.2‖ ≤ B * ‖d.x z.1‖ ^ (-(1/2:ℝ))
  radial : ‖d.p hm z.2‖ * Real.sqrt ‖d.y hm z.1‖ ≤ P
  spin : ∀ a c : Space, ‖a‖ = 1 → ‖c‖ = 1 →
    |wedge (d.y hm z.1) (d.p hm z.2) a c| ≤ J / cut v ‖d.x z.1‖

lemma cut_slice {S : Set (FullPhase (Fin n))} (hs : MeasurableSet S)
    (h : ∀ z ∈ S, CutTest d hm H B v r P J z)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (hr : 0 ≤ r) (hp : 0 ≤ P) (hj : 0 ≤ J)
    (hl : Low n D) (hv : 1 ≤ v) {x : Space} (hx : 0 < ‖x‖) (hx' : ‖x‖ ≤ 1)
    (ha : 0 ≤ A) (ho : volume (mergedAt d hm S x) ≤ ENNReal.ofReal (A * cut v ‖x‖ ^ rows n)) :
    volume (Prod.mk x ⁻¹' ((fiberChart d hm).symm ⁻¹' S)) ≤
      ENNReal.ofReal (sliceCoeff (4*H*(d.mx hm).μ) * B^(D-2) * P * J^(D-1) * Real.sqrt r *
        A * v ^ loss n) * ENNReal.ofReal (‖x‖ ^ (-((D:ℝ)-0.0025))) := by
  let W := cut v ‖x‖
  have hw : 0 < W := zero_lt_one.trans_le (cut_one hv hx hx')
  let F := (fiberChart d hm).symm
  have hu : MeasurableSet (F ⁻¹' S) := F.toContinuousLinearEquiv.continuous.measurable hs
  let G := 4*H*(d.mx hm).μ
  have hg : 0 ≤ G := mul_nonneg (by positivity) (d.mx hm).μ_pos.le
  let b := B * ‖x‖ ^ (-(1/2:ℝ))
  have hb : 0 ≤ b := by unfold b; positivity
  let C := sliceCoeff G * b^(D-2) * P * (J/W)^(D-1) * Real.sqrt r
  have hc := sliceCoeff_nonneg hg
  have hC : 0 ≤ C := by unfold C; positivity
  refine (product_cap (measurable_prodMk_left hu) (measurableSet_toMeasurable volume
    (mergedAt d hm S x)) ?_ (B := ENNReal.ofReal C) ?_).trans ?_
  · rintro z ⟨y,p,k⟩ he
    have hw := fiber_spec d hm x z y p k
    exact subset_toMeasurable volume _ ⟨_,he,hw.1,hw.2.1⟩
  · intro z _
    refine spin_slice hr hb hg hp (div_nonneg hj hw.le)
      (measurable_prodMk_left (measurable_prodMk_left hu)) ?_ ?_
    · intro y p k he
      obtain ⟨hx,_,hy,hp,hk⟩ := fiber_spec d hm x z y p k
      have h₁ := h (unpackFiber d hm x z y p k) he
      have hh := And.intro h₁.third (And.intro h₁.binary (And.intro h₁.radial h₁.spin))
      simpa only [hx,hy,hp,hk] using hh
    intro y p k j hk hj
    exact fiber_width d hm x z y p k j (h _ hk).energy (h _ hj).energy
  rw [measure_toMeasurable]
  refine (mul_le_mul_right ho _).trans ?_
  change ENNReal.ofReal C * ENNReal.ofReal (A * W^rows n) ≤ _
  rw [← ENNReal.ofReal_mul hC,← ENNReal.ofReal_mul (by unfold G at *; positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hi := cut_power hl hv hx hx'
  refine le_trans (b := sliceCoeff G * B^(D-2) * P * J^(D-1) * Real.sqrt r * A *
    (v ^ loss n * ‖x‖ ^ (-((D:ℝ)-0.0025)))) ?_ (by unfold G; exact (mul_assoc _ _ _).symm.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hi (by positivity))
  unfold C b W
  rw [mul_pow B,div_pow,div_pow,one_pow]
  exact le_of_eq (by ring)

theorem cut_volume (hH : 0 ≤ H) (hB : 0 ≤ B) (hl : Low n D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {v r P J A : ℝ}, 1 ≤ v → 0 ≤ r → 0 ≤ P → 0 ≤ J → 0 ≤ A →
      ∀ S : Set (FullPhase (Fin n)), MeasurableSet S →
        (∀ z ∈ S, CutTest d hm H B v r P J z) →
        (∀ x : Space, 0 < ‖x‖ → ‖x‖ ≤ 1 →
          volume (mergedAt d hm S x) ≤ ENNReal.ofReal (A * cut v ‖x‖ ^ rows n)) →
        volume S ≤ ENNReal.ofReal (C * A * P * J^(D-1) * Real.sqrt r * v ^ loss n) := by
  obtain ⟨c,hc,hchart⟩ := fiber_volume d hm
  let G := 4*H*(d.mx hm).μ
  have hg : 0 ≤ G := mul_nonneg (by positivity) (d.mx hm).μ_pos.le
  have hG := sliceCoeff_nonneg hg
  have hball := ballVolume_nonneg D
  refine ⟨c * sliceCoeff G * B^(D-2) * (D * ballVolume D / 0.0025),by positivity,
    fun {v r P J A} hv hr hp hj ha S hs h ho => ?_⟩
  let C := sliceCoeff G * B^(D-2) * P * J^(D-1) * Real.sqrt r * A * v ^ loss n
  have hC : 0 ≤ C := by unfold C; have := zero_lt_one.trans_le hv; positivity
  let F := (fiberChart d hm).symm
  have hu : MeasurableSet (F ⁻¹' S) := F.toContinuousLinearEquiv.continuous.measurable hs
  rw [hchart S hs,Measure.volume_eq_prod,Measure.prod_apply hu]
  let e := (D:ℝ)-0.0025
  have he : e < D := by unfold e; linarith
  refine le_trans (b := ENNReal.ofReal c * ∫⁻ x in closedBall (0:Space) 1,
    ENNReal.ofReal C * ENNReal.ofReal (‖x‖ ^ (-e))) ?_ ?_
  · rw [← lintegral_indicator measurableSet_closedBall]
    apply mul_le_mul_right
    apply lintegral_mono
    intro x
    rcases (Prod.mk x ⁻¹' (F ⁻¹' S)).eq_empty_or_nonempty with h₀|⟨⟨z,y,p,k⟩,hz⟩
    · change volume (Prod.mk x ⁻¹' (F ⁻¹' S)) ≤ _; rw [h₀,measure_empty]; exact bot_le
    have h₁ := h (unpackFiber d hm x z y p k) hz
    have hx := (fiber_spec d hm x z y p k).1
    have hp' := h₁.positive
    have hs' := h₁.small
    rw [hx] at hp' hs'
    rw [indicator_of_mem (mem_closedBall_zero_iff.mpr hs')]
    exact cut_slice d hm hs h hH hB hr hp hj hl hv hp' hs' ha (ho x hp' hs')
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (mul_le_mul_right (lintegral_rpow_ball he zero_le_one) _) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hC,← ENNReal.ofReal_mul hc,
    show (D:ℝ)-e = 0.0025 by unfold e;ring,Real.one_rpow]
  unfold C
  congr 1
  ring

end SixSeven.Flight

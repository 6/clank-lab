import Flight.CutNorm

/-! # Inner visit volume without a third momentum bound -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory Metric
open scoped ENNReal
set_option synthInstance.maxSize 4096

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)

def insideOrder : Fiber d ≃ₗ[ℝ] FullPhase d.Merged × Internal where
  toFun z := (z.2.1,z.1,z.2.2)
  invFun z := (z.2.1,z.1,z.2.2)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def innerChart := (fiberChart d hm).trans (insideOrder d)

theorem inner_chart_volume : ∃ c : ℝ, 0 ≤ c ∧
    ∀ S : Set (FullPhase (Fin n)), MeasurableSet S →
      volume S = ENNReal.ofReal c * volume ((innerChart d hm).symm ⁻¹' S) := by
  let L := innerChart d hm
  have hL : Measurable L := L.toContinuousLinearEquiv.continuous.measurable
  have : Measure.IsAddHaarMeasure (volume.map L) :=
    L.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  obtain ⟨c,hc⟩ : ∃ c : NNReal, volume.map L = c • (volume : Measure (FullPhase d.Merged × Internal)) :=
    ⟨_,Measure.isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨c,c.property,fun S hs => ?_⟩
  have hm' : MeasurableSet (L.symm ⁻¹' S) := L.symm.toContinuousLinearEquiv.continuous.measurable hs
  have h := Measure.map_apply (μ := volume) hL hm'
  rw [hc,Measure.smul_apply,ENNReal.smul_def,preimage_preimage,
    show (fun x => L.symm (L x)) = id from funext L.symm_apply_apply,preimage_id] at h
  rw [ENNReal.ofReal_coe_nnreal]
  exact h.symm

theorem inner_volume_uniform {H : ℝ} (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {B R r A : ℝ}, 0 ≤ B → 0 ≤ r →
      ∀ S : Set (FullPhase (Fin n)), MeasurableSet S →
        (∀ z ∈ S, ShellState d hm R H B r z) →
        volume ((fun z => (d.merged hm z.1,d.merged hm z.2)) '' S) ≤ ENNReal.ofReal A →
        volume S ≤ ENNReal.ofReal (C * B^(Setting.d-2) * B^Setting.d * r^(Setting.d+1) * A) := by
  obtain ⟨c,hc,hchart⟩ := inner_chart_volume d hm
  let W := 4*H*(d.mx hm).μ
  have hw : 0 ≤ W := mul_nonneg (by positivity) (d.mx hm).μ_pos.le
  have hi := internalCoeff_nonneg hw zero_le_one (show (0:ℝ)<1 by norm_num)
  refine ⟨c*internalCoeff W 1 0,by positivity,fun {B R r A} hB hr S hs h ho => ?_⟩
  have hi' := internalCoeff_nonneg hw hB (show (0:ℝ)<1 by norm_num)
  let F := (innerChart d hm).symm
  let L := (fun z : FullPhase (Fin n) => (d.merged hm z.1,d.merged hm z.2)) '' S
  have hu : MeasurableSet (F ⁻¹' S) := F.toContinuousLinearEquiv.continuous.measurable hs
  rw [hchart S hs]
  refine (mul_le_mul_right (product_cap hu (measurableSet_toMeasurable volume L) ?_
    (B := ENNReal.ofReal (internalCoeff W B 0 * r^Setting.d * r)) ?_) _).trans ?_
  · rintro z ⟨x,y,p,k⟩ he
    exact subset_toMeasurable volume L ⟨_,he,(fiber_spec d hm x z y p k).2.1⟩
  · intro z _
    have ht := internal_shell hr hB hw (show (0:ℝ)<1 by norm_num)
      (measurable_prodMk_left (x := z) hu) (by
        intro x y p k he
        have h₁ := h (unpackFiber d hm x z y p k) he
        obtain ⟨hx,_,hy,hp,hk⟩ := fiber_spec d hm x z y p k
        simpa only [hx,hy,hp,hk] using And.intro h₁.positive (And.intro h₁.binary
          (And.intro h₁.third (And.intro h₁.p h₁.px))))
      (fun x y p k j hk hj => fiber_width d hm x z y p k j (h _ hk).energy (h _ hj).energy)
    simpa using ht
  rw [measure_toMeasurable]
  refine (mul_le_mul_right (mul_le_mul_right ho _) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hc,pow_succ]
  congr 1
  simp only [internalCoeff,one_pow]
  ring

theorem inner_volume {H B : ℝ} (hH : 0 ≤ H) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {R r A : ℝ}, 0 ≤ r →
      ∀ S : Set (FullPhase (Fin n)), MeasurableSet S →
        (∀ z ∈ S, ShellState d hm R H B r z) →
        volume ((fun z => (d.merged hm z.1,d.merged hm z.2)) '' S) ≤ ENNReal.ofReal A →
        volume S ≤ ENNReal.ofReal (C * r^(Setting.d+1) * A) := by
  obtain ⟨c,hc,hi⟩ := inner_volume_uniform d hm hH
  exact ⟨c*B^(Setting.d-2)*B^Setting.d,by positivity,fun hr => hi hB hr⟩

end SixSeven.Flight

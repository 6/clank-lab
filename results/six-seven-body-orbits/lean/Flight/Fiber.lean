import Common.Transfer
import Flight.SpinSlice

/-! # Slicing in order of binary separation, merged state, and internal variables -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory Metric
open scoped ENNReal
set_option synthInstance.maxSize 4096

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
abbrev Rest := Space × Space × Space
abbrev Fiber := Space × FullPhase d.Merged × Rest

def reorder : d.Model ≃ₗ[ℝ] Fiber d where
  toFun w := (w.1.1,w.2.2,w.2.1.1,w.2.1.2,w.1.2)
  invFun w := ((w.1,w.2.2.2.2),(w.2.2.1,w.2.2.2.1),w.2.1)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def fiberChart := (d.chart hm).trans (reorder d)

theorem fiber_volume : ∃ c : ℝ, 0 ≤ c ∧
    ∀ S : Set (FullPhase (Fin n)), MeasurableSet S →
      volume S = ENNReal.ofReal c * volume ((fiberChart d hm).symm ⁻¹' S) := by
  let L := fiberChart d hm
  have hL : Measurable L := L.toContinuousLinearEquiv.continuous.measurable
  have : Measure.IsAddHaarMeasure (volume.map L) :=
    L.toContinuousLinearEquiv.isAddHaarMeasure_map volume
  obtain ⟨c,hc⟩ : ∃ c : NNReal, volume.map L = c • (volume : Measure (Fiber d)) :=
    ⟨_,Measure.isAddLeftInvariant_eq_smul _ _⟩
  refine ⟨c,c.property,fun S hs => ?_⟩
  have hm' : MeasurableSet (L.symm ⁻¹' S) := L.symm.toContinuousLinearEquiv.continuous.measurable hs
  have h := Measure.map_apply (μ := volume) hL hm'
  rw [hc,Measure.smul_apply,ENNReal.smul_def,preimage_preimage,
    show (fun x => L.symm (L x)) = id from funext L.symm_apply_apply,preimage_id] at h
  rw [ENNReal.ofReal_coe_nnreal]
  exact h.symm

def unpackFiber (x : Space) (z : FullPhase d.Merged) (y p k : Space) :=
  (fiberChart d hm).symm (x,z,y,p,k)

lemma fiber_spec (x : Space) (z : FullPhase d.Merged) (y p k : Space) :
    let w := unpackFiber d hm x z y p k
    d.x w.1 = x ∧ (d.merged hm w.1,d.merged hm w.2) = z ∧
    d.y hm w.1 = y ∧ d.p hm w.2 = p ∧ d.px hm w.2 = k := by
  have he := (fiberChart d hm).apply_symm_apply (x,z,y,p,k)
  let w := unpackFiber d hm x z y p k
  change (d.x w.1,(d.merged hm w.1,d.merged hm w.2),d.y hm w.1,d.p hm w.2,d.px hm w.2) =
    (x,z,y,p,k) at he
  simpa only [Prod.mk.injEq] using he

lemma fiber_width {H : ℝ} (x : Space) (z : FullPhase d.Merged) (y p k j : Space)
    (h : |totalEnergy m (unpackFiber d hm x z y p k).1 (unpackFiber d hm x z y p k).2| ≤ H)
    (h' : |totalEnergy m (unpackFiber d hm x z y p j).1 (unpackFiber d hm x z y p j).2| ≤ H) :
    ‖k‖^2 - ‖j‖^2 ≤ 4*H*(d.mx hm).μ := by
  let E := fun k => totalEnergy m (unpackFiber d hm x z y p k).1 (unpackFiber d hm x z y p k).2
  have eq (k : Space) : E k = kinetic (d.mass hm) z.2 + ‖k‖^2/(2*(d.mx hm).μ) +
      ‖p‖^2/(2*(d.my hm).μ) + potential m (d.restore hm x y z.1) := by
    exact congrArg (· + potential m (d.restore hm x y z.1))
      (d.kinetic_chart hm ((x,k),(y,p),z))
  have he : E k - E j ≤ 2*H := by
    change |E k| ≤ H at h
    change |E j| ≤ H at h'
    linarith only [(abs_le.mp h).2,(abs_le.mp h').1]
  rw [eq,eq] at he
  have hdiff : (‖k‖^2-‖j‖^2)/(2*(d.mx hm).μ) ≤ 2*H := by rw [sub_div]; linarith only [he]
  linarith only [(div_le_iff₀ (mul_pos two_pos (d.mx hm).μ_pos)).mp hdiff]

end SixSeven.Flight

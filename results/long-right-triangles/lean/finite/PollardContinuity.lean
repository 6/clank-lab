import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic

noncomputable section
open MeasureTheory Set
namespace Graham.Pollard
variable {G : Type} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [CompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]
  {μ : Measure G} [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
/-- Continuity of the mass lost in the intersection with a translate, via L¹. -/
theorem continuous_drop {g : G → ℝ} (hg : Measurable g) (hg01 : ∀ x, g x ∈ Icc (0 : ℝ) 1) :
    Continuous (fun e : G => (∫ y, g y ∂μ) - ∫ y, min (g y) (g (y + e)) ∂μ) := by
  have h : MemLp g 1 μ := MemLp.of_bound hg.aestronglyMeasurable 1 <|
    Filter.Eventually.of_forall fun x => by
      rw [Real.norm_of_nonneg (hg01 x).1]
      exact (hg01 x).2
  let f := h.toLp g
  have : μ.Regular := Measure.regular_of_isAddLeftInvariant isCompact_univ
    (by rw [interior_univ]; exact univ_nonempty) (measure_ne_top μ _)
  have : Fact ((1 : ENNReal) ≠ ⊤) := ⟨ENNReal.one_ne_top⟩
  have ht : Continuous (fun e : G => DomAddAct.mk e +ᵥ f) :=
    DomAddAct.continuous_mk.vadd continuous_const
  have hm := (continuous_const (y := f)).inf ht
  refine continuous_const.sub ((continuous_integral.comp hm).congr ?_)
  intro e
  apply integral_congr_ae
  have he : ⇑(DomAddAct.mk e +ᵥ f) =ᵐ[μ] fun y => g (e + y) :=
    (h.comp_measurePreserving (measurePreserving_add_left μ e)).coeFn_toLp
  filter_upwards [Lp.coeFn_inf f (DomAddAct.mk e +ᵥ f), h.coeFn_toLp, he] with y hy hy₁ hy₂
  rw [hy, Pi.inf_apply, hy₂, add_comm e]
  exact congrArg (fun z => min z (g (y + e))) hy₁

#print axioms continuous_drop
end Graham.Pollard

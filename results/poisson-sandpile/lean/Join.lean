import Realize
import PoissonField
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.BorelCantelli

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal
namespace Sandpile.Lattice
open Sandpile.Delay
variable {d : ℕ}
noncomputable section

open Classical Sandpile.Packing

namespace Coupling
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]

theorem cut (μ : Measure X) [IsFiniteMeasure μ] {a : ℝ≥0∞}
    (h : a ≤ μ Set.univ) : ∃ ξ : Measure X, ξ ≤ μ ∧ ξ Set.univ = a := by
  by_cases hz : μ Set.univ = 0
  · exact ⟨0,bot_le,(nonpos_iff_eq_zero.mp (h.trans_eq hz)).symm⟩
  have ht := measure_ne_top μ Set.univ
  have l : a / μ Set.univ ≤ 1 := (ENNReal.div_le_iff hz ht).mpr (by simpa)
  refine ⟨(a / μ Set.univ) • μ,Measure.le_iff.mpr ?_,?_⟩
  · intro s _
    rw [Measure.smul_apply,smul_eq_mul]
    exact (mul_le_mul_left l _).trans_eq (one_mul _)
  · rw [Measure.smul_apply,smul_eq_mul,ENNReal.div_mul_cancel hz ht]

theorem pair (μ : Measure X) (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ Set.univ = ν Set.univ) :
    ∃ ρ : Measure (X × Y), ρ.map Prod.fst = μ ∧ ρ.map Prod.snd = ν := by
  by_cases hz : μ Set.univ = 0
  · refine ⟨0,?_,?_⟩
    · simp [Measure.measure_univ_eq_zero.mp hz]
    · simp [Measure.measure_univ_eq_zero.mp (h.symm.trans hz)]
  have eq := ENNReal.inv_mul_cancel hz (measure_ne_top μ Set.univ)
  refine ⟨(μ Set.univ)⁻¹ • μ.prod ν,?_,?_⟩
  · ext s hs
    rw [Measure.map_apply measurable_fst hs,Measure.smul_apply,smul_eq_mul,
      show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set Y) by ext; simp,
      Measure.prod_prod,← h,mul_comm (μ s),← mul_assoc,eq,one_mul]
  · ext s hs
    rw [Measure.map_apply measurable_snd hs,Measure.smul_apply,smul_eq_mul,
      show Prod.snd ⁻¹' s = (Set.univ : Set X) ×ˢ s by ext; simp,
      Measure.prod_prod,← mul_assoc,eq,one_mul]

theorem residual (μ : Measure X) [IsFiniteMeasure μ] (H : Set X) (m : MeasurableSet H)
    {θ : Measure X} [IsFiniteMeasure θ] (l : θ ≤ μ) (inc : μ.restrict H ≤ θ) :
    ∀ᵐ x ∂μ - θ, x ∉ H := by
  rw [ae_iff]
  simp only [not_not,Set.ofPred_mem_eq,Measure.sub_apply m l,tsub_eq_zero_iff_le]
  simpa [Measure.restrict_apply m] using Measure.le_iff.mp inc H m

theorem couple (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {L H : Set X} {A B : Set Y} (mL : MeasurableSet L) (mH : MeasurableSet H)
    (mA : MeasurableSet A) (mB : MeasurableSet B) (dl : Disjoint L H)
    (da : Disjoint A B) (low : ν A ≤ μ L) (high : μ H ≤ ν B) :
    ∃ ρ : Measure (X × Y), ρ.map Prod.fst = μ ∧ ρ.map Prod.snd = ν ∧
      ∀ᵐ z ∂ρ, z.1 ∈ L ∨ z.2 ∈ B ∨ z.1 ∉ H ∧ z.2 ∉ A := by
  obtain ⟨u,lu,hu⟩ := cut (μ.restrict L) (a := ν A) (by simpa)
  obtain ⟨v,lv,hv⟩ := cut (ν.restrict B) (a := μ H) (by simpa)
  have := isFiniteMeasure_of_le _ lu
  have := isFiniteMeasure_of_le _ lv
  have l : u + μ.restrict H ≤ μ := by
    apply (add_le_add_left lu _).trans
    rw [← Measure.restrict_union dl mH]
    exact Measure.restrict_le_self
  have k : ν.restrict A + v ≤ ν := by
    apply (add_le_add_right lv _).trans
    rw [← Measure.restrict_union da mB]
    exact Measure.restrict_le_self
  let a := μ - (u + μ.restrict H)
  let b := ν - (ν.restrict A + v)
  have : IsFiniteMeasure a := isFiniteMeasure_of_le μ Measure.sub_le
  have : IsFiniteMeasure b := isFiniteMeasure_of_le ν Measure.sub_le
  obtain ⟨p,p₁,p₂⟩ := pair u (ν.restrict A) (by simpa)
  obtain ⟨q,q₁,q₂⟩ := pair (μ.restrict H) v (by simp [hv])
  obtain ⟨t,t₁,t₂⟩ := pair a b (by
    unfold a b
    rw [Measure.sub_apply .univ l,Measure.sub_apply .univ k]
    simp [hu,hv])
  refine ⟨t+(p+q),?_,?_,?_⟩
  · simp only [Measure.map_add _ _ measurable_fst,t₁,p₁,q₁,a,Measure.sub_add_cancel_of_le l]
  · simp only [Measure.map_add _ _ measurable_snd,t₂,p₂,q₂,b,Measure.sub_add_cancel_of_le k]
  rw [ae_add_measure_iff,ae_add_measure_iff]
  refine ⟨?_,?_,?_⟩
  · have x : ∀ᵐ x ∂t.map Prod.fst, x ∉ H := by
      rw [t₁]; exact residual μ H mH l (Measure.le_iff.mpr (by intro s _; rw [Measure.add_apply]; exact le_add_self))
    have y : ∀ᵐ y ∂t.map Prod.snd, y ∉ A := by
      rw [t₂]; exact residual ν A mA k (Measure.le_iff.mpr (by intro s _; rw [Measure.add_apply]; exact le_self_add))
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable x,
      ae_of_ae_map measurable_snd.aemeasurable y] with z x y
    exact .inr (.inr ⟨x,y⟩)
  · have x : ∀ᵐ x ∂p.map Prod.fst, x ∈ L := by
      rw [p₁]; exact ae_mono lu (ae_restrict_mem mL)
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable x] with z x
    exact .inl x
  · have y : ∀ᵐ y ∂q.map Prod.snd, y ∈ B := by
      rw [q₂]; exact ae_mono lv (ae_restrict_mem mB)
    filter_upwards [ae_of_ae_map measurable_snd.aemeasurable y] with z y
    exact .inr (.inl y)

end Coupling

end
end Sandpile.Lattice

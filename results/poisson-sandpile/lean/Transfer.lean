import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Coins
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

open Sandpile.Boxes Sandpile.Hierarchy
open Sandpile.Endpoints Sandpile.Charges
namespace Scale


abbrev World (d : ℕ) := Site d → Row × ℕ
def heights (w : World d) : Config d := fun x => (w x).2

-- The predicate may contain witnesses quantified over functions. Avoid
-- assuming measurability of the set where those witnesses exist.
theorem transport (μ : Measure (World d)) [IsProbabilityMeasure μ]
    {p : Config d → Prop} (h : ∀ᵐ w ∂μ, p (heights w)) :
    ∀ᵐ A ∂μ.map heights, p A := by
  have c : Continuous (heights (d := d)) := continuous_pi fun i =>
    continuous_snd.comp (continuous_apply i)
  rw [ae_iff] at h ⊢
  by_contra bad
  let N := {w : World d | ¬ p (heights w)}
  let U := toMeasurable μ N
  have m : MeasurableSet U := measurableSet_toMeasurable _ _
  have z : μ U = 0 := (measure_toMeasurable N).trans h
  have : μ.InnerRegularCompactLTTop := instInnerRegularCompactLTTopOfIsCompletelyPseudoMetrizableSpace μ
  obtain ⟨K,sub,compact,small⟩ := m.compl.exists_isCompact_sdiff_lt
    (measure_ne_top μ _) bad
  have ex : {A | ¬ p A} ⊆ (heights '' K)ᶜ := by
    rintro _ hn ⟨x,hx,rfl⟩
    exact sub hx (subset_toMeasurable μ N hn)
  have ge := measure_mono (μ := μ.map heights) ex
  rw [Measure.map_apply c.measurable (compact.image c).measurableSet.compl] at ge
  have inc : heights ⁻¹' (heights '' K)ᶜ ⊆ U ∪ (Uᶜ \ K) := by
    intro w hw
    by_cases hu : w ∈ U
    · exact .inl hu
    · exact .inr ⟨hu,fun hk => hw ⟨w,hk,rfl⟩⟩
  have e := (ge.trans (measure_mono inc)).trans (measure_union_le _ _)
  rw [z,zero_add] at e
  exact (not_lt_of_ge e) small

def marks (w : World d) : Bits d := fun i => (w i.2).1 i.1
abbrev allBits (d P : ℕ) : Measure (Bits d) :=
  Measure.infinitePi (fun i : Key d => coin (trial d P i.1))

theorem tosses (P r : ℕ) : Rates (allBits d P) r (prob P) (prob (16*d)) := by
  refine ⟨⟨?_⟩,fun i => ?_,fun j _ i => ?_,(pp _).le,pl _,(pp _).le⟩
  · exact iIndepFun_infinitePi (X := fun _ => id) (fun _ => measurable_id)
  · exact tossed (fun i : Key d => trial d P i.1) (0,i)
  · exact tossed (fun i : Key d => trial d P i.1) (j+1,i)

abbrev worldLaw (d : ℕ) (ρ : Measure (Row × ℕ)) : Measure (World d) :=
  Measure.infinitePi fun _ => ρ

theorem marks_m (d : ℕ) : Measurable (@marks d) := Measurable.of_eval fun i =>
  (measurable_pi_apply i.1).comp (measurable_fst.comp (measurable_pi_apply i.2))

theorem marks_law {ρ : Measure (Row × ℕ)} [IsProbabilityMeasure ρ] {P : ℕ}
    (h : ρ.map Prod.fst = rowLaw d P) : (worldLaw d ρ).map marks = allBits d P := by
  let fst : World d → Site d → Row := fun w x => (w x).1
  have f : Measurable fst := Measurable.of_eval fun x =>
    measurable_fst.comp (measurable_pi_apply x)
  have e : (worldLaw d ρ).map fst =
      Measure.infinitePi (fun _ : Site d => rowLaw d P) := by
    unfold worldLaw fst
    rw [Measure.infinitePi_map_pi _ (f := fun _ => Prod.fst) (fun _ => measurable_fst)]
    simp only [h]
  let unc := (MeasurableEquiv.curry (Site d) ℕ Bool).symm
  let swap : (Site d × ℕ → Bool) → Bits d := fun a i => a i.swap
  have m : Measurable swap := Measurable.of_eval fun i => measurable_pi_apply _
  change (worldLaw d ρ).map (swap ∘ (unc ∘ fst)) = _
  rw [← Measure.map_map m (unc.measurable.comp f),← Measure.map_map unc.measurable f,e]
  have eq := Measure.infinitePi_map_curry_symm
    (fun (_ : Site d) (i : ℕ) => coin (trial d P i))
  unfold unc rowLaw
  rw [eq]
  exact Measure.map_infinitePi_infinitePi_of_inj (Equiv.prodComm ℕ (Site d)).injective

end Scale
end
end Sandpile.Lattice

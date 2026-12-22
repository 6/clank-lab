import Transfer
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


theorem inputs {ε : ℝ≥0} (g : Setup ε d) (lt : ε < 1/4) :
    ∀ᵐ A ∂law d (rate ε d), Nonempty (Inputs A) := by
  obtain ⟨ρ,fst,snd,h⟩ := single g lt
  have : IsProbabilityMeasure (ρ.map Prod.snd) := by rw [snd]; infer_instance
  have : IsProbabilityMeasure ρ := Measure.isProbabilityMeasure_of_map measurable_snd.aemeasurable
  have e : (worldLaw d ρ).map heights = law d (rate ε d) := by
    unfold worldLaw heights law
    rw [Measure.infinitePi_map_pi _ (f := fun _ => Prod.snd) (fun _ => measurable_snd)]
    simp only [snd]
  rw [← e]
  apply transport
  have safeAll : ∀ᵐ w ∂worldLaw d ρ, ∀ x, safe d g.s (d-g.s) (w x) := by
    rw [ae_all_iff]
    intro x
    apply ae_of_ae_map (measurable_pi_apply x : Measurable (fun a : World d => a x)).aemeasurable (p := safe d g.s (d-g.s))
    rw [worldLaw,Measure.infinitePi_map_eval]
    exact h
  have lt' := g.small
  have ok := (g.g.estimates g.start).inputs (tosses g.P (d-g.s)) (by omega) g.start.room (by omega)
  rw [← marks_law fst] at ok
  filter_upwards [safeAll,ae_of_ae_map (marks_m d).aemeasurable ok] with w hw good
  exact good (heights w) ⟨fun x => (hw x).1,fun j hj x => (hw x).2 j hj⟩

end Scale

theorem upper : Upper := by
  intro ε he lt
  filter_upwards [Scale.eventually_setup (show 0 < (ε:ℝ) by exact_mod_cast he)] with d g
  exact Scale.inputs g.some lt

theorem percolation {ε : ℝ≥0} (he : 0 < ε) (lt : ε < 1/4) :
    ∀ᶠ d in atTop, ∀ᵐ A ∂law d (rate ε d), Sustained A := by
  filter_upwards [upper ε he lt] with d h
  filter_upwards [h] with A ha
  exact main_of_inputs ha.some

theorem finite_witnesses {ε : ℝ≥0} (he : 0 < ε) (lt : ε < 1/4) :
    ∀ᶠ d in atTop, ∀ᵐ A ∂law d (rate ε d), ∀ x k, ∃ t R, ∀ r ≥ R, k ≤ sink A r t x := by
  filter_upwards [percolation he lt] with d h
  filter_upwards [h] with A ha
  exact (sink_iff A).mp ha

theorem morris :
    (∀ᶠ d in atTop, (activeMeans d).Nonempty) ∧
    Tendsto (fun d : ℕ => critical d / d) atTop (𝓝 1) :=
  limit_of_upper upper

#print axioms upper
#print axioms percolation
#print axioms finite_witnesses
#print axioms lower
#print axioms morris

end
end Sandpile.Lattice

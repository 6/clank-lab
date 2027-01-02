import Main.Assembly
import Main.Crossings
import Main.VisitGain
import Main.EntryPowers
import Binding.Tidal
import Binding.Shell

/- The full conclusion below depends on the four fields in
   SixSeven.Estimates (Main/Assembly.lean). The visits and crossings fields
   are proved separately. The other two are hypotheses. -/
open MeasureTheory

namespace Challenge

abbrev Positions (n d : ℕ) := Fin n → EuclideanSpace ℝ (Fin d)

def globalMotion {n : ℕ} (d : ℕ) (m : Fin n → ℝ) : Prop :=
  ∀ᵐ z : Positions n d × Positions n d,
    ∃ q u : ℝ → Positions n d, (q 0, u 0) = z ∧
      ∀ t : ℝ, Function.Injective (q t) ∧
        ∀ i, HasDerivAt (fun r => q r i) (u t i) t ∧
          HasDerivAt (fun r => u r i)
            (∑ j ∈ Finset.univ.erase i,
              (m j / ‖q t j - q t i‖^3) • (q t j - q t i)) t

theorem reduction (H : SixSeven.Estimates) (n d : ℕ)
    (hd : (n = 6 ∧ 4 ≤ d) ∨ (n = 7 ∧ d = 7))
    (m : Fin n → ℝ) (hm : ∀ i, 0 < m i) : globalMotion d m :=
  SixSeven.main_of_estimates H n d hd m hm

example {d : ℕ} (hd : 10 ≤ d) (m : Fin 6 → ℝ) (hm : ∀ i, 0 < m i) :
    globalMotion d m :=
  SixSeven.six_high hd m hm

end Challenge

/-- info: 'SixSeven.six_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.six_high

/-- info: 'Challenge.reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.reduction

/-- info: 'SixSeven.Triple.kinetic_canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Triple.kinetic_canonical

/-- info: 'SixSeven.visit_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.visit_gain

/-- info: 'SixSeven.Binding.deriv_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Binding.deriv_F

/-- info: 'SixSeven.Binding.error_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Binding.error_F

/-- info: 'SixSeven.Binding.six_shell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Binding.six_shell

/-- info: 'SixSeven.Binding.seven_shell' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Binding.seven_shell

/-- info: 'SixSeven.Entry.Q_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Entry.Q_power

/-- info: 'SixSeven.Entry.S_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Entry.S_power

/-- info: 'SixSeven.Flight.visits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Flight.visits

/-- info: 'SixSeven.VolumeReduction.crossings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.VolumeReduction.crossings

/-- info: 'SixSeven.Flight.departures' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Flight.departures

/-- info: 'SixSeven.Flight.departures_lifetime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Flight.departures_lifetime

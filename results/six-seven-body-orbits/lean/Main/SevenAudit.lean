import Main.SevenGlobal

/-! Check the force, time domain and measure in the closed conclusion
directly. These guards cover the two separate arguments and their inputs. -/

open MeasureTheory

example {d : ℕ} (hd : 10 ≤ d) (m : Fin 7 → ℝ) (hm : ∀ i, 0 < m i) :
    ∀ᵐ z : (Fin 7 → EuclideanSpace ℝ (Fin d)) × (Fin 7 → EuclideanSpace ℝ (Fin d)),
      ∃ q u : ℝ → Fin 7 → EuclideanSpace ℝ (Fin d), (q 0,u 0) = z ∧
        ∀ t : ℝ, Function.Injective (q t) ∧
          ∀ i, HasDerivAt (fun r => q r i) (u t i) t ∧
            HasDerivAt (fun r => u r i)
              (∑ j ∈ Finset.univ.erase i,
                (m j / ‖q t j - q t i‖^3) • (q t j - q t i)) t :=
  SixSeven.Seven.seven_high hd m hm

/-- info: 'SixSeven.Seven.six_jacobi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Seven.six_jacobi

/-- info: 'SixSeven.Seven.after_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Seven.after_one

/-- info: 'SixSeven.Seven.after_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Seven.after_triple

/-- info: 'SixSeven.Seven.after_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Seven.after_disjoint

/-- info: 'SixSeven.Seven.gap_of_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Seven.gap_of_rank

/-- info: 'SixSeven.Seven.generic_twelve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Seven.generic_twelve

/-- info: 'SixSeven.Seven.generic_ten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Seven.generic_ten

/-- info: 'SixSeven.Seven.uniform_separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Seven.uniform_separation

/-- info: 'SixSeven.Seven.separated_motion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Seven.separated_motion

/-- info: 'SixSeven.Seven.separated_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Seven.separated_ae

/-- info: 'SixSeven.Seven.twelve_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Seven.twelve_global

/-- info: 'SixSeven.Seven.Scale.no_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Seven.Scale.no_triple

/-- info: 'SixSeven.Seven.Scale.tide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Seven.Scale.tide

/-- info: 'SixSeven.Seven.no_payment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Seven.no_payment

/-- info: 'SixSeven.Seven.forward_of_gap_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Seven.forward_of_gap_ae

/-- info: 'SixSeven.Seven.ten_global' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Seven.ten_global

/-- info: 'SixSeven.Seven.seven_high' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SixSeven.Seven.seven_high

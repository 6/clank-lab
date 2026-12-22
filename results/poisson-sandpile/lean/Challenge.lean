import Morris

/-! Mathematical interface to the limit, with the dynamics restated here. -/

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
namespace PoissonSandpile
noncomputable section

abbrev Point (d : ℕ) := Fin d → ℤ
variable {d : ℕ}

def neighbours (x : Point d) : List (Point d) :=
  (List.finRange d).flatMap fun i =>
    [fun k => if k = i then x k - 1 else x k, fun k => if k = i then x k + 1 else x k]

-- Simultaneous update. Before step t+1 each neighbour y has sent u(y)
-- grains to x and x has sent u(x) grains along each of its 2d edges.
def firings (A : Point d → ℕ) : ℕ → Point d → ℕ
  | 0 => fun _ => 0
  | t+1 => fun x =>
    let u := firings A t
    let height := (A x : ℤ) + ((neighbours x).map fun y => (u y : ℤ) - u x).sum
    u x + if (2*d : ℕ) ≤ height then 1 else 0

def means (d : ℕ) : Set ℝ :=
  {r | ∃ p : ℝ≥0, (p : ℝ) = r ∧
    ∀ᵐ A ∂Measure.infinitePi (fun _ : Point d => poissonMeasure p),
      ∀ x k, ∃ t, k ≤ firings A t x}

open Sandpile.Lattice Sandpile.Delay

theorem counts_eq (A : Point d → ℕ) (t : ℕ) : firings A t = count adj A t := by
  induction t with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [firings,count,ih]
    simp only [degree]
    rfl

theorem means_eq (d : ℕ) : means d = activeMeans d := by
  simp only [means,counts_eq]
  rfl

theorem sustained {ε : ℝ≥0} (he : 0 < ε) (lt : ε < 1/4) :
    ∀ᶠ d : ℕ in atTop,
      ∀ᵐ A ∂Measure.infinitePi (fun _ : Point d => poissonMeasure ((1+ε)*d)),
        ∀ x k, ∃ t, k ≤ firings A t x := by
  simp only [counts_eq]
  exact percolation he lt

theorem conjecture45 :
    (∀ᶠ d : ℕ in atTop, (means d).Nonempty) ∧
    Tendsto (fun d : ℕ => sInf (means d) / d) atTop (𝓝 1) := by
  simp only [means_eq]
  exact morris

end
end PoissonSandpile

/-- info: 'PoissonSandpile.conjecture45' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PoissonSandpile.conjecture45

/-- info: 'PoissonSandpile.sustained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PoissonSandpile.sustained

/-- info: 'Sandpile.Lattice.finite_witnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sandpile.Lattice.finite_witnesses

/-- info: 'Sandpile.Lattice.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Sandpile.Lattice.lower


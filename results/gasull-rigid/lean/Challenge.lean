import Gasull.Multiplier
import Gasull.Two

/-! The published statement, with every definition restated here.

Gasull, "Some open problems in low dimensional dynamical systems", section 2.1, Problem 1, asks
whether two is the maximum number of limit cycles of `x' = -y + x(a + bx + cy + dx² + exy)`,
`y' = x + y(a + bx + cy + dx² + exy)`. -/

namespace GasullProblemOne

/-- The rigid system `x' = -y + x F(x,y)`, `y' = x + y F(x,y)`. -/
def rigid (F : ℝ → ℝ → ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (-z.2 + z.1*F z.1 z.2, z.1 + z.2*F z.1 z.2)

/-- The orbit of a nonconstant periodic solution. -/
def IsPeriodicOrbit (V : ℝ × ℝ → ℝ × ℝ) (γ : Set (ℝ × ℝ)) : Prop :=
  ∃ (z : ℝ → ℝ × ℝ) (T : ℝ), 0 < T ∧ (∀ t, HasDerivAt z (V (z t)) t) ∧
    (∀ t, z (t + T) = z t) ∧ (∃ t, z t ≠ z 0) ∧ γ = Set.range z

/-- A limit cycle is an isolated periodic orbit: some open set contains it and contains no other
periodic orbit. -/
def IsLimitCycle (V : ℝ × ℝ → ℝ × ℝ) (γ : Set (ℝ × ℝ)) : Prop :=
  IsPeriodicOrbit V γ ∧ ∃ U, IsOpen U ∧ γ ⊆ U ∧ ∀ γ', IsPeriodicOrbit V γ' → γ' ⊆ U → γ' = γ

/-- At most two limit cycles when `F` is any real polynomial of degree at most two. -/
theorem degree_two (a b c d e f : ℝ) :
    {γ | IsLimitCycle (rigid fun x y => a + b*x + c*y + d*x^2 + e*x*y + f*y^2) γ}.encard ≤ 2 :=
  Gasull.at_most_two a b c d e f

/-- Problem 1: two is the maximum number of limit cycles. -/
theorem gasull_problem_one :
    (∀ a b c d e : ℝ,
      {γ | IsLimitCycle (rigid fun x y => a + b*x + c*y + d*x^2 + e*x*y) γ}.encard ≤ 2) ∧
    ∃ a b c d e : ℝ,
      {γ | IsLimitCycle (rigid fun x y => a + b*x + c*y + d*x^2 + e*x*y) γ}.encard = 2 := by
  have h : ∀ a b c d e : ℝ, (rigid fun x y => a + b*x + c*y + d*x^2 + e*x*y)
      = rigid fun x y => a + b*x + c*y + d*x^2 + e*x*y + 0*y^2 := fun a b c d e => by simp
  refine ⟨fun a b c d e => ?_, -1/10^12, 1, 1, 1/200000, 4, ?_⟩
  · rw [h]; exact degree_two a b c d e 0
  · rw [h]; exact Gasull.exactly_two

/-- info: 'GasullProblemOne.degree_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms degree_two

/-- info: 'GasullProblemOne.gasull_problem_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms gasull_problem_one

end GasullProblemOne

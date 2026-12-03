import RadauLP
import MiddleDegree
import TailIntegral

/-! The concrete statement of the written theorem and the conditional results
proved in Lean. The dimension is the ambient Euclidean dimension. -/
namespace SphericalDesignLP

/-- Normalized zonal Gegenbauer polynomial evaluated at a real argument. -/
noncomputable def zonal (d : ℕ) (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | n + 2 =>
    ((2 * (n : ℝ) + d) * x * zonal d x (n + 1) - (n + 1 : ℝ) * zonal d x n) /
      ((n : ℝ) + d - 1)

noncomputable def value (d : ℕ) (a : ℕ →₀ ℝ) (x : ℝ) : ℝ :=
  a.sum fun j c => c * zonal d x j

def Admissible (e d : ℕ) (a : ℕ →₀ ℝ) : Prop :=
  0 < a 0 ∧ (∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ value d a x) ∧
    ∀ j, 2 * e < j → a j ≤ 0

def fisher (e d : ℕ) : ℕ :=
  (d + e - 1).choose e + (d + e - 2).choose (e - 1)

/-- The paper proves this proposition, including attainment at degree 2e. -/
def FisherOptimality : Prop :=
  ∀ e d : ℕ, 1 ≤ e → e ^ 2 + 2 ≤ d →
    (∀ a, Admissible e d a → value d a 1 / a 0 ≤ (fisher e d : ℝ)) ∧
    ∃ a, Admissible e d a ∧ (∀ j, 2 * e < j → a j = 0) ∧
      value d a 1 / a 0 = (fisher e d : ℝ)

example : fisher 2 6 = 27 := by decide
example : zonal 6 (1/4) 2 = -1/8 := by norm_num [zonal]

end SphericalDesignLP

/-- info: 'RadauLP.Inputs.main_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms RadauLP.Inputs.main_of_inputs

/-- info: 'Nikova.long_middle_positive_of_spectral_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Nikova.long_middle_positive_of_spectral_bounds

/-- info: 'NikovaTail.laplace_power_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NikovaTail.laplace_power_bound

/-- info: 'NikovaTail.pole_plus_interior_pos_of_laplace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms NikovaTail.pole_plus_interior_pos_of_laplace

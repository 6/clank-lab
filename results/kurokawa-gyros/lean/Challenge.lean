import Gimbal

/-! The results of the paper with their definitions written out. Vectors are
triples of real numbers, `⬝ᵥ` is the dot product and `⨯₃` the cross product. -/

set_option autoImplicit false
open scoped Matrix

/-- Theorem 1. Take unit axes `g i`, no two parallel, and a vector `H`. There are
finitely many ways to choose unit momenta `h i` perpendicular to the axes with
sum `H` and with torque directions `g i × h i` that do not span space. -/
theorem Challenge.finite_singular_settings {I : Type} [Fintype I]
    (g : I → Fin 3 → ℝ) (H : Fin 3 → ℝ)
    (unit : ∀ i, g i ⬝ᵥ g i = 1)
    (nonparallel : ∀ i j, i ≠ j → LinearIndependent ℝ ![g i, g j]) :
    {h : I → Fin 3 → ℝ |
      (∀ i, g i ⬝ᵥ h i = 0) ∧ (∀ i, h i ⬝ᵥ h i = 1) ∧ ∑ i, h i = H ∧
      Submodule.span ℝ (Set.range fun i => g i ⨯₃ h i) ≠ ⊤}.Finite :=
  (Gyro.finite_singular_settings g H unit nonparallel).subset
    fun _ ⟨h₁, h₂, h₃, h₄⟩ => ⟨h₁, h₂, h₃, h₄⟩

/-- Theorem 2. Measure the gimbal angle of gyro `i` from a unit vector `e i`
perpendicular to `g i`. If the angles vary continuously on a connected space,
every setting is singular and the total momentum stays at `H`, then the angles
are constant. -/
theorem Challenge.angles_constant {I : Type} [Fintype I] {T : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] (g e : I → Fin 3 → ℝ) (H : Fin 3 → ℝ)
    (unit : ∀ i, g i ⬝ᵥ g i = 1)
    (nonparallel : ∀ i j, i ≠ j → LinearIndependent ℝ ![g i, g j])
    (reference : ∀ i, e i ⬝ᵥ e i = 1 ∧ g i ⬝ᵥ e i = 0)
    (θ : T → I → ℝ) (hθ : Continuous θ) (h : T → I → Fin 3 → ℝ)
    (momentum : ∀ t i, h t i =
      Real.cos (θ t i) • e i + Real.sin (θ t i) • (g i ⨯₃ e i))
    (constant : ∀ t, ∑ i, h t i = H)
    (singular : ∀ t, Submodule.span ℝ (Set.range fun i => g i ⨯₃ h t i) ≠ ⊤)
    (s t : T) : θ s = θ t := by
  refine Gyro.angles_constant g e H unit nonparallel reference θ hθ (fun t => ?_) s t
  have hh : h t = fun i => Gyro.momentum (g i) (e i) (θ t i) := funext (momentum t)
  have total := constant t
  have torque := singular t
  rw [hh] at total torque
  exact Gyro.singular_momentum unit reference (θ t) total torque

/-- Corollary 3, Kurokawa's Conjecture 1: the same for more than three gyros
with every three axes linearly independent. -/
theorem Challenge.kurokawa {I : Type} [Fintype I] {T : Type*} [TopologicalSpace T]
    [PreconnectedSpace T] (hn : 3 < Fintype.card I)
    (g e : I → Fin 3 → ℝ) (H : Fin 3 → ℝ)
    (unit : ∀ i, g i ⬝ᵥ g i = 1)
    (independent : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      LinearIndependent ℝ ![g i, g j, g k])
    (reference : ∀ i, e i ⬝ᵥ e i = 1 ∧ g i ⬝ᵥ e i = 0)
    (θ : T → I → ℝ) (hθ : Continuous θ) (h : T → I → Fin 3 → ℝ)
    (momentum : ∀ t i, h t i =
      Real.cos (θ t i) • e i + Real.sin (θ t i) • (g i ⨯₃ e i))
    (constant : ∀ t, ∑ i, h t i = H)
    (singular : ∀ t, Submodule.span ℝ (Set.range fun i => g i ⨯₃ h t i) ≠ ⊤)
    (s t : T) : θ s = θ t := by
  refine Gyro.kurokawa_conjecture hn g e H unit independent reference θ hθ (fun t => ?_) s t
  have hh : h t = fun i => Gyro.momentum (g i) (e i) (θ t i) := funext (momentum t)
  have total := constant t
  have torque := singular t
  rw [hh] at total torque
  exact Gyro.singular_momentum unit reference (θ t) total torque

/-- info: 'Challenge.finite_singular_settings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.finite_singular_settings

/-- info: 'Challenge.angles_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.angles_constant

/-- info: 'Challenge.kurokawa' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.kurokawa

/-- info: 'Gyro.hasDerivAt_momentum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Gyro.hasDerivAt_momentum

/-- info: 'Gyro.parallel_axes_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Gyro.parallel_axes_infinite

/-- info: 'Gyro.pyramid_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Gyro.pyramid_independent

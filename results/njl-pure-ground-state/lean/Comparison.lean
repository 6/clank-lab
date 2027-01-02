import Sharp

/-! The comparison of three flavour rotations of a trial limit, for the model. -/
namespace NJL.Model
open Filter Topology Choquet Dynamics
open scoped ComplexOrder
noncomputable section

/-- Cauchy–Schwarz for three vectors with coefficients 1, 1, s. -/
theorem size_three {E : Type} [CStarAlgebra E] {φ : E →L[ℂ] ℂ} (h : φ ∈ stateSet E) (s : ℝ)
    (A B C : E) : size φ (A + B + (s:ℂ) • C) ≤ (2 + s ^ 2) * (size φ A + size φ B + size φ C) := by
  have p1 := size_nonneg h (A - B)
  have p2 := size_nonneg h ((s:ℂ) • A - C)
  have p3 := size_nonneg h ((s:ℂ) • B - C)
  have ss : star (s:ℂ) = (s:ℂ) := Complex.conj_ofReal s
  have e : ((2 + s ^ 2 : ℝ) : ℂ) • (star A * A + star B * B + star C * C) -
      star (A + B + (s:ℂ) • C) * (A + B + (s:ℂ) • C) = star (A - B) * (A - B) +
        star ((s:ℂ) • A - C) * ((s:ℂ) • A - C) + star ((s:ℂ) • B - C) * ((s:ℂ) • B - C) := by
    simp only [star_add, star_sub, star_smul, ss, add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm]
    push_cast
    module
  have := congrArg (fun X => (φ X).re) e
  simp only [map_add, map_sub, map_smul, Complex.add_re, Complex.sub_re, smul_eq_mul,
    Complex.re_ofReal_mul] at this
  simp only [size] at *
  linarith

/-- The two rotated multipliers and X combine to a scalar. -/
theorem multiplier_turns (L : ℕ) (t : ℝ) :
    turnBy 3 L (-t) (multiplier L) + turnBy 3 L t (multiplier L) +
      ((-(2 * Real.cos t) : ℝ) : ℂ) • multiplier L = ((2 * (1 - Real.cos t) : ℝ) : ℂ) • 1 := by
  simp only [multiplier, map_add, map_one, (means_turn L _).1, (means_turn L _).2, Real.cos_neg,
    Real.sin_neg]
  push_cast
  module

theorem turn_back (L : ℕ) (t : ℝ) (X : CAR) : turnBy 3 L t (turnBy 3 L (-t) X) = X := by
  rw [turnBy, turnBy, ← evolve_add, add_neg_cancel, evolve_zero]

/-- The trial state on a rotated square. -/
theorem trial_turn (κ g : ℝ) (L : ℕ) (t : ℝ) (D : CAR) :
    size (torusState κ g L) (D * turnBy 3 L (-t) (multiplier L)) ≤
      81 * (trialState κ g L (turnBy 3 L t (star D * D))).re := by
  obtain ⟨d, h1, h2, e⟩ := weight_real κ g L
  have sX : star (turnBy 3 L (-t) (multiplier L)) = turnBy 3 L (-t) (multiplier L) := by
    rw [← map_star, multiplier_star]
  have i : size (torusState κ g L) (D * turnBy 3 L (-t) (multiplier L)) =
      d * (trialState κ g L (turnBy 3 L t (star D * D))).re := by
    have m : multiplier L * turnBy 3 L t (star D * D) * multiplier L = turnBy 3 L t
        (turnBy 3 L (-t) (multiplier L) * (star D * D) * turnBy 3 L (-t) (multiplier L)) := by
      rw [map_mul (turnBy 3 L t) (turnBy 3 L (-t) (multiplier L) * (star D * D)),
        map_mul (turnBy 3 L t) (turnBy 3 L (-t) (multiplier L)) (star D * D), turn_back]
    rw [trial_apply, m, (turn_symmetry κ g L t).1.state, e, Complex.div_ofReal_re,
      mul_div_cancel₀ _ (by linarith)]
    rw [size, star_mul, sX]
    simp only [mul_assoc]
  rw [i]
  refine mul_le_mul_of_nonneg_right h2 ?_
  rw [map_mul, map_star]
  exact (state_value (trial_mem κ g L) _).1

/-- The finite-volume comparison. -/
theorem finite_three (κ g : ℝ) (L : ℕ) (t : ℝ) (D : CAR) :
    4 * (1 - Real.cos t) ^ 2 * size (torusState κ g L) D ≤ (2 + 4 * Real.cos t ^ 2) * 81 *
      ((trialState κ g L (star D * D)).re + (trialState κ g L (turnBy 3 L t (star D * D))).re +
        (trialState κ g L (turnBy 3 L (-t) (star D * D))).re) := by
  have st := torusState_mem κ g L
  have c := size_three st (-(2 * Real.cos t)) (D * turnBy 3 L (-t) (multiplier L))
    (D * turnBy 3 L t (multiplier L)) (D * multiplier L)
  rw [← mul_smul_comm, ← mul_add, ← mul_add, multiplier_turns, mul_smul_comm, mul_one, size_smul,
    Complex.norm_real, Real.norm_eq_abs, sq_abs] at c
  have a := trial_turn κ g L t D
  have b := trial_turn κ g L (-t) D
  rw [neg_neg] at b
  have o := trial_turn κ g L 0 D
  have z (X : CAR) : turnBy 3 L 0 X = X := evolve_zero _ X
  rw [neg_zero, z, z] at o
  have k : 0 ≤ 2 + (-(2 * Real.cos t)) ^ 2 := by positivity
  calc _ = (2 * (1 - Real.cos t)) ^ 2 * size (torusState κ g L) D := by ring
    _ ≤ _ := c
    _ ≤ (2 + (-(2 * Real.cos t)) ^ 2) * (81 * (trialState κ g L (turnBy 3 L t (star D * D))).re +
        81 * (trialState κ g L (turnBy 3 L (-t) (star D * D))).re +
        81 * (trialState κ g L (star D * D)).re) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add a b) o) k
    _ = _ := by ring

/-! ## Infinite volume -/

/-- The flavour rotation about the third axis. -/
def flavour (t : ℝ) : CAR ≃⋆ₐ[ℂ] CAR := rot (spin 3) (spin_star 3) t

namespace JointLimit
variable {κ g : ℝ} {η ρ : CAR →L[ℂ] ℂ} (h : JointLimit κ g η ρ)
include h

/-- The limit of the torus states is invariant under the conserved rotations. -/
theorem rotated {G : Internal} (hG : G.conjTranspose = G) (hc : Conserved G κ g) (t : ℝ) (X : CAR) :
    ρ (rot G hG t X) = ρ X := by
  obtain ⟨k, hk, _, lim⟩ := h
  refine tendsto_nhds_unique (moving (fun n => torusState_mem κ g (k n)) lim
    ((rot_limit G hG t X).comp hk.tendsto_atTop)) ((lim X).congr fun n => ?_)
  exact ((rotation_symmetry hG hc (k n) t).state X).symm

/-- The comparison of ρ with three rotations of η, for every element of the algebra. -/
theorem three (t : ℝ) (D : CAR) :
    4 * (1 - Real.cos t) ^ 2 * size ρ D ≤ (2 + 4 * Real.cos t ^ 2) * 81 *
      ((η (star D * D)).re + (η (flavour t (star D * D))).re + (η (flavour (-t) (star D * D))).re) := by
  obtain ⟨k, hk, l1, l2⟩ := h
  have re {f : ℕ → ℂ} {z : ℂ} (hf : Tendsto f atTop (𝓝 z)) : Tendsto (fun n => (f n).re) atTop (𝓝 z.re) :=
    (Complex.continuous_re.tendsto z).comp hf
  have mv (s : ℝ) := re (moving (fun n => trial_mem κ g (k n)) l1
    ((rot_limit (spin 3) (spin_star 3) s (star D * D)).comp hk.tendsto_atTop))
  exact le_of_tendsto_of_tendsto' ((re (l2 (star D * D))).const_mul _)
    ((((re (l1 (star D * D))).add (mv t)).add (mv (-t))).const_mul _)
    fun n => finite_three κ g (k n) t D

/-- Three rotations of η control every rotated copy of η. -/
theorem comparison (t : ℝ) {σ : CAR ≃⋆ₐ[ℂ] CAR} (hσ : ∀ X, ρ (σ X) = ρ X) (D : CAR) :
    4 * (1 - Real.cos t) ^ 2 * (η (σ (star D * D))).re ≤ (2 + 4 * Real.cos t ^ 2) * 81 ^ 2 *
      ((η (star D * D)).re + (η (flavour t (star D * D))).re + (η (flavour (-t) (star D * D))).re) := by
  have d := h.dominated (σ D)
  rw [← map_star, ← map_mul, hσ] at d
  have c := h.three t D
  have p : 0 ≤ 4 * (1 - Real.cos t) ^ 2 := by positivity
  calc _ ≤ 4 * (1 - Real.cos t) ^ 2 * (81 * size ρ D) := mul_le_mul_of_nonneg_left d p
    _ = 81 * (4 * (1 - Real.cos t) ^ 2 * size ρ D) := by ring
    _ ≤ 81 * _ := mul_le_mul_of_nonneg_left c (by norm_num)
    _ = _ := by ring

end JointLimit

#print axioms JointLimit.three
#print axioms JointLimit.comparison
end
end NJL.Model

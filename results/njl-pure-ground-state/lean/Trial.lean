import Symmetry
import Norms
import Match

/-! The trial states η(A) = ρ(X A X) / ρ(X²) of Goto and Koma, with
X = 1 + B + C, where B and C average S⁽¹⁾ and S₅⁽²⁾ over the torus and ρ is
the torus ground state. -/
namespace NJL.Model
open Filter Topology Dynamics
open scoped ComplexOrder
noncomputable section

/-! ## Finite rotations of the averages -/

theorem plane_both {A : Type} [CStarAlgebra A] {H : selfAdjoint A} {X Y : A}
    (hx : ad (H : A) X = Complex.I • Y) (hy : ad (H : A) Y = (-Complex.I) • X) (t : ℝ) :
    evolve H t X = (Real.cos t : ℂ) • X - (Real.sin t : ℂ) • Y ∧
    evolve H t Y = (Real.cos t : ℂ) • Y + (Real.sin t : ℂ) • X := by
  constructor
  · have := evolve_plane (w := 1) (by rw [hx, Complex.ofReal_one, mul_one])
      (by rw [hy, Complex.ofReal_one, mul_one]) t
    rwa [one_mul] at this
  · have := evolve_plane (w := -1) (hy.trans (by congr 1; push_cast; ring))
      (hx.trans (by congr 1; push_cast; ring)) t
    rwa [neg_one_mul, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg, neg_smul, sub_neg_eq_add] at this

theorem site_cube {L : ℕ} {x : Site} (hx : x ∈ torus L) : x ∈ cube L := torus_cube L hx

/-- The rotation about axis a by the charge of the cube, on the torus. -/
def turnBy (a : Fin 4) (L : ℕ) (t : ℝ) : CAR ≃⋆ₐ[ℂ] CAR :=
  evolve ((charges (spin a) (spin_star a)).H L) t

theorem turn_plane (a : Fin 4) {b c : Fin 4}
    (h1 : (1/2:ℂ) • (τ a * τ b - τ b * τ a) = Complex.I • τ c)
    (h2 : (1/2:ℂ) • (τ a * τ c - τ c * τ a) = (-Complex.I) • τ b) (D : Dirac) {L : ℕ} {x : Site}
    (hx : x ∈ torus L) (t : ℝ) :
    turnBy a L t (bilinear D (τ b) x x) =
      (Real.cos t : ℂ) • bilinear D (τ b) x x - (Real.sin t : ℂ) • bilinear D (τ c) x x ∧
    turnBy a L t (bilinear D (τ c) x x) =
      (Real.cos t : ℂ) • bilinear D (τ c) x x + (Real.sin t : ℂ) • bilinear D (τ b) x x := by
  have hc := site_cube hx
  have e1 : ad (charge (spin a) L) (bilinear D (τ b) x x) = Complex.I • bilinear D (τ c) x x := by
    rw [charge_spin a _ _ hc hc, h1, bilinear_smul_right]
  have e2 : ad (charge (spin a) L) (bilinear D (τ c) x x) = (-Complex.I) • bilinear D (τ b) x x := by
    rw [charge_spin a _ _ hc hc, h2, bilinear_smul_right]
  exact plane_both (H := (charges (spin a) (spin_star a)).H L) e1 e2 t

theorem turn_fixes (a : Fin 4) {T : Flavour} (h : τ a * T = T * τ a) (D : Dirac) {L : ℕ} {x : Site}
    (hx : x ∈ torus L) (t : ℝ) : turnBy a L t (bilinear D T x x) = bilinear D T x x := by
  have hc := site_cube hx
  have e : ad (charge (spin a) L) (bilinear D T x x) = (0:ℂ) • bilinear D T x x := by
    rw [charge_spin a _ _ hc hc, h, sub_self, smul_zero, bilinear_zero, zero_smul]
  have := evolve_eigen (H := (charges (spin a) (spin_star a)).H L) e t
  rwa [mul_zero, Complex.exp_zero, one_smul] at this

theorem mean_map (σ : CAR ≃⋆ₐ[ℂ] CAR) {F E G : Site → CAR} {L : ℕ} {p q : ℂ}
    (h : ∀ x ∈ torus L, σ (F x) = p • E x + q • G x) :
    σ (torusMean F L) = p • torusMean E L + q • torusMean G L := by
  simp only [torusMean, map_smul, map_sum]
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, smul_add,
    smul_comm p, smul_comm q]

/-- The two averages. -/
def scalarMean (L : ℕ) : CAR := torusMean (S 1) L
def pseudoMean (L : ℕ) : CAR := torusMean (P 2) L
/-- The averages that the flavour rotation mixes in. -/
def scalarSide (L : ℕ) : CAR := torusMean (S 2) L
def pseudoSide (L : ℕ) : CAR := torusMean (P 1) L

/-- Rotation of the averages about the third axis. -/
theorem means_turn (L : ℕ) (t : ℝ) :
    turnBy 3 L t (scalarMean L) = (Real.cos t : ℂ) • scalarMean L - (Real.sin t : ℂ) • scalarSide L ∧
    turnBy 3 L t (pseudoMean L) = (Real.cos t : ℂ) • pseudoMean L + (Real.sin t : ℂ) • pseudoSide L := by
  constructor
  · have := mean_map (turnBy 3 L t) (F := S 1) (E := S 1) (G := S 2) (L := L) (p := Real.cos t)
      (q := -(Real.sin t : ℂ)) fun x hx => by
        rw [neg_smul, ← sub_eq_add_neg]; exact (turn_plane 3 pauli.1 pauli.2.1 γ₀ hx t).1
    rwa [neg_smul, ← sub_eq_add_neg] at this
  · exact mean_map (turnBy 3 L t) fun x hx => (turn_plane 3 pauli.1 pauli.2.1 _ hx t).2

/-- The half turn about the third axis changes both signs. The one about the
first axis changes the sign of the pseudoscalar average only. -/
theorem means_flip (L : ℕ) :
    turnBy 3 L Real.pi (scalarMean L) = -scalarMean L ∧
    turnBy 3 L Real.pi (pseudoMean L) = -pseudoMean L ∧
    turnBy 1 L Real.pi (scalarMean L) = scalarMean L ∧
    turnBy 1 L Real.pi (pseudoMean L) = -pseudoMean L := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [(means_turn L _).1]; simp
  · rw [(means_turn L _).2]; simp
  · have := mean_map (turnBy 1 L Real.pi) (F := S 1) (E := S 1) (G := S 1) (L := L) (p := 1)
      (q := 0) fun x hx => by
        rw [one_smul, zero_smul, add_zero]; exact turn_fixes 1 rfl γ₀ hx _
    rwa [one_smul, zero_smul, add_zero] at this
  · have := mean_map (turnBy 1 L Real.pi) (F := P 2) (E := P 2) (G := P 3) (L := L) (p := -1)
      (q := 0) fun x hx => by
        have := (turn_plane 1 pauli.2.2.1 pauli.2.2.2 (Complex.I • (γ₀ * γ₅)) hx Real.pi).1
        rw [Real.cos_pi, Real.sin_pi, Complex.ofReal_zero, zero_smul, sub_zero, Complex.ofReal_neg,
          Complex.ofReal_one] at this
        rw [zero_smul, add_zero]
        exact this
    rwa [zero_smul, add_zero, neg_one_smul] at this

theorem turn_symmetry (κ g : ℝ) (L : ℕ) (t : ℝ) :
    Symmetry κ g L (turnBy 3 L t) ∧ Symmetry κ g L (turnBy 1 L t) :=
  ⟨rotation_symmetry _ (conserved κ g).2.1 L t, rotation_symmetry _ (conserved κ g).2.2 L t⟩

/-! ## The trial state -/

theorem torusMean_star {F : Site → CAR} (h : ∀ x, star (F x) = F x) (L : ℕ) :
    star (torusMean F L) = torusMean F L := by
  simp only [torusMean, star_smul, star_sum, h]
  congr 1
  simp

theorem torusMean_norm {F : Site → CAR} {M : ℝ} (h : ∀ x, ‖F x‖ ≤ M) (L : ℕ) :
    ‖torusMean F L‖ ≤ M := by
  have hM := (norm_nonneg _).trans (h 0)
  rw [torusMean, norm_smul, norm_inv, Complex.norm_natCast]
  have b := (norm_sum_le (torus L) F).trans (Finset.sum_le_sum fun x _ => h x)
  rw [Finset.sum_const, nsmul_eq_mul] at b
  rcases eq_or_ne ((torus L).card : ℝ) 0 with z | z
  · rw [z]; simpa using hM
  · calc _ ≤ ((torus L).card : ℝ)⁻¹ * ((torus L).card * M) :=
          mul_le_mul_of_nonneg_left b (by positivity)
      _ = M := inv_mul_cancel_left₀ z M

/-- X = 1 + B + C. -/
def multiplier (L : ℕ) : CAR := 1 + (scalarMean L + pseudoMean L)

theorem multiplier_star (L : ℕ) : star (multiplier L) = multiplier L := by
  rw [multiplier, star_add, star_add, star_one, scalarMean, pseudoMean, torusMean_star (S_star 1),
    torusMean_star (P_star 2)]

theorem multiplier_norm (L : ℕ) : ‖multiplier L‖ ≤ 9 := by
  have h1 := torusMean_norm (fun x => (order_norm x).1) L
  have h2 := torusMean_norm (fun x => (order_norm x).2.2.2) L
  have h3 := norm_add_le (1:CAR) (scalarMean L + pseudoMean L)
  have h4 := norm_add_le (scalarMean L) (pseudoMean L)
  have h5 : ‖(1:CAR)‖ ≤ 1 := norm_cube (star_one _) (by rw [mul_one, mul_one])
  simp only [scalarMean, pseudoMean, multiplier] at *
  linarith

/-- A ↦ X A X. -/
def sandwich (X : CAR) : CAR →L[ℂ] CAR :=
  (ContinuousLinearMap.mul ℂ CAR X).comp ((ContinuousLinearMap.mul ℂ CAR).flip X)

theorem sandwich_apply (X A : CAR) : sandwich X A = X * A * X := (mul_assoc X A X).symm

def weightOf (κ g : ℝ) (L : ℕ) : ℂ := torusState κ g L (multiplier L * multiplier L)

/-- The trial state of the torus. -/
def trialState (κ g : ℝ) (L : ℕ) : CAR →L[ℂ] ℂ :=
  (weightOf κ g L)⁻¹ • (torusState κ g L).comp (sandwich (multiplier L))

theorem trial_apply (κ g : ℝ) (L : ℕ) (A : CAR) : trialState κ g L A =
    torusState κ g L (multiplier L * A * multiplier L) / weightOf κ g L := by
  change (weightOf κ g L)⁻¹ * torusState κ g L (sandwich _ A) = _
  rw [sandwich_apply, div_eq_inv_mul]

/-- The first moments vanish and the mixed terms drop out. -/
theorem moments (κ g : ℝ) (L : ℕ) :
    weightOf κ g L = 1 + torusState κ g L ((scalarMean L + pseudoMean L) * (scalarMean L + pseudoMean L)) ∧
    torusState κ g L (multiplier L * scalarMean L * multiplier L) =
      2 * torusState κ g L (scalarMean L * scalarMean L) := by
  obtain ⟨f1, f2, f3, f4⟩ := means_flip L
  have jr := (turn_symmetry κ g L Real.pi).1.state
  have kr := (turn_symmetry κ g L Real.pi).2.state
  have unit := (torusState_mem κ g L).1
  simp only [weightOf, multiplier]
  generalize torusState κ g L = r at *
  generalize scalarMean L = B at *
  generalize pseudoMean L = C at *
  have s1 := jr B
  have s2 := jr C
  rw [f1, map_neg] at s1
  rw [f2, map_neg] at s2
  have cub := jr ((B+C)*B*(B+C))
  have jv : turnBy 3 L Real.pi (B+C) = -(B+C) := by rw [map_add, f1, f2, neg_add]
  rw [map_mul (turnBy 3 L Real.pi), map_mul (turnBy 3 L Real.pi), jv, f1, neg_mul_neg, mul_neg,
    map_neg] at cub
  have bc := kr (B*C)
  rw [map_mul (turnBy 1 L Real.pi), f3, f4, mul_neg, map_neg] at bc
  have cb := kr (C*B)
  rw [map_mul (turnBy 1 L Real.pi), f3, f4, neg_mul, map_neg] at cb
  constructor
  · simp only [add_mul, mul_add, one_mul, mul_one, map_add, unit]
    linear_combination (-1:ℂ) * s1 - s2
  · simp only [add_mul, mul_add, one_mul, mul_one, map_add] at cub ⊢
    linear_combination (-1/2:ℂ) * s1 - (1/2:ℂ) * cub - (1/2:ℂ) * bc - (1/2:ℂ) * cb

#print axioms moments
end
end NJL.Model

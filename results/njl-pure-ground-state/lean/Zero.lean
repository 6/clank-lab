import Local
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The zero-temperature limit of a finite Gibbs state is the normalized
trace on the bottom eigenspace. -/
namespace NJL.Zero
open Filter Topology Matrix
noncomputable section
variable {n : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℂ} (hM : M.IsHermitian)

/-- A matrix in an eigenbasis of M. -/
def turn (A : Matrix n n ℂ) : Matrix n n ℂ :=
  star (hM.eigenvectorUnitary : Matrix n n ℂ) * A * hM.eigenvectorUnitary

theorem unit_left : star (hM.eigenvectorUnitary : Matrix n n ℂ) * hM.eigenvectorUnitary = 1 :=
  Unitary.coe_star_mul_self _

theorem unit_right : (hM.eigenvectorUnitary : Matrix n n ℂ) * star (hM.eigenvectorUnitary : Matrix n n ℂ) = 1 :=
  Unitary.coe_mul_star_self _

theorem turn_mul (A B : Matrix n n ℂ) : turn hM (A * B) = turn hM A * turn hM B := by
  simp only [turn, mul_assoc]
  rw [← mul_assoc (hM.eigenvectorUnitary : Matrix n n ℂ) (star _), unit_right, one_mul]

theorem turn_one : turn hM 1 = 1 := by rw [turn, mul_one, unit_left]

theorem turn_star (A : Matrix n n ℂ) : turn hM Aᴴ = (turn hM A)ᴴ := by
  simp only [turn, star_eq_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose, mul_assoc]

theorem turn_trace (A : Matrix n n ℂ) : (turn hM A).trace = A.trace := by
  rw [turn, trace_mul_comm, ← mul_assoc, unit_right, one_mul]

theorem turn_self : turn hM M = diagonal fun j => (hM.eigenvalues j : ℂ) := by
  have h := hM.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at h
  have h2 := congrArg (fun A => star (hM.eigenvectorUnitary : Matrix n n ℂ) * A *
    hM.eigenvectorUnitary) h
  simp only [mul_assoc] at h2
  rw [unit_left, mul_one, ← mul_assoc _ (hM.eigenvectorUnitary : Matrix n n ℂ),
    unit_left, one_mul, ← mul_assoc] at h2
  exact h2

theorem turn_exp (c : ℂ) : turn hM (NormedSpace.exp (c • M)) =
    diagonal fun j => Complex.exp (c * hM.eigenvalues j) := by
  have inv : (hM.eigenvectorUnitary : Matrix n n ℂ)⁻¹ = star (hM.eigenvectorUnitary : Matrix n n ℂ) :=
    inv_eq_left_inv (unit_left hM)
  have h := exp_conj' (hM.eigenvectorUnitary : Matrix n n ℂ) (c • M) ⟨Unitary.toUnits hM.eigenvectorUnitary, rfl⟩
  rw [inv] at h
  rw [turn, ← h]
  have e : star (hM.eigenvectorUnitary : Matrix n n ℂ) * (c • M) * hM.eigenvectorUnitary =
      diagonal fun j => c * hM.eigenvalues j := by
    rw [mul_smul_comm, smul_mul_assoc]
    change c • turn hM M = _
    rw [turn_self, ← diagonal_smul]
    rfl
  rw [e, exp_diagonal]
  congr 1
  funext j
  rw [Complex.exp_eq_exp_ℂ]
  exact Pi.coe_exp (fun j => c * (hM.eigenvalues j : ℂ)) j

/-- The indices of the lowest eigenvalue. -/
def bottom : Finset n := Finset.univ.filter fun j => ∀ i, hM.eigenvalues j ≤ hM.eigenvalues i

theorem bottom_nonempty [Nonempty n] : (bottom hM).Nonempty := by
  obtain ⟨j, hj⟩ := Finite.exists_min hM.eigenvalues
  exact ⟨j, by simpa [bottom] using hj⟩

/-- The normalized trace on the bottom eigenspace. -/
def ground (A : Matrix n n ℂ) : ℂ := ((bottom hM).card : ℂ)⁻¹ * ∑ j ∈ bottom hM, turn hM A j j

theorem gibbs_limit [Nonempty n] (A : Matrix n n ℂ) :
    Tendsto (fun β : ℝ => (A * NormedSpace.exp (-(β:ℂ) • M)).trace /
      (NormedSpace.exp (-(β:ℂ) • M)).trace) atTop (𝓝 (ground hM A)) := by
  obtain ⟨m, hm⟩ := bottom_nonempty hM
  have hm' : ∀ i, hM.eigenvalues m ≤ hM.eigenvalues i := by simpa [bottom] using hm
  let w : ℝ → n → ℂ := fun β j => Complex.exp (-(β:ℂ) * (hM.eigenvalues j - hM.eigenvalues m))
  have wl (j : n) : Tendsto (fun β => w β j) atTop (𝓝 (if j ∈ bottom hM then 1 else 0)) := by
    by_cases h : j ∈ bottom hM
    · have e : hM.eigenvalues j = hM.eigenvalues m := by
        have : ∀ i, hM.eigenvalues j ≤ hM.eigenvalues i := by simpa [bottom] using h
        exact le_antisymm (this m) (hm' j)
      simp only [w, e, sub_self, mul_zero, Complex.exp_zero, ite_eq_left h]
      exact tendsto_const_nhds
    · have lt : 0 < hM.eigenvalues j - hM.eigenvalues m := by
        refine sub_pos.mpr (lt_of_le_of_ne (hm' j) fun e => h ?_)
        simpa [bottom, ← e] using hm'
      rw [ite_eq_right h, tendsto_zero_iff_norm_tendsto_zero]
      have : ∀ β : ℝ, ‖w β j‖ = Real.exp (-(β * (hM.eigenvalues j - hM.eigenvalues m))) := by
        intro β
        simp only [w]
        rw [Complex.norm_exp]
        congr 1
        rw [← Complex.ofReal_sub, ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
        ring
      simp only [this]
      exact Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const lt)
  have num (B : Matrix n n ℂ) : Tendsto (fun β => ∑ j, turn hM B j j * w β j) atTop
      (𝓝 (∑ j ∈ bottom hM, turn hM B j j)) := by
    have := tendsto_finsetSum Finset.univ fun j (_ : j ∈ Finset.univ) =>
      (wl j).const_mul (turn hM B j j)
    simpa [Finset.sum_ite_mem] using this
  have tr (β : ℝ) (B : Matrix n n ℂ) : (B * NormedSpace.exp (-(β:ℂ) • M)).trace =
      Complex.exp (-(β:ℂ) * hM.eigenvalues m) * ∑ j, turn hM B j j * w β j := by
    rw [← turn_trace hM, turn_mul, turn_exp, trace, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [diag_apply, mul_diagonal, mul_left_comm, ← Complex.exp_add]
    congr 2; ring
  have den := num 1
  have one : ∑ j ∈ bottom hM, turn hM 1 j j = (bottom hM).card := by simp [turn_one]
  rw [one] at den
  have c0 : ((bottom hM).card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero_of_mem hm)
  have q := (num A).div den c0
  rw [ground, mul_comm, ← div_eq_mul_inv]
  refine q.congr fun β => ?_
  have t := tr β 1
  rw [one_mul] at t
  rw [tr, t, mul_div_mul_left _ _ (Complex.exp_ne_zero _)]
  rfl

theorem ground_one [Nonempty n] : ground hM 1 = 1 := by
  have c0 : ((bottom hM).card : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr (bottom_nonempty hM))
  simp [ground, turn_one, inv_mul_cancel₀ c0]

/-- The value on a square, by Parseval's identity. -/
theorem ground_square (A : Matrix n n ℂ) : ground hM (Aᴴ * A) =
    (((bottom hM).card : ℝ)⁻¹ * ∑ j ∈ bottom hM, ∑ i, ‖turn hM A i j‖ ^ 2 : ℝ) := by
  rw [ground, turn_mul, turn_star]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_apply, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast; rfl

/-- Transitions from the bottom have nonnegative energy. -/
theorem turn_commutator (A : Matrix n n ℂ) (i j : n) : turn hM (M * A - A * M) i j =
    ((hM.eigenvalues i - hM.eigenvalues j : ℝ) : ℂ) * turn hM A i j := by
  have : turn hM (M * A - A * M) = turn hM (M * A) - turn hM (A * M) := by
    simp only [turn, mul_sub, sub_mul]
  rw [this, turn_mul, turn_mul, turn_self, Matrix.sub_apply, diagonal_mul, mul_diagonal]
  push_cast; ring

#print axioms gibbs_limit
#print axioms ground_square
end
end NJL.Zero

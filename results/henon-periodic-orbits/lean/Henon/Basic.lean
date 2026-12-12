import Henon.Defs

/-!
# Basic facts: products of the matrices `D`, plane vectors, characteristic polynomials
-/

namespace Henon

open Matrix Polynomial

variable {a b : ℝ} {x : ℤ → ℝ}

/-! ## Products -/

theorem Pi_succ (a b : ℝ) (x : ℤ → ℝ) (i : ℤ) (k : ℕ) :
    Pi a b x i (k + 1) = D a b x (i + (k : ℤ)) * Pi a b x i k := rfl

theorem Pi_add (a b : ℝ) (x : ℤ → ℝ) (i : ℤ) (j k : ℕ) :
    Pi a b x i (j + k) = Pi a b x (i + (j : ℤ)) k * Pi a b x i j := by
  induction k with
  | zero => simp [Pi]
  | succ k ih =>
    show Pi a b x i ((j + k) + 1) = _
    rw [Pi_succ, ih, Pi_succ, ← mul_assoc]
    congr 3
    push_cast; ring

theorem det_D (a b : ℝ) (x : ℤ → ℝ) (j : ℤ) : (D a b x j).det = -b := by
  simp [D, det_fin_two_of]

theorem det_Pi (a b : ℝ) (x : ℤ → ℝ) (i : ℤ) (k : ℕ) : (Pi a b x i k).det = (-b) ^ k := by
  induction k with
  | zero => simp [Pi]
  | succ k ih => rw [Pi_succ, det_mul, det_D, ih, pow_succ]; ring

theorem D_shift {p : ℕ} (hper : ∀ n : ℤ, x (n + (p : ℤ)) = x n) (j : ℤ) :
    D a b x (j + (p : ℤ)) = D a b x j := by
  simp [D, hper]

theorem Pi_shift {p : ℕ} (hper : ∀ n : ℤ, x (n + (p : ℤ)) = x n) (i : ℤ) (k : ℕ) :
    Pi a b x (i + (p : ℤ)) k = Pi a b x i k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Pi_succ, Pi_succ, ih, show i + (p : ℤ) + (k : ℤ) = (i + k) + p by ring, D_shift hper]

theorem Pi_shift_mul {p : ℕ} (hper : ∀ n : ℤ, x (n + (p : ℤ)) = x n) (i : ℤ) (q k : ℕ) :
    Pi a b x (i + ((p * q : ℕ) : ℤ)) k = Pi a b x i k := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show i + ((p * (q + 1) : ℕ) : ℤ) = (i + ((p * q : ℕ) : ℤ)) + p by push_cast; ring,
      Pi_shift hper, ih]

theorem Pi_mul_period {p : ℕ} (hper : ∀ n : ℤ, x (n + (p : ℤ)) = x n) (i : ℤ) (q : ℕ) :
    Pi a b x i (p * q) = (Pi a b x i p) ^ q := by
  induction q with
  | zero => simp [Pi]
  | succ q ih =>
    rw [show p * (q + 1) = p * q + p by ring, Pi_add, Pi_shift_mul hper, ih, pow_succ']

/-- Two matrices with `A B = B M` and `B` invertible have the same trace. -/
theorem trace_eq_of_mul_eq {A B M : Matrix (Fin 2) (Fin 2) ℝ} (h : A * B = B * M)
    (hB : B.det ≠ 0) : A.trace = M.trace := by
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr hB
  have hM : M = B⁻¹ * (A * B) := by
    rw [h, ← mul_assoc, nonsing_inv_mul _ hu, one_mul]
  rw [hM, trace_mul_comm, mul_assoc, mul_nonsing_inv _ hu, mul_one]

/-- For a `p`-periodic orbit, `Π(i, i + p)` has the same trace for every `i`. -/
theorem trace_Pi_shift (hb : b ≠ 0) {p : ℕ} (hper : ∀ n : ℤ, x (n + (p : ℤ)) = x n) (i : ℤ) :
    (Pi a b x i p).trace = (Pi a b x 0 p).trace := by
  have step : ∀ c : ℤ, (Pi a b x (c + 1) p).trace = (Pi a b x c p).trace := by
    intro c
    apply trace_eq_of_mul_eq (B := D a b x c)
    · have h1 := Pi_add a b x c 1 p
      have h2 := Pi_add a b x c p 1
      rw [add_comm 1 p, h2] at h1
      have h3 : Pi a b x (c + 1) p * D a b x c = Pi a b x (c + ((1 : ℕ) : ℤ)) p * Pi a b x c 1 := by
        simp [Pi]
      rw [h3, ← h1]
      simp [Pi, D_shift hper]
    · rw [det_D]; exact neg_ne_zero.mpr hb
  induction i using Int.induction_on with
  | zero => rfl
  | succ c ih => rw [step, ih]
  | pred c ih =>
    have h := step (-(c : ℤ) - 1)
    rw [show -(c : ℤ) - 1 + 1 = -c by ring] at h
    rw [← h, ih]

/-! ## Plane vectors -/

/-- The dot product, written out. -/
def dot (u v : Fin 2 → ℝ) : ℝ := u 0 * v 0 + u 1 * v 1

theorem nrm_nonneg (v : Fin 2 → ℝ) : 0 ≤ nrm v := Real.sqrt_nonneg _

theorem nrm_sq (v : Fin 2 → ℝ) : nrm v ^ 2 = v 0 ^ 2 + v 1 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem nrm_pos {v : Fin 2 → ℝ} (hv : v ≠ 0) : 0 < nrm v := by
  rcases (nrm_nonneg v).lt_or_eq with h | h
  · exact h
  · exfalso; apply hv
    have h2 : v 0 ^ 2 + v 1 ^ 2 = 0 := by rw [← nrm_sq, ← h]; ring
    have h0 : v 0 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have h1 : v 1 = 0 := by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    ext i; fin_cases i <;> simp [h0, h1]

theorem lagrange (u v : Fin 2 → ℝ) :
    nrm u ^ 2 * nrm v ^ 2 = dot u v ^ 2 + cross u v ^ 2 := by
  rw [nrm_sq, nrm_sq]; simp only [dot, cross]; ring

theorem abs_cross_le (u v : Fin 2 → ℝ) : |cross u v| ≤ nrm u * nrm v := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg (nrm_nonneg u) (nrm_nonneg v))
  nlinarith [lagrange u v, sq_nonneg (dot u v)]

theorem abs_dot_le (u v : Fin 2 → ℝ) : |dot u v| ≤ nrm u * nrm v := by
  apply abs_le_of_sq_le_sq _ (mul_nonneg (nrm_nonneg u) (nrm_nonneg v))
  nlinarith [lagrange u v, sq_nonneg (cross u v)]

theorem nrm_add_le (u v : Fin 2 → ℝ) : nrm (u + v) ≤ nrm u + nrm v := by
  rw [nrm, Real.sqrt_le_left (add_nonneg (nrm_nonneg u) (nrm_nonneg v))]
  have h := (abs_le.mp (abs_dot_le u v)).2
  have hu := nrm_sq u
  have hv := nrm_sq v
  simp only [Pi.add_apply]
  simp only [dot] at h
  nlinarith

theorem nrm_smul (c : ℝ) (v : Fin 2 → ℝ) : nrm (c • v) = |c| * nrm v := by
  rw [nrm, nrm, ← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg c)]
  congr 1; simp only [Pi.smul_apply, smul_eq_mul]; ring

theorem nrm_neg (v : Fin 2 → ℝ) : nrm (-v) = nrm v := by
  simp [nrm]

theorem cross_mulVec (P : Matrix (Fin 2) (Fin 2) ℝ) (u v : Fin 2 → ℝ) :
    cross (P *ᵥ u) (P *ᵥ v) = P.det * cross u v := by
  simp only [cross, mulVec, dotProduct, Fin.sum_univ_two, det_fin_two]; ring

theorem nrm_e : nrm e = 1 := by simp [nrm, e]

/-! ## Characteristic polynomials of 2 × 2 matrices -/

theorem charpoly_eq_of (M : Matrix (Fin 2) (Fin 2) ℝ) (l₁ l₂ : ℝ) (ht : M.trace = l₁ + l₂)
    (hd : M.det = l₁ * l₂) : M.charpoly = (X - C l₁) * (X - C l₂) := by
  rw [charpoly_fin_two, ht, hd, map_add, map_mul]; ring

theorem trace_det_of_charpoly {M : Matrix (Fin 2) (Fin 2) ℝ} {l₁ l₂ : ℝ}
    (h : M.charpoly = (X - C l₁) * (X - C l₂)) : M.trace = l₁ + l₂ ∧ M.det = l₁ * l₂ := by
  rw [charpoly_fin_two] at h
  have h0 := congrArg (Polynomial.eval 0) h
  have h1 := congrArg (Polynomial.eval 1) h
  simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C] at h0 h1
  constructor <;> nlinarith

theorem charpoly_eq_of_trace_det {M M' : Matrix (Fin 2) (Fin 2) ℝ} (ht : M.trace = M'.trace)
    (hd : M.det = M'.det) : M.charpoly = M'.charpoly := by
  rw [charpoly_fin_two, charpoly_fin_two, ht, hd]

theorem isSaddle_of_trace_det {M M' : Matrix (Fin 2) (Fin 2) ℝ} (ht : M.trace = M'.trace)
    (hd : M.det = M'.det) (h : IsSaddle M) : IsSaddle M' := by
  obtain ⟨l₁, l₂, hc, h1, h2⟩ := h
  exact ⟨l₁, l₂, by rw [← charpoly_eq_of_trace_det ht hd, hc], h1, h2⟩

end Henon

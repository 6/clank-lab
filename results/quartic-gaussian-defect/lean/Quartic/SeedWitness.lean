import Quartic.Seed

set_option maxRecDepth 8192

/-! The exact indexing and evaluation point of the recorded (8,11) witness. -/

namespace QuarticSeed.Witness

open QuarticMinor

abbrev Quartet (n : ℕ) := Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)

private def atLeast {n : ℕ} (i : Fin n) : List (Fin n) :=
  (List.finRange n).filter (i ≤ ·)

/-- Lexicographic order of sorted tuples. Zero denotes the homogenizing variable. -/
def rows (n : ℕ) : List (Quartet n) :=
  (List.finRange (n + 1)).flatMap fun i =>
    (atLeast i).flatMap fun j =>
      (atLeast j).flatMap fun h =>
        (atLeast h).map fun l => (i, j, h, l)

/-- Jacobian column order within a component, with one coordinate per symmetric
covariance entry. -/
def slots (n : ℕ) : List (Slot n) :=
  .weight :: ((List.finRange n).map Slot.mean ++
    (List.finRange n).flatMap fun i =>
      (List.finRange n).filterMap fun j =>
        if h : i ≤ j then some (.covariance ⟨(i, j), h⟩) else none)

/-- Concatenate all component blocks. -/
def columns (n k : ℕ) : List (Parameter n k) :=
  (List.finRange k).flatMap fun c => (slots n).map fun s => (c, s)

theorem rows_length : (rows 8).length = 495 := by decide +kernel
theorem columns_length : (columns 8 11).length = 495 := by decide +kernel

def rowAt (r : Fin 495) : Quartet 8 := (rows 8)[r.val]'(by rw [rows_length]; exact r.isLt)
def columnAt (j : Fin 495) : Parameter 8 11 :=
  (columns 8 11)[j.val]'(by rw [columns_length]; exact j.isLt)

theorem last_row : rowAt 494 = (8, 8, 8, 8) := by decide +kernel
theorem last_column :
    columnAt 494 = (10, .covariance ⟨(7, 7), by decide⟩) := by decide +kernel

/-- Convert the encoded ordered quartet to its exponent vector. -/
noncomputable def exponents {n : ℕ} (r : Quartet n) : Fin (n + 1) →₀ ℕ :=
  Finsupp.single r.1 1 + Finsupp.single r.2.1 1 +
    Finsupp.single r.2.2.1 1 + Finsupp.single r.2.2.2 1

private def draw (seed : ℕ) : ℕ → ℕ
  | 0 => seed
  | d + 1 => 48271 * draw seed d % 2147483647

private def factor (c : Fin 11) (i j : Fin 8) : ℤ :=
  Int.ofNat (draw 20261202 (72 * c.val + 8 + 8 * i.val + j.val + 1) % 7) - 3

/-- The first eight draws of each 72-draw block give the means. The other 64
give a row-major factor of the evaluation covariance (I + L Lᵀ). -/
def point : Parameter 8 11 → ℤ
  | (_, .weight) => 1
  | (c, .mean i) => Int.ofNat (draw 20261202 (72 * c.val + i.val + 1) % 19) - 9
  | (c, .covariance ij) =>
    (if ij.1.1 = ij.1.2 then 1 else 0) +
      ∑ l, factor c ij.1.1 l * factor c ij.1.2 l

theorem sampled_means :
    point (0, .mean 0) = 4 ∧ point (1, .mean 0) = -4 ∧ point (10, .mean 7) = 1 := by
  decide +kernel

theorem sampled_covariances :
    point (0, .covariance ⟨(0, 1), by decide⟩) = 2 ∧
      point (10, .covariance ⟨(7, 7), by decide⟩) = 46 := by
  decide +kernel

noncomputable section

/-- The unrestricted-weight cone Jacobian in the certificate's row and column order. -/
def jacobian : Matrix (Fin 495) (Fin 495) (ParameterPolynomial 8 11) :=
  fun i j => jacobianEntry (exponents (rowAt i)) (columnAt j)

/-- The explicitly specialized matrix in the dump order. Its entries are the
ordinary coefficients of the four Gaussian derivative cases. -/
def residue : Matrix (Fin 495) (Fin 495) (ZMod 1009) :=
  fun i j =>
    (residueColumn 1009 point (columnAt j).1 (columnAt j).2).coeff (exponents (rowAt i))

theorem residue_eq_specialization : (specialize 1009 point).mapMatrix jacobian = residue := by
  ext i j
  exact specialize_jacobianEntry 1009 point (columnAt j).1 (columnAt j).2 (exponents (rowAt i))

/-- Retain precisely indices zero through 493 in their original order. -/
def retained : Fin 494 ↪ Fin 495 := Fin.castLEEmb (by decide)

/-- The exact determinant premise checked by the frozen computation.
Transposition in the Python verifier does not change this determinant. -/
def RecordedDeterminant : Prop :=
  (residue.submatrix retained retained).det = 729

theorem recorded_transposed_determinant_iff :
    (residue.submatrix retained retained).transpose.det = 729 ↔ RecordedDeterminant := by
  rw [Matrix.det_transpose]
  rfl

theorem rank_of_recorded_determinant (h : RecordedDeterminant) :
    ((jacobian.map toRationalFunctions).submatrix retained retained).rank = 494 ∧
      494 ≤ (jacobian.map toRationalFunctions).rank := by
  have hsub :
      (specialize 1009 point).mapMatrix (jacobian.submatrix retained retained) =
        residue.submatrix retained retained := by
    exact congrArg (fun m => m.submatrix retained retained) residue_eq_specialization
  have hnonzero :
      ((specialize 1009 point).mapMatrix (jacobian.submatrix retained retained)).det ≠ 0 := by
    rw [hsub, show (residue.submatrix retained retained).det = 729 from h]
    decide
  simpa using rank_of_specialized_minor jacobian retained retained 1009 point hnonzero

theorem corank_of_recorded_determinant (h : RecordedDeterminant) :
    495 - (jacobian.map toRationalFunctions).rank ≤ 1 := by
  calc
    495 - (jacobian.map toRationalFunctions).rank ≤ 495 - 494 :=
      Nat.sub_le_sub_left (rank_of_recorded_determinant h).2 495
    _ = 1 := by decide

end

end QuarticSeed.Witness

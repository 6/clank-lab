import Ops
import Residue
namespace Marin.Explicit
open Matrix
noncomputable section

def ser (p : Series) : K := emb (PowerSeries.mk fun i => (p i : ℚ))

theorem ser_ne {p : Series} (h : p ≠ fun _ => 0) : ser p ≠ 0 := by
  intro he
  rw [ser, ← map_zero emb] at he
  apply h
  funext i
  have hi := congrArg (PowerSeries.coeff ℚ i) (emb_inj he)
  simpa using hi

theorem ser_add (p r : Series) : ser (fun i => p i + r i) = ser p + ser r := by
  unfold ser
  rw [← map_add]
  congr 1
  ext; simp

theorem ser_sub (p r : Series) : ser (fun i => p i - r i) = ser p - ser r := by
  unfold ser
  rw [← map_sub]
  congr 1
  ext; simp

theorem ser_shift (p : Series) : ser (shift p) = q * ser p := by
  unfold ser q
  rw [← map_mul]
  congr 1
  ext i
  cases i <;> simp [shift,PowerSeries.coeff_succ_X_mul]

def impulse : Series := fun n => if n = 0 then 1 else 0
theorem first : ser impulse = 1 := by
  rw [ser, ← map_one emb]
  congr 1
  ext i
  cases i <;> simp [impulse]

theorem last : ser seed.2.2.2 = 1 + 2*q - q^2 + q^3 := by
  have h : seed.2.2.2 = fun i => impulse i + shift impulse i + shift impulse i -
      shift (shift impulse) i + shift (shift (shift impulse)) i := by
    funext i
    match i with
    | 0 | 1 | 2 | 3 | _+4 => rfl
  rw [h, ser_add, ser_sub, ser_add, ser_add]
  simp only [ser_shift, first]; ring

def row (p : Row) : Mat K :=
  stdBasisMatrix 0 0 (ser p.1) + stdBasisMatrix 0 1 (ser p.2.1) +
  stdBasisMatrix 0 2 (ser p.2.2.1) + stdBasisMatrix 0 3 (ser p.2.2.2)

def diag4 : Code :=
  [⟨0,0,0,0,1⟩,⟨1,1,0,0,1⟩,⟨2,2,0,0,1⟩,⟨3,3,0,0,1⟩]

theorem q2 : q ^ (2 : ℤ) = q ^ (2 : ℕ) := zpow_ofNat q 2
theorem q3 : q ^ (3 : ℤ) = q ^ (3 : ℕ) := zpow_ofNat q 3
set_option maxHeartbeats 2000000
local macro "check_row" : tactic =>
  `(tactic|
    (ext i j
     by_cases hi : i = 0
     · subst i
       simp only [row, add_mul, add_apply, StdBasisMatrix.mul_left_apply_same]
       fin_cases j <;> simp [turn, rot, op, stepA, stepB, pick, col, get, diag4,
         readM, single, base, q2, q3, stdBasisMatrix, ser_add, ser_sub, ser_shift] <;> ring
     · simp [row, add_mul, StdBasisMatrix.mul_left_apply_of_ne, hi, smul_apply]
       simp [pick, readM, single, stdBasisMatrix, hi, Ne.symm hi]))

theorem row_rot (p : Row) : row p * readM base turn = row (rot p) := by check_row
theorem row_A (p : Row) : row p * readM base (op .A) = row (stepA p) := by check_row
theorem row_B (p : Row) : row p * readM base (op .B) = row (stepB p) := by check_row
theorem row_diag (p : Row) : row p * readM base diag4 = row p := by check_row
theorem row_pick (s : Slot) (p : Row) :
    row p * readM base (pick (col s)) = ser (get s p) • readM base (pick 0) := by
  cases s <;> check_row

theorem row_cycle (p : Row) (i : Nat) : row p * readM base (turns i) = row (cycle p i) := by
  induction i with
  | zero => rw [turns, read_eye, mul_one]; rfl
  | succ i ih => rw [turns, read_prod, ← mul_assoc, ih, row_rot]; rfl

theorem row_move (p : Row) (i : Nat) (f : Core) (j : Nat) :
    row p * readM base (transition i f j) = row (move p i f j) := by
  rw [transition, read_prod, read_prod, ← mul_assoc, ← mul_assoc, row_cycle]
  cases f
  · simp [op, row_cycle, move]
  · rw [row_A, row_cycle]; rfl
  · rw [row_B, row_cycle]; rfl

theorem read_pick (i : Ix) : readM base (pick i) = stdBasisMatrix i 0 (1:K) := by
  simp [pick, readM, single, base]

theorem row_start : readM base start = row seed := by
  have h : row seed = stdBasisMatrix 0 0 q + stdBasisMatrix 0 1 q +
      stdBasisMatrix 0 2 q + stdBasisMatrix 0 3 (1 + 2*q - q^2 + q^3) := by
    rw [row, last]
    change stdBasisMatrix 0 0 (ser (shift impulse)) + stdBasisMatrix 0 1 (ser (shift impulse)) +
      stdBasisMatrix 0 2 (ser (shift impulse)) + _ = _
    rw [ser_shift, first, mul_one]
  rw [h]
  ext i j
  by_cases hi : i = 0
  · subst i; fin_cases j <;> simp [start, readM, single, base, q2, q3, stdBasisMatrix]; ring
  · simp [start, readM, single, stdBasisMatrix, hi, Ne.symm hi]

theorem entry : readM base (pick 0) * readM base start = row seed := by
  rw [row_start, row, read_pick]
  simp [mul_add, StdBasisMatrix.mul_same]

theorem pick_idem : readM base (pick 0) * readM base (pick 0) = readM base (pick 0) := by
  rw [read_pick, StdBasisMatrix.mul_same, one_mul]

end
end Marin.Explicit

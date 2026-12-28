import Schedule
import WalkBudget

/-! Synchronized grids for varying the prefix one tick at a time and
the other positions D ticks at a time. -/
namespace Traffic.V2
open Finset
noncomputable section

structure Ticks where
  D : ℕ
  H : ℕ
  U : ℕ
  hD : 0 < D
  refinement : 0 < H
  unit : 1 ≤ U

namespace Ticks
variable (T : Ticks)

def Z := T.D * T.H
def L := 4 * T.H * T.U
def s := 1 / (4 * (T.Z : ℝ))
def τ := 1 / (4 * (T.H : ℝ))

theorem prefix_pos : 0 < T.Z := Nat.mul_pos T.hD T.refinement
theorem small_pos : 0 < T.s := by
  have := T.prefix_pos
  unfold s
  positivity

theorem step_pos : 0 < T.τ := by
  have := T.refinement
  unfold τ
  positivity

theorem size : 1 ≤ T.L :=
  Nat.mul_pos (Nat.mul_pos (by decide) T.refinement) T.unit

theorem span : (T.Z : ℝ) * T.s = 1/4 := by
  have : (T.Z : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr T.prefix_pos.ne'
  unfold s
  field_simp

theorem cap : (T.L : ℝ) * T.τ = T.U := by
  have : (T.H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr T.refinement.ne'
  unfold τ L
  push_cast
  field_simp

theorem step : (T.D : ℝ) * T.s = T.τ := by
  have : (T.D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr T.hD.ne'
  unfold s Z τ
  push_cast
  field_simp

def grid (n : ℕ) : Grid where
  m := T.D + n
  phases := (Nat.add_pos_left T.hD n)
  S := (Icc 1 (4*T.Z*T.U)).image (fun l : ℕ => (l : ℝ) * T.s)
  s := T.s
  botMem := mem_image.mpr ⟨1, mem_Icc.mpr ⟨le_rfl, Nat.mul_pos
    (Nat.mul_pos (by decide) T.prefix_pos) T.unit⟩, by simp⟩
  topMem := mem_image.mpr ⟨4*T.Z, mem_Icc.mpr ⟨Nat.mul_pos (by decide) T.prefix_pos,
    Nat.le_mul_of_pos_right _ T.unit⟩, by push_cast; linarith [T.span]⟩
  pos := T.small_pos
  least := by
    intro q hq
    obtain ⟨l,hl,rfl⟩ := mem_image.mp hq
    exact le_mul_of_one_le_left T.small_pos.le (by exact_mod_cast (mem_Icc.mp hl).1)

variable (n : ℕ)

theorem mem {l : ℕ} (hl : 1 ≤ l) (hu : l ≤ 4*T.Z*T.U) :
    (l : ℝ) * T.s ∈ (T.grid n).S := mem_image.mpr ⟨l, mem_Icc.mpr ⟨hl, hu⟩, rfl⟩

theorem level (l : ℕ) (hl : 1 ≤ l) (hu : l ≤ T.L) :
    (l : ℝ) * T.τ ∈ (T.grid n).S := by
  have e : T.L*T.D = 4*T.Z*T.U := by unfold L Z; ring
  rw [← step, ← mul_assoc, ← Nat.cast_mul]
  exact T.mem n (Nat.mul_pos hl T.hD) (e ▸ Nat.mul_le_mul_right T.D hu)

theorem prefix_grid {j : ℕ} (hl : T.Z ≤ j) (hu : j ≤ 2*T.Z) :
    (j : ℝ) * T.s ∈ (T.grid n).S := by
  have hz := T.prefix_pos
  have he := Nat.le_mul_of_pos_right (4*T.Z) T.unit
  exact T.mem n (by omega) (by omega)

theorem prefix_range {j : ℕ} (hl : T.Z ≤ j) (hu : j ≤ 2*T.Z) :
    (j : ℝ) * T.s ∈ Set.Icc (1/4 : ℝ) (1/2) := by
  have lo := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hl) T.small_pos.le
  have hi := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hu) T.small_pos.le
  push_cast at hi
  constructor <;> linarith [T.span]

theorem z_eq (l : ℕ) : WalkBudget.z T.s l = ((T.Z + l : ℕ) : ℝ) * T.s := by
  rw [WalkBudget.z, Nat.cast_add, add_mul, T.span]

theorem z_grid {l : ℕ} (hl : l ≤ T.Z) : WalkBudget.z T.s l ∈ (T.grid n).S := by
  rw [z_eq]
  exact T.prefix_grid n (by omega) (by omega)

theorem z_range {l : ℕ} (hl : l ≤ T.Z) :
    WalkBudget.z T.s l ∈ Set.Icc (1/4 : ℝ) (1/2) := by
  rw [z_eq]
  exact T.prefix_range (by omega) (by omega)

variable {α : Type} (M : ℕ) (δ ν : ℝ) (X : α → ℝ) (R : Screen (Fin (T.D+n)) α) (χ : α → ℝ)

def config : Schedule.Config (T.grid n) α := ⟨T.D, T.L, M, T.τ, δ, ν, X, R, χ⟩

theorem regular (hw : ∀ a, χ a ∈ Set.Icc (0 : ℝ) 1) :
    Schedule.Regular (T.config n M δ ν X R χ) :=
  ⟨T.size, T.step_pos, T.level n, hw⟩

end Ticks
end
end Traffic.V2

#print axioms Traffic.V2.Ticks.cap
#print axioms Traffic.V2.Ticks.step
#print axioms Traffic.V2.Ticks.z_grid
#print axioms Traffic.V2.Ticks.z_range
#print axioms Traffic.V2.Ticks.regular

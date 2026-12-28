import Keys
import Stairs
import Band

/-! One finite family for the coverage and price tests. The list of
admitted steps at fixed offsets is common to all stages. -/
namespace Traffic.V2.Schedule
open Finset Real Law
open scoped Classical
noncomputable section

structure Config (g : Grid) (α : Type) where
  D : ℕ
  L : ℕ
  M : ℕ
  τ : ℝ
  δ : ℝ
  ν : ℝ
  X : α → ℝ
  R : Screen (Fin g.m) α
  χ : α → ℝ

structure Stage where
  k : ℕ
  q : ℕ
  z : ℝ
  v : ℝ

variable {g : Grid} {α β : Type} (C : Config g α)

def pred {m : ℕ} (i : Fin m) : Fin m := ⟨i.val - 1, by omega⟩

def h := log (1 - 2*C.δ)
def y (x : Fin g.m → α) (a : Keys.Label g.m) :=
  C.X (x a.1) + Band.roundedLog C.ν (a.2 * C.τ)
def E (x : Fin g.m → α) :=
  ((univ.filter (fun i : Fin g.m => C.D ≤ i.val)) ×ˢ Icc 2 C.L).filter (fun a => y C x a ≤ h C)

def skip (b : Stage) := @Margins.skip g.m C.D b.k C.M b.q
def start (b : Stage) : Profile g.m := fun i => if i.val < C.D then b.z else C.τ
def steps (b : Stage) (x : Fin g.m → α) := Keys.steps (E C x) C.D b.k (y C x) b.v
def keep (b : Stage) (x : Fin g.m → α) (a : Keys.Label g.m) : ℝ :=
  if ¬skip C b a.1 ∧ y C x a ∈ Set.Icc (log C.δ) (h C - 2*C.δ^2) ∧
      C.R.ok {a.1, pred a.1} 4 x
  then C.χ (x a.1) * C.χ (x (pred a.1)) else 0
def path (b : Stage) (x : Fin g.m → α) :=
  Stairs.walk g (start C b) C.τ (keep C b x) (steps C b x)

structure Regular : Prop where
  levels : 1 ≤ C.L
  ht : 0 < C.τ
  grid : ∀ l : ℕ, 1 ≤ l → l ≤ C.L → (l : ℝ)*C.τ ∈ g.S
  weight : ∀ a, C.χ a ∈ Set.Icc (0 : ℝ) 1

variable (b : Stage) (x : Fin g.m → α)

theorem memE (a : Keys.Label g.m) :
    a ∈ E C x ↔ (C.D ≤ a.1.val ∧ 2 ≤ a.2 ∧ a.2 ≤ C.L) ∧ y C x a ≤ h C := by
  simp [E]

theorem admitted (a : Keys.Label g.m) :
    a ∈ steps C b x ↔ (C.D ≤ a.1.val ∧ 2 ≤ a.2 ∧ a.2 ≤ C.L) ∧ y C x a ≤ h C := by
  rw [← List.mem_toFinset, steps, Keys.listed, memE]

def count (i : Fin g.m) : ℕ := if i.val < C.D then 0 else C.L - 1

theorem cap : ∀ a ∈ steps C b x, 2 ≤ a.2 ∧ a.2 ≤ count C a.1 + 1 := by
  intro a ha
  obtain ⟨⟨hD, hl, hL⟩, _⟩ := (admitted C b x a).mp ha
  rw [count, ite_eq_right (not_lt.mpr hD)]
  omega

theorem bounded (r : Regular C) (a : Keys.Label g.m) :
    keep C b x a ∈ Set.Icc (0 : ℝ) 1 := by
  unfold keep
  split
  · exact ⟨mul_nonneg (r.weight _).1 (r.weight _).1,
      (mul_le_of_le_one_right (r.weight _).1 (r.weight _).2).trans (r.weight _).2⟩
  · exact ⟨le_rfl, zero_le_one⟩

theorem valid (r : Regular C) (hz : b.z ∈ g.S) : (path C b x).Good := by
  refine Stairs.good_of_levels _ _ _ _ _ (count C) (Keys.nodup ..) r.ht
    (fun a _ => bounded C b x r a) (cap C b x) ?_
  intro i l hl
  unfold count at hl
  unfold start
  split
  next hi =>
    rw [ite_eq_left hi] at hl
    simp [Nat.eq_zero_of_le_zero hl, hz]
  next hi =>
    rw [ite_eq_right hi] at hl
    have hL := r.levels
    convert r.grid (l+1) (by omega) (by omega) using 1
    push_cast
    ring

def draw (r : Regular C) (B : β → Stage) (Q : Law β) (P : Law α)
    (hz : ∀ j ∈ Q.S, (B j).z ∈ g.S) : Draw g β (Fin g.m) α where
  Q := Q
  P := P
  path j := path C (B j)
  valid j hj x _ := valid C _ x r (hz j hj)

end
end Traffic.V2.Schedule

#print axioms Traffic.V2.Schedule.admitted
#print axioms Traffic.V2.Schedule.bounded
#print axioms Traffic.V2.Schedule.valid

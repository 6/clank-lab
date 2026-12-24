import Mathlib.Tactic
import Mathlib.Data.Set.Finite.List

/-! Sign words as lists, their number of sign changes, and the four ways to put two letters
in front of a word. -/
namespace Rows
set_option autoImplicit false

abbrev W := List Bool

/-- Number of sign changes. -/
def chg : W → ℕ
  | a :: b :: l => (if a = b then 0 else 1) + chg (b :: l)
  | _ => 0

/-- Words of length `n` with at most `k` changes. -/
def T (n k : ℕ) (x : W) : Prop := x.length = n ∧ chg x ≤ k

/-- Flip the first letter. -/
def fl : W → W
  | a :: l => (!a) :: l
  | [] => []

/-- Two words that differ in exactly one letter. -/
inductive Nb : W → W → Prop
  | head (a : Bool) (l : W) : Nb (a :: l) ((!a) :: l)
  | tail (a : Bool) {l m : W} : Nb l m → Nb (a :: l) (a :: m)

/-- The first two letters agree. -/
def Lo : W → Prop
  | a :: b :: _ => a = b
  | _ => False

def ss : W → W
  | a :: l => a :: a :: a :: l
  | [] => []
def so : W → W
  | a :: l => (!a) :: a :: a :: l
  | [] => []
def oo : W → W
  | a :: l => (!a) :: (!a) :: a :: l
  | [] => []
def os : W → W
  | a :: l => a :: (!a) :: a :: l
  | [] => []

@[simp] theorem fl_fl (x : W) : fl (fl x) = x := by cases x <;> simp [fl]
theorem fl_ne {x : W} (h : x ≠ []) : fl x ≠ x := by
  cases x with
  | nil => exact absurd rfl h
  | cons a l => cases a <;> simp [fl]
theorem fl_inj {x y : W} (h : fl x = fl y) : x = y := by
  rw [← fl_fl x, h, fl_fl]

theorem Nb.symm {x y : W} (h : Nb x y) : Nb y x := by
  induction h with
  | head a l => simpa using Nb.head (!a) l
  | tail a _ ih => exact .tail a ih
theorem Nb.length {x y : W} (h : Nb x y) : y.length = x.length := by
  induction h with
  | head a l => rfl
  | tail a _ ih => simp [ih]
theorem Nb.left {x y : W} (h : Nb x y) : x ≠ [] := by cases h <;> simp
theorem Nb.right {x y : W} (h : Nb x y) : y ≠ [] := h.symm.left
theorem Nb.ne {x y : W} (h : Nb x y) : x ≠ y := by
  induction h with
  | head a l => cases a <;> simp
  | tail a _ ih => simpa using ih
theorem nb_fl {x : W} (h : x ≠ []) : Nb x (fl x) := by
  cases x with
  | nil => exact absurd rfl h
  | cons a l => exact .head a l

/-- A step that does not flip the first letter keeps it. -/
theorem Nb.same {x y : W} (h : Nb x y) (n : y ≠ fl x) :
    ∃ a l m, x = a :: l ∧ y = a :: m ∧ Nb l m := by
  cases h with
  | head a l => exact absurd rfl n
  | tail a h => exact ⟨a, _, _, rfl, rfl, h⟩

section rows
variable {x y v w : W}

theorem nb_ss (h : Nb v w) (n : w ≠ fl v) : Nb (ss v) (ss w) := by
  obtain ⟨a, l, m, rfl, rfl, k⟩ := h.same n
  exact .tail _ (.tail _ (.tail _ k))
theorem nb_so (h : Nb v w) (n : w ≠ fl v) : Nb (so v) (so w) := by
  obtain ⟨a, l, m, rfl, rfl, k⟩ := h.same n
  exact .tail _ (.tail _ (.tail _ k))
theorem nb_oo (h : Nb v w) (n : w ≠ fl v) : Nb (oo v) (oo w) := by
  obtain ⟨a, l, m, rfl, rfl, k⟩ := h.same n
  exact .tail _ (.tail _ (.tail _ k))
theorem nb_os (h : Nb v w) (n : w ≠ fl v) : Nb (os v) (os w) := by
  obtain ⟨a, l, m, rfl, rfl, k⟩ := h.same n
  exact .tail _ (.tail _ (.tail _ k))
theorem nb_oo_so (h : v ≠ []) : Nb (oo v) (so v) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h
  simpa [oo, so] using Nb.tail (!a) (.head (!a) (a :: l))
theorem nb_so_ss (h : v ≠ []) : Nb (so v) (ss v) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h
  simpa [so, ss] using Nb.head (!a) (a :: a :: l)
theorem nb_os_oo (h : v ≠ []) : Nb (os v) (oo v) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h
  exact .head a _
theorem nb_ss_os (h : v ≠ []) : Nb (ss v) (os v) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h
  exact .tail _ (.head a _)
theorem nb_ss_oo (h : v ≠ []) : Nb (ss v) (oo (fl v)) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h
  simpa [ss, oo, fl] using Nb.tail a (.tail a (.head a l))
theorem nb_so_os (h : v ≠ []) : Nb (so v) (os (fl v)) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h
  simpa [so, os, fl] using Nb.tail (!a) (.tail a (.head a l))

/-- Every word of length at least three lies in exactly one row. -/
theorem rows (h : 3 ≤ x.length) :
    ∃ v, v ≠ [] ∧ (x = ss v ∨ x = so v ∨ x = oo v ∨ x = os v) := by
  match x, h with
  | a :: b :: c :: l, _ =>
    refine ⟨c :: l, by simp, ?_⟩
    cases a <;> cases b <;> cases c <;> simp [ss, so, oo, os]

theorem len_ss (h : v ≠ []) : (ss v).length = v.length + 2 := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; simp [ss]
theorem len_so (h : v ≠ []) : (so v).length = v.length + 2 := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; simp [so]
theorem len_oo (h : v ≠ []) : (oo v).length = v.length + 2 := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; simp [oo]
theorem len_os (h : v ≠ []) : (os v).length = v.length + 2 := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; simp [os]
theorem chg_ss (v : W) : chg (ss v) = chg v := by
  cases v <;> simp [ss, chg]
theorem chg_so (h : v ≠ []) : chg (so v) = chg v + 1 := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; cases a <;> simp [so, chg] <;> omega
theorem chg_oo (h : v ≠ []) : chg (oo v) = chg v + 1 := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; cases a <;> simp [oo, chg] <;> omega
theorem chg_os (h : v ≠ []) : chg (os v) = chg v + 2 := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; cases a <;> simp [os, chg] <;> omega

theorem T.ne {n k : ℕ} (h : T (n+1) k x) : x ≠ [] := by
  rintro rfl; simp [T] at h
theorem T.mono {n k j : ℕ} (h : T n k x) (e : k ≤ j) : T n j x := ⟨h.1, h.2.trans e⟩
theorem T_ss {n k : ℕ} (h : v ≠ []) : T (n+2) k (ss v) ↔ T n k v := by
  simp [T, len_ss h, chg_ss]
theorem T_so {n k : ℕ} (h : v ≠ []) : T (n+2) (k+1) (so v) ↔ T n k v := by
  simp [T, len_so h, chg_so h]
theorem T_oo {n k : ℕ} (h : v ≠ []) : T (n+2) (k+1) (oo v) ↔ T n k v := by
  simp [T, len_oo h, chg_oo h]
theorem T_os {n k : ℕ} (h : v ≠ []) : T (n+2) (k+2) (os v) ↔ T n k v := by
  simp [T, len_os h, chg_os h]

/-- Flipping the first letter changes the number of changes by one. -/
theorem chg_fl_of_lo (h : Lo x) : chg (fl x) = chg x + 1 := by
  match x, h with
  | a :: b :: l, h => 
    simp only [Lo] at h; subst h; cases a <;> simp [fl, chg] <;> omega
theorem lo_fl (h : 2 ≤ x.length) : Lo (fl x) ↔ ¬ Lo x := by
  match x, h with
  | a :: b :: l, _ => cases a <;> cases b <;> simp [Lo, fl]

theorem ss_inj (hv : v ≠ []) (hw : w ≠ []) : ss v = ss w ↔ v = w := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hv
  obtain ⟨b, m, rfl⟩ := List.exists_cons_of_ne_nil hw
  simp [ss]
theorem so_inj (hv : v ≠ []) (hw : w ≠ []) : so v = so w ↔ v = w := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hv
  obtain ⟨b, m, rfl⟩ := List.exists_cons_of_ne_nil hw
  simp [so]
theorem oo_inj (hv : v ≠ []) (hw : w ≠ []) : oo v = oo w ↔ v = w := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hv
  obtain ⟨b, m, rfl⟩ := List.exists_cons_of_ne_nil hw
  simp [oo]
theorem os_inj (hv : v ≠ []) (hw : w ≠ []) : os v = os w ↔ v = w := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil hv
  obtain ⟨b, m, rfl⟩ := List.exists_cons_of_ne_nil hw
  simp [os]

/-- The row of a word, as two letters comparing its first two letters with the third. -/
def row : W → Bool × Bool
  | a :: b :: c :: _ => (a == c, b == c)
  | _ => (true, true)
@[simp] theorem row_ss (h : v ≠ []) : row (ss v) = (true, true) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; simp [row, ss]
@[simp] theorem row_so (h : v ≠ []) : row (so v) = (false, true) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; cases a <;> simp [row, so]
@[simp] theorem row_oo (h : v ≠ []) : row (oo v) = (false, false) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; cases a <;> simp [row, oo]
@[simp] theorem row_os (h : v ≠ []) : row (os v) = (true, false) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; cases a <;> simp [row, os]

theorem fl_ss (v : W) : fl (ss v) = so v := by cases v <;> rfl
theorem fl_so (v : W) : fl (so v) = ss v := by cases v <;> simp [fl, so, ss]
theorem fl_oo (v : W) : fl (oo v) = os v := by cases v <;> simp [fl, oo, os]
theorem fl_os (v : W) : fl (os v) = oo v := by cases v <;> rfl
theorem lo_ss (h : v ≠ []) : Lo (ss v) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; simp [Lo, ss]
theorem lo_oo (h : v ≠ []) : Lo (oo v) := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h; simp [Lo, oo]
end rows

theorem finite_T (n k : ℕ) : {x | T n k x}.Finite :=
  (List.finite_length_eq Bool n).subset fun _ h => h.1
end Rows

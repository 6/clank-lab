import ScheduleScore
import WalkBudget

/-! Lower bound the first score, before sorting. Price changes across a
step are averaged over the common initial slope. -/
namespace Traffic.V2.Schedule
open Finset WalkBudget
noncomputable section
variable {g : Grid} {α : Type} (C : Config g α) (b : Stage) (x : Fin g.m → α)

def shift (s : ℝ) (b : Stage) (l : ℕ) : Stage := {b with z := WalkBudget.z s l}

lemma site_tail {j : ℕ} (hj : j < (steps C b x).length) :
    C.D ≤ ((path C b x).site j).val := by
  rw [site_at C b x hj]
  exact ((admitted C b x _).mp (List.getElem_mem hj)).1.1

lemma row_line (l : ℕ) {j : ℕ} (hj : j ≤ (steps C b x).length) :
    (path C (shift g.s b l) x).row j = line C.D g.s ((path C b x).row j) l := by
  induction j with
  | zero =>
    rw [Walk.first, Walk.first]
    funext i
    by_cases hi : i.val < C.D <;> simp [path, Stairs.walk, line, start, shift, hi]
  | succ j ih =>
    rw [Walk.next, Walk.next, ih (by omega)]
    funext i
    change line C.D g.s ((path C b x).row j) l i + Curl.bump ((path C b x).site j) C.τ i =
      line _ _ _ _ _
    by_cases hi : i.val < C.D
    · have ne : i ≠ (path C b x).site j := fun h =>
        (Nat.not_lt.mpr (site_tail C b x hj)) (h ▸ hi)
      simp [line, hi, Curl.bump, ne]
    · simp only [line, hi, ite_false, Pi.add_apply]
      rfl

lemma line_next (hτ : (C.D:ℝ)*g.s = C.τ) (l : ℕ) {j : ℕ}
    (hj : j ≤ (steps C b x).length) :
    (path C (shift g.s b l) x).row (j+1) =
    bump ((path C b x).site j) (C.D*g.s) (line C.D g.s ((path C b x).row j) l) := by
  rw [Walk.next, row_line C b x l hj, hτ]
  rfl

variable (Y : Prices g.m)

lemma pay_step (p : Profile g.m) (i : Fin g.m) (t : ℝ) :
    T Y p (p+Curl.bump i t) + t*Y.price (p+Curl.bump i t) i =
      total Y (p+Curl.bump i t) - total Y p := by
  have eq (q : Profile g.m) : value Y (p+Curl.bump i t) q =
      value Y p q + t*Y.price q i := by
    simp [value, Pi.add_apply, add_mul, sum_add_distrib, Curl.bump, ite_mul]
  rw [T_eq, total, total, eq]
  ring

def charge (j : ℕ) := T Y ((path C b x).row j) ((path C b x).row (j+1))

lemma capital : (∑ j ∈ range (path C b x).count, charge C b x Y j) + paid C b x Y =
    total Y ((path C b x).row (path C b x).count) - total Y ((path C b x).row 0) := by
  rw [paid, ← sum_add_distrib, ← sum_range_sub (fun j => total Y ((path C b x).row j))]
  apply sum_congr rfl
  intro j _
  rw [charge, Walk.next]
  exact pay_step Y _ _ _

variable {Y} {P : ℝ} {Z : ℕ}

theorem charge_bound (r : Regular C) (hτ : (C.D:ℝ)*g.s = C.τ)
    (hZ : (Z:ℝ)*g.s = 1/4) (hz : ∀ l ≤ Z, z g.s l ∈ g.S) (h : Tests g Y)
    (hb : ∀ l ≤ Z, ∀ j ≤ (path C b x).count, Weighted Y P ((path C (shift g.s b l) x).row j))
    {j : ℕ} (hj : j < (path C b x).count) :
    (∑ l ∈ range Z, charge C (shift g.s b l) x Y j) / (Z:ℝ) ≤ 12*P*g.s := by
  have hg (l : ℕ) (hl : l ≤ Z) := (valid C (shift g.s b l) x r (hz l hl)).grid
  simp_rw [charge, line_next C b x hτ _ hj.le, row_line C b x _ hj.le]
  apply site_budget h hZ _ (site_tail C b x hj)
  · intro l hl
    rw [← row_line C b x l hj.le]
    exact hg l hl j hj.le
  · intro l hl
    rw [← line_next C b x hτ l hj.le]
    exact hg l hl.le (j+1) hj
  · intro l hl
    rw [← row_line C b x l hj.le]
    exact hb l hl j hj.le
  · intro l hl
    rw [← line_next C b x hτ l hj.le]
    exact hb l hl.le (j+1) hj

theorem initial_score (r : Regular C) (hτ : (C.D:ℝ)*g.s = C.τ)
    (hZ : (Z:ℝ)*g.s = 1/4) (hz : ∀ l ≤ Z, z g.s l ∈ g.S) (h : Tests g Y)
    (hb : ∀ l ≤ Z, ∀ j ≤ (path C b x).count, Weighted Y P ((path C (shift g.s b l) x).row j)) :
    -2*P - 12*P*g.s*(path C b x).count ≤
      (∑ l ∈ range Z, paid C (shift g.s b l) x Y) / (Z:ℝ) := by
  have hpos : (0:ℝ) < Z := by
    by_contra! hn
    have he : (Z:ℝ) = 0 := le_antisymm hn (Nat.cast_nonneg _)
    rw [he] at hZ
    norm_num at hZ
  let n := (path C b x).count
  let f (l j : ℕ) := charge C (shift g.s b l) x Y j
  have hp : -2*P ≤ (∑ l ∈ range Z, ∑ j ∈ range n, f l j) / (Z:ℝ) +
      (∑ l ∈ range Z, paid C (shift g.s b l) x Y) / (Z:ℝ) := by
    rw [← add_div, ← sum_add_distrib, le_div_iff₀ hpos]
    calc
      _ = ∑ _ ∈ range Z, -2*P := by simp [mul_comm]
      _ ≤ _ := by
        apply sum_le_sum
        intro l hl
        change -2*P ≤ (∑ j ∈ range (path C (shift g.s b l) x).count,
          charge C (shift g.s b l) x Y j) + paid C (shift g.s b l) x Y
        rw [capital]
        have ha := (abs_le.mp (total_bound (hb l (mem_range.mp hl).le 0 (Nat.zero_le _)))).2
        have he := (abs_le.mp (total_bound (hb l (mem_range.mp hl).le
          (path C (shift g.s b l) x).count le_rfl))).1
        linarith
  have hs : (∑ l ∈ range Z, ∑ j ∈ range n, f l j) / (Z:ℝ) ≤ 12*P*g.s*n := by
    rw [sum_comm, div_eq_mul_inv, sum_mul]
    simp_rw [← div_eq_mul_inv]
    calc
      _ ≤ ∑ _ ∈ range n, 12*P*g.s :=
        sum_le_sum (fun _ hj => charge_bound C b x r hτ hZ hz h hb (mem_range.mp hj))
      _ = _ := by simp [mul_comm]
  exact sub_le_iff_le_add'.mpr (hp.trans (add_le_add_left hs _))

#print axioms Traffic.V2.Schedule.initial_score
end
end Traffic.V2.Schedule

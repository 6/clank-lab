import EPattern.Build

/-! Evaluating rows under an assignment. -/

namespace EPattern
open List

/-- Value of a row when the variable `v` is replaced by `σ v`. -/
def ev (σ : V → W) (r : Row) : W := r.flatMap (Sum.elim (fun a => [a]) σ)

variable (σ : V → W)

@[simp] theorem ev_nil : ev σ [] = [] := rfl
theorem ev_append (a b : Row) : ev σ (a ++ b) = ev σ a ++ ev σ b := by simp [ev]
theorem ev_l0 (r : Row) : ev σ (l0 :: r) = 0 :: ev σ r := rfl
theorem ev_l1 (r : Row) : ev σ (l1 :: r) = 1 :: ev σ r := rfl
theorem ev_tk (a b c : ℕ) (r : Row) : ev σ (tk a b c :: r) = σ (a, b, c) ++ ev σ r := rfl
theorem ev_vx (r : Row) : ev σ (vx :: r) = σ (0, 0, 0) ++ ev σ r := rfl
theorem ev_vd (r : Row) : ev σ (vd :: r) = σ (0, 1, 0) ++ ev σ r := rfl
theorem ev_vR (r : Row) : ev σ (vR :: r) = σ (0, 2, 0) ++ ev σ r := rfl
theorem ev_vT (r : Row) : ev σ (vT :: r) = σ (0, 3, 0) ++ ev σ r := rfl
theorem ev_vz (r : Row) : ev σ (vz :: r) = σ (14, 0, 0) ++ ev σ r := rfl
theorem ev_vA (r : Row) : ev σ (vA :: r) = σ (14, 1, 0) ++ ev σ r := rfl
theorem ev_vB (r : Row) : ev σ (vB :: r) = σ (14, 2, 0) ++ ev σ r := rfl
theorem ev_vh (i : ℕ) (r : Row) : ev σ (vh i :: r) = σ (1, i, 0) ++ ev σ r := rfl
theorem ev_vj (i : ℕ) (r : Row) : ev σ (vj i :: r) = σ (1, i, 1) ++ ev σ r := rfl
theorem ev_flatMap {α : Type} (l : List α) (f : α → Row) :
    ev σ (l.flatMap f) = l.flatMap fun a => ev σ (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [flatMap_cons, ev_append, ih]
theorem ev_map_vh (l : List ℕ) : ev σ (l.map vh) = l.flatMap fun i => σ (1, i, 0) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [map_cons, ev_vh, ih, flatMap_cons]
theorem ev_map_vj (l : List ℕ) : ev σ (l.map vj) = l.flatMap fun i => σ (1, i, 1) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [map_cons, ev_vj, ih, flatMap_cons]

theorem ev_congr {σ τ : V → W} {r : Row} (h : ∀ v, Sum.inr v ∈ r → σ v = τ v) :
    ev σ r = ev τ r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    have ih := ih fun v hv => h v (mem_cons_of_mem _ hv)
    cases a with
    | inl a => simpa [ev] using ih
    | inr v =>
      have := h v mem_cons_self
      simp only [ev, flatMap_cons, Sum.elim_inr, this] at ih ⊢
      rw [ih]

theorem ev_expr (i : ℕ) (t : Test) : ev σ (expr i t) =
    (if t.1 then σ (3, i, 0) else []) ++ (t.2.2.flatMap (Sum.elim
      (fun a => if a = 1 then σ (1, i, 0) else σ (1, i, 1))
      (fun k => σ (1, i, 0) ++ σ (2, i, k))) ++ if t.2.1 then σ (3, i, 1) else []) := by
  obtain ⟨a, b, l⟩ := t
  simp only [expr, ev_append, ev_flatMap]
  congr 1
  · cases a <;> simp [ev_tk]
  · congr 1
    · congr 1; funext s
      rcases s with c | k
      · by_cases h : c = 1 <;> simp [expand, h, ev_vh, ev_vj]
      · simp [expand, ev_vh, ev_tk]
    · cases b <;> simp [ev_tk]

/-- `Q` amounts to `P` with an empty value for `z`. -/
theorem ev_delete {τ : V → W} (h : τ (14, 0, 0) = []) (r : Row) :
    ev τ (r.filter fun t => t ≠ vz) = ev τ r := by
  induction r with
  | nil => rfl
  | cons a r ih =>
    by_cases ha : a = vz
    · subst ha; rw [filter_cons_of_neg (by simp), ih, ev_vz, h, nil_append]
    · rw [filter_cons_of_pos (by simp [ha])]
      simp only [ev, flatMap_cons] at ih ⊢; rw [ih]

theorem mem_rows_test {ts : List Test} {i : ℕ} (hi : i < ts.length) {r : Row}
    (hr : r ∈ testRows (i + 1) (ts.getD i (true, true, []))) : r ∈ rows ts := by
  simp only [rows, restRows, mem_append, mem_flatMap, mem_range]
  exact .inr (.inr ⟨i, hi, hr⟩)

end EPattern

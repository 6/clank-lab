import Reduction

/-! Cover all positive differences on an arbitrary eligible set by one
nonnegative cost per cut. The same cuts work for every triple. -/
namespace Traffic.CutCost
noncomputable section
open Finset

variable (E : Finset ℕ) (T : ℕ → ℝ)

def loss (i : ℕ) : ℝ :=
  max 0 (-T i) + ∑ j ∈ E with i < j, max 0 (-(T i - T j))

def remain (i : ℕ) : ℝ := ∑ a ∈ E, if i ≤ a then loss E T a else 0
def adj (i : ℕ) : ℝ := T i + remain E T i

theorem loss_nn (i : ℕ) : 0 ≤ loss E T i :=
  add_nonneg (le_max_left _ _) (sum_nonneg fun _ _ => le_max_left _ _)

theorem adj_nn {i : ℕ} (hi : i ∈ E) : 0 ≤ adj E T i := by
  have h : loss E T i ≤ remain E T i := by
    simpa only [le_refl, ite_true, remain] using
      single_le_sum (f := fun a => if i ≤ a then loss E T a else 0)
        (fun a _ => by split <;> [exact loss_nn _ _ _; exact le_rfl]) hi
  have h' : -T i ≤ loss E T i :=
    (le_max_right _ _).trans (le_add_of_nonneg_right
      (sum_nonneg fun _ _ => le_max_left _ _))
  unfold adj
  linarith only [h'.trans h]

theorem cover {i j : ℕ} (hi : i ∈ E) (hj : j ∈ E) (hij : i < j) :
    max 0 (T i - T j) ≤ adj E T i - adj E T j := by
  have h₁ : -(T i - T j) ≤ loss E T i := by
    exact (le_max_right _ _).trans
      ((single_le_sum (f := fun a => max 0 (-(T i - T a))) (fun _ _ => le_max_left _ _)
        (mem_filter.mpr ⟨hj, hij⟩)).trans (le_add_of_nonneg_left (le_max_left _ _)))
  have h₂ : loss E T i ≤ remain E T i - remain E T j := by
    rw [remain, remain, ← sum_sub_distrib]
    let f (a : ℕ) := (if i ≤ a then loss E T a else 0) - (if j ≤ a then loss E T a else 0)
    have hnn (a : ℕ) (_ : a ∈ E) : 0 ≤ f a := by
      dsimp [f]
      by_cases ha : j ≤ a
      · simp [ha, hij.le.trans ha]
      · simp only [ha, ite_false, sub_zero]
        split <;> [exact loss_nn _ _ _; exact le_rfl]
    simpa only [f, le_refl, ite_true, not_le.mpr hij, ite_false, sub_zero] using
      single_le_sum hnn hi
  unfold adj
  apply max_le <;> linarith only [h₁, h₂, loss_nn E T i]

def candidates (h : ℕ) : Finset ℝ := insert 0 ((E.filter (h ≤ ·)).image (adj E T))

def level (h : ℕ) : ℝ := (candidates E T h).max' ⟨0, mem_insert_self _ _⟩

theorem level_nn (h : ℕ) : 0 ≤ level E T h :=
  le_max' _ _ (mem_insert_self _ _)

theorem level_mono : Antitone (level E T) := by
  intro a b hab
  apply max'_le
  intro y hy
  rcases mem_insert.mp hy with h | h
  · exact h ▸ level_nn E T a
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact le_max' _ _ (mem_insert_of_mem (mem_image.mpr
      ⟨i, mem_filter.mpr ⟨(mem_filter.mp hi).1, hab.trans (mem_filter.mp hi).2⟩, rfl⟩))

theorem at_eligible {i : ℕ} (hi : i ∈ E) : level E T i = adj E T i := by
  apply le_antisymm
  · apply max'_le
    intro y hy
    rcases mem_insert.mp hy with h | h
    · exact h ▸ adj_nn E T hi
    · obtain ⟨j, hj, rfl⟩ := mem_image.mp h
      obtain ⟨hj', hij⟩ := mem_filter.mp hj
      rcases hij.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact sub_nonneg.mp ((le_max_left _ _).trans (cover E T hi hj' hlt))
  · exact le_max' _ _ (mem_insert_of_mem (mem_image.mpr
      ⟨i, mem_filter.mpr ⟨hi, le_rfl⟩, rfl⟩))

def cost (h : ℕ) : ℝ := level E T h - level E T (h+1)

theorem cost_nn (h : ℕ) : 0 ≤ cost E T h :=
  sub_nonneg.mpr (level_mono E T (Nat.le_succ h))

theorem cost_sum {i j : ℕ} (hij : i ≤ j) :
    (∑ h ∈ Ico i j, cost E T h) = level E T i - level E T j := by
  simpa only [cost, neg_sub_neg] using sum_Ico_sub (fun k => -level E T k) hij

theorem cost_pair {i j : ℕ} (hi : i ∈ E) (hj : j ∈ E) (hij : i < j) :
    max 0 (T i - T j) ≤ ∑ h ∈ Ico i j, cost E T h := by
  rw [cost_sum _ _ hij.le, at_eligible _ _ hi, at_eligible _ _ hj]
  exact cover E T hi hj hij

def first : ℝ := if h : E.Nonempty then T (E.min' h) else 0

theorem budget (n : ℕ) :
    (∑ h ∈ range n, cost E T h) ≤ first E T + ∑ i ∈ E, loss E T i := by
  rw [← Nat.Ico_zero_eq_range, cost_sum _ _ (Nat.zero_le _)]
  refine (sub_le_self _ (level_nn E T n)).trans ?_
  by_cases h : E.Nonempty
  · let a := E.min' h
    have ha : a ∈ E := min'_mem _ h
    have eq : candidates E T 0 = candidates E T a := by
      have eq' : E.filter (0 ≤ ·) = E.filter (a ≤ ·) := by
        ext i
        simp only [mem_filter, Nat.zero_le, and_true]
        exact ⟨fun hi => ⟨hi, min'_le _ _ hi⟩, And.left⟩
      rw [candidates, candidates, eq']
    have same : level E T 0 = level E T a := by
      unfold level
      exact (show ∀ (s t : Finset ℝ) (p : s.Nonempty) (q : t.Nonempty),
        s = t → s.max' p = t.max' q from fun _ _ _ _ e => by subst_vars; rfl) _ _ _ _ eq
    rw [same, at_eligible _ _ ha, adj, first, dite_eq_left h]
    apply add_le_add le_rfl
    refine sum_le_sum fun b _ => ?_
    rw [ite_eq_left (min'_le _ _ (by assumption))]
  · have he := not_nonempty_iff_eq_empty.mp h
    subst E
    simp [level, candidates, first]

end
end Traffic.CutCost

#print axioms Traffic.CutCost.cost_nn
#print axioms Traffic.CutCost.cost_pair
#print axioms Traffic.CutCost.budget

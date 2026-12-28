import CutSum

/-! Uniform bounds on ordered triples, independent of any window or density. -/
namespace Traffic.RoughCost
noncomputable section
open Finset CutCost CutSum

private theorem ico_le_const {a n : ℕ} {f : ℕ → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hf : ∀ i ∈ Ico a n, f i ≤ B) :
    ∑ i ∈ Ico a n, f i ≤ (n : ℝ) * B := by
  calc
    _ ≤ ∑ _i ∈ Ico a n, B := sum_le_sum hf
    _ = ((n - a : ℕ) : ℝ) * B := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le n a)) hB

/-- Count each index against the full range. Only ordered triples need a bound. -/
theorem triples_le_const {n : ℕ} {F : Coeff} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ i j k, i < j → j < k → k < n → F i j k ≤ B) :
    triples n F ≤ (n : ℝ)^3 * B := by
  calc
    _ ≤ (n : ℝ) * (n * (n * B)) := by
      unfold triples
      refine ico_le_const (by positivity) fun i _ => ?_
      refine ico_le_const (by positivity) fun j hj => ?_
      exact ico_le_const hB fun k hk =>
        hf i j k (mem_Ico.mp hj).1 (mem_Ico.mp hk).1 (mem_Ico.mp hk).2
    _ = _ := by ring

variable (E : Finset ℕ) (T : ℕ → ℝ) {i j : ℕ}

theorem neg_pair (hi : i ∈ E) (hj : j ∈ E) (hij : i < j) :
    max 0 (-(T i - T j)) ≤ ∑ a ∈ E, loss E T a := by
  have h : max 0 (-(T i - T j)) ≤ loss E T i :=
    (single_le_sum (f := fun a => max 0 (-(T i - T a))) (fun _ _ => le_max_left _ _)
      (mem_filter.mpr ⟨hj, hij⟩)).trans (le_add_of_nonneg_left (le_max_left _ _))
  exact h.trans (single_le_sum (f := loss E T) (fun a _ => loss_nn E T a) hi)

theorem pos_pair (hi : i ∈ E) (hj : j ∈ E) (hij : i < j) :
    max 0 (T i - T j) ≤ first E T + ∑ a ∈ E, loss E T a := by
  refine (cost_pair E T hi hj hij).trans (le_trans ?_ (budget E T j))
  exact sum_le_sum_of_subset_of_nonneg
    (fun _ h => mem_range.mpr (mem_Ico.mp h).2) (fun a _ _ => cost_nn E T a)

theorem abs_pair (hi : i ∈ E) (hj : j ∈ E) (hij : i < j) :
    |T i - T j| ≤ first E T + 2 * ∑ a ∈ E, loss E T a := by
  have hp := pos_pair E T hi hj hij
  have hn := neg_pair E T hi hj hij
  rw [abs_eq_max_neg]
  apply max_le
  · linarith only [(le_max_right _ _).trans hp, (le_max_left _ _).trans hn]
  · linarith only [(le_max_left _ _).trans hp, (le_max_right _ _).trans hn]

/-- Apply one pair bound to both adjacent pairs of every eligible triple. -/
theorem triples_pair_le (n : ℕ) (P : ℕ → ℕ → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hp : ∀ i j, i ∈ E → j ∈ E → i < j → P i j ≤ B) :
    triples n (fun i j k => if i ∈ E ∧ j ∈ E ∧ k ∈ E then P i j + P j k else 0) ≤
      2 * (n : ℝ)^3 * B := by
  rw [mul_comm 2, mul_assoc, two_mul]
  refine triples_le_const (add_nonneg hB hB) fun i j k hij hjk _ => ?_
  split
  · next h => exact add_le_add (hp i j h.1 h.2.1 hij) (hp j k h.2.1 h.2.2 hjk)
  · exact add_nonneg hB hB

theorem neg_triples (n : ℕ) :
    triples n (fun i j k => if i ∈ E ∧ j ∈ E ∧ k ∈ E then
      max 0 (-(T i - T j)) + max 0 (-(T j - T k)) else 0) ≤
      2 * (n : ℝ)^3 * ∑ a ∈ E, loss E T a :=
  triples_pair_le E n (fun i j => max 0 (-(T i - T j)))
    (sum_nonneg fun a _ => loss_nn E T a) (fun _ _ => neg_pair E T)

theorem abs_triples (n : ℕ) :
    triples n (fun i j k => if i ∈ E ∧ j ∈ E ∧ k ∈ E then
      |T i - T j| + |T j - T k| else 0) ≤
      2 * (n : ℝ)^3 * (first E T + 2 * ∑ a ∈ E, loss E T a) := by
  have h : 0 ≤ first E T + ∑ a ∈ E, loss E T a :=
    (sum_nonneg fun a _ => cost_nn E T a).trans (budget E T 0)
  refine triples_pair_le E n (fun i j => |T i - T j|) ?_ (fun _ _ => abs_pair E T)
  rw [two_mul, ← add_assoc]
  exact add_nonneg h (sum_nonneg fun a _ => loss_nn E T a)

end
end Traffic.RoughCost

#print axioms Traffic.RoughCost.triples_le_const
#print axioms Traffic.RoughCost.neg_pair
#print axioms Traffic.RoughCost.pos_pair
#print axioms Traffic.RoughCost.abs_pair
#print axioms Traffic.RoughCost.triples_pair_le
#print axioms Traffic.RoughCost.neg_triples
#print axioms Traffic.RoughCost.abs_triples

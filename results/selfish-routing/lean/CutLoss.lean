import CutCost
import Flags

/-! Average cut losses over a random eligible set, without independence assumptions. -/
namespace Traffic.V2.CutLoss
open Finset

variable {X : Type} (P : Law X) {n : ℕ} (E : X → Finset ℕ)

/-- Extend each sample's sum by zero and exchange the fixed sum with the average. -/
private lemma avg_sum_le (hE : ∀ x, E x ⊆ range n) (B : X → Prop)
    (f : X → ℕ → ℝ) {c : ℝ}
    (h : ∀ i, i < n → P.avg (fun x => Law.flag (B x ∧ i ∈ E x) * f x i) ≤ c) :
    P.avg (fun x => Law.flag (B x) * ∑ i ∈ E x, f x i) ≤ (n : ℝ) * c := by
  let g (i : ℕ) (x : X) := Law.flag (B x ∧ i ∈ E x) * f x i
  calc
    _ ≤ P.avg (fun x => ∑ i ∈ range n, g i x) := by
      apply P.mono
      intro x _
      rw [mul_sum, ← sum_subset (hE x) (f := fun i => g i x)
        (fun i _ hi => by simp [g, hi])]
      exact sum_le_sum fun i hi => by simp [g, hi]
    _ = ∑ i ∈ range n, P.avg (g i) := P.linear _ g
    _ ≤ ∑ _i ∈ range n, c := sum_le_sum fun i hi => h i (mem_range.mp hi)
    _ = _ := by simp

/-- A bound per eligible index and per increasing pair controls the full loss. -/
theorem bound (T : X → ℕ → ℝ) (B : X → Prop) {e : ℝ} (he : 0 ≤ e)
    (hE : ∀ x, E x ⊆ range n)
    (hs : ∀ i, i < n →
      P.avg (fun x => Law.flag (B x ∧ i ∈ E x) * max 0 (-T x i)) ≤ e)
    (hp : ∀ i j, i < j → j < n →
      P.avg (fun x => Law.flag (B x ∧ i ∈ E x ∧ j ∈ E x) *
        max 0 (-(T x i - T x j))) ≤ e) :
    P.avg (fun x => Law.flag (B x) * ∑ i ∈ E x, CutCost.loss (E x) (T x) i) ≤
      ((n : ℝ) + n ^ 2) * e := by
  rw [show ((n : ℝ) + n ^ 2) * e = (n : ℝ) * (e + n * e) by ring]
  apply avg_sum_le P E hE B (fun x i => CutCost.loss (E x) (T x) i)
  intro i hi
  simp only [CutCost.loss, sum_filter, mul_add]
  rw [P.add]
  refine add_le_add (hs i hi) ?_
  apply avg_sum_le P E hE (fun x => B x ∧ i ∈ E x)
    (fun x j => if i < j then max 0 (-(T x i - T x j)) else 0)
  intro j hj
  by_cases hij : i < j
  · simpa only [hij, ite_true, and_assoc] using hp i j hij hj
  · simpa [hij] using he

end Traffic.V2.CutLoss

#print axioms Traffic.V2.CutLoss.bound

import Bill

/-! Sites in one clock interval, numbered from zero. The two open gaps
prevent the choice probabilities from seeing the sites being resampled. -/
namespace Traffic.V2.LevelWeights.Params
noncomputable section
open Finset CutProd CutSum

variable (s : Params) (x : ℕ → ℕ)

def gap (i j k : ℕ) :=
  Q (s.r ∘ x) (i+1) j * Q (s.r ∘ x) (j+1) k

theorem gap_bounds (i j k : ℕ) : 0 ≤ s.gap x i j k ∧ s.gap x i j k ≤ 1 := by
  have h (a b : ℕ) : 0 ≤ Q (s.r ∘ x) a b ∧ Q (s.r ∘ x) a b ≤ 1 :=
    ⟨Q_nonneg (fun p _ => s.r_unit (x p)) (le_refl b),
     Q_le_one (fun p _ => s.r_unit (x p)) (le_refl b)⟩
  exact ⟨mul_nonneg (h _ _).1 (h _ _).1, (mul_le_of_le_one_left (h (j+1) k).1 (h (i+1) j).2).trans (h _ _).2⟩

theorem gap_congr {y : ℕ → ℕ} {i j k : ℕ} (hij : i < j) (hjk : j < k)
    (h : ∀ a, i < a → a < k → a ≠ j → x a = y a) :
    s.gap x i j k = s.gap y i j k := by
  unfold gap Q
  congr 1 <;> apply prod_congr rfl <;> intro a ha <;>
    obtain ⟨h₁,h₂⟩ := mem_Ico.mp ha <;>
    simp only [Function.comp_apply, h a (by omega) (by omega) (by omega)]

open scoped Classical in
def eligible (n : ℕ) := (range n).filter (fun l => s.Paid (x l))

@[simp] theorem mem_eligible {a n : ℕ} :
    a ∈ s.eligible x n ↔ a < n ∧ s.Paid (x a) := by
  simp [eligible]

def cost (light : Prop) (T : ℕ → ℝ) (i j k : ℕ) :=
  s.gap x i j k * s.bill light (x i) (x j) (x k) (T i - T j) (T j - T k)

theorem cost_nn (light : Prop) (T : ℕ → ℝ) (i j k : ℕ) : 0 ≤ s.cost x light T i j k :=
  mul_nonneg (s.gap_bounds x i j k).1 (s.bill_nn ..)

variable {i j k n : ℕ} (T : ℕ → ℝ)

theorem light_bound (hi : i < n) (hj : j < n) (hk : k < n) :
    s.cost x True T i j k ≤
      (if i ∈ s.eligible x n ∧ j ∈ s.eligible x n ∧ k ∈ s.eligible x n then
        outerR (s.r ∘ x) s.M s.O i j k * max 0 (T i - T j) +
        outerL (s.r ∘ x) s.M s.O i j k * max 0 (T j - T k) else 0) +
      s.C * (if i ∈ s.eligible x n ∧ j ∈ s.eligible x n ∧ k ∈ s.eligible x n then
        max 0 (-(T i - T j)) + max 0 (-(T j - T k)) else 0) := by
  classical
  by_cases h : s.Paid (x i) ∧ s.Paid (x j) ∧ s.Paid (x k)
  · simp only [mem_eligible, hi, hj, hk, true_and, h, cost, bill, ite_true]
    have h₁ := mul_le_of_le_one_left (mul_nonneg s.C_nn (add_nonneg
      (le_max_left 0 (-(T i - T j))) (le_max_left 0 (-(T j - T k))))) (s.gap_bounds x i j k).2
    rw [mul_add]
    refine add_le_add (le_of_eq ?_) h₁
    unfold gap outerL outerR
    simp only [Function.comp_apply]
    ring
  · simp [cost, bill, hi, hj, hk, h]

theorem heavy_bound (hi : i < n) (hj : j < n) (hk : k < n) :
    s.cost x False T i j k ≤
      s.C * (if i ∈ s.eligible x n ∧ j ∈ s.eligible x n ∧ k ∈ s.eligible x n then
        |T i - T j| + |T j - T k| else 0) := by
  classical
  by_cases h : s.Paid (x i) ∧ s.Paid (x j) ∧ s.Paid (x k)
  · simp only [mem_eligible, hi, hj, hk, true_and, h, cost, bill, ite_false]
    exact mul_le_of_le_one_left
      (mul_nonneg s.C_nn (add_nonneg (abs_nonneg _) (abs_nonneg _))) (s.gap_bounds x i j k).2
  · simp [cost, bill, hi, hj, hk, h]

end
end Traffic.V2.LevelWeights.Params

#print axioms Traffic.V2.LevelWeights.Params.gap_congr
#print axioms Traffic.V2.LevelWeights.Params.light_bound
#print axioms Traffic.V2.LevelWeights.Params.heavy_bound

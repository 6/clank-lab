import CutCost
import CutProd

/-! Count all triples against one variation budget. A cut at h
separates positions strictly below h from those at least h. -/
namespace Traffic.CutSum
noncomputable section
open Finset CutCost CutProd

abbrev Coeff := ℕ → ℕ → ℕ → ℝ

def triples (n : ℕ) (F : Coeff) : ℝ :=
  ∑ i ∈ Ico 0 n, ∑ j ∈ Ico (i+1) n, ∑ q ∈ Ico (j+1) n, F i j q

def right (n h : ℕ) (F : Coeff) : ℝ :=
  ∑ i ∈ Ico 0 h, ∑ j ∈ Ico h n, ∑ q ∈ Ico (j+1) n, F i j q

def left (n h : ℕ) (F : Coeff) : ℝ :=
  ∑ i ∈ Ico 0 h, ∑ j ∈ Ico (i+1) h, ∑ q ∈ Ico h n, F i j q

variable {n h i j : ℕ} (F G : Coeff)

theorem le_triples (h : ∀ a b c : ℕ, a < b → b < c → c < n → F a b c ≤ G a b c) :
    triples n F ≤ triples n G := by
  refine sum_le_sum fun a _ => sum_le_sum fun b hb => sum_le_sum fun c hc => ?_
  exact h a b c (mem_Ico.mp hb).1 (mem_Ico.mp hc).1 (mem_Ico.mp hc).2

theorem take_before {a : ℕ} (f : ℕ → ℝ) (hh : h ≤ n) :
    (∑ k ∈ Ico a n, if k < h then f k else 0) = ∑ k ∈ Ico a h, f k := by
  rw [← sum_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_Ico]
  omega

theorem take_after {a : ℕ} (f : ℕ → ℝ) (ha : a ≤ h) :
    (∑ k ∈ Ico a n, if h ≤ k then f k else 0) = ∑ k ∈ Ico h n, f k := by
  rw [← sum_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_Ico]
  omega

theorem at_right (hh : h ≤ n) :
    triples n (fun a b c => if a < h ∧ h ≤ b then F a b c else 0) = right n h F := by
  unfold triples right
  rw [← take_before _ hh]
  apply sum_congr rfl
  intro a _
  by_cases ha : a < h
  · rw [ite_eq_left ha, ← take_after _ (Nat.succ_le_of_lt ha)]
    apply sum_congr rfl
    intro b _
    by_cases hb : h ≤ b <;> simp [ha, hb]
  · simp [ha]

theorem at_left (hh : h ≤ n) :
    triples n (fun a b c => if b < h ∧ h ≤ c then F a b c else 0) = left n h F := by
  unfold triples left
  rw [← take_before _ hh]
  apply sum_congr rfl
  intro a _
  by_cases ha : a < h
  · rw [ite_eq_left ha, ← take_before _ hh]
    apply sum_congr rfl
    intro b _
    by_cases hb : b < h
    · simp only [hb, true_and, ite_true]
      exact take_after _ (Nat.succ_le_of_lt hb)
    · simp [hb]
  · rw [ite_eq_right ha]
    apply sum_eq_zero
    intro b hb
    have h' : ¬ b < h := not_lt.mpr ((not_lt.mp ha).trans
      (Nat.le_of_lt (mem_Ico.mp hb).1))
    simp [h']

theorem split (x : ℕ → ℝ) (hj : j ≤ n) (a : ℝ) :
    a * (∑ l ∈ Ico i j, x l) =
      ∑ l ∈ range n, (if i < l+1 ∧ l+1 ≤ j then a else 0) * x l := by
  simp only [ite_mul, zero_mul]
  rw [mul_sum, ← sum_filter]
  congr 1
  ext l
  simp only [mem_filter, mem_range, mem_Ico]
  omega

theorem all_cuts (x : ℕ → ℝ) :
    triples n (fun a b c => F a b c * (∑ l ∈ Ico a b, x l) +
      G a b c * (∑ l ∈ Ico b c, x l)) =
    ∑ l ∈ range n, (right n (l+1) F + left n (l+1) G) * x l := by
  let H (a b c l : ℕ) := (if a < l+1 ∧ l+1 ≤ b then F a b c else 0) * x l +
    (if b < l+1 ∧ l+1 ≤ c then G a b c else 0) * x l
  calc
    _ = triples n (fun a b c => ∑ l ∈ range n, H a b c l) := by
      refine sum_congr rfl fun a _ => sum_congr rfl fun b hb => sum_congr rfl fun c hc => ?_
      dsimp only [H]
      rw [split x (mem_Ico.mp hb).2.le, split x (mem_Ico.mp hc).2.le, ← sum_add_distrib]
    _ = ∑ l ∈ range n, triples n (fun a b c => H a b c l) := by
      unfold triples
      simp_rw [sum_comm (t := range n)]
    _ = _ := by
      apply sum_congr rfl
      intro l hl
      have hh : l+1 ≤ n := mem_range.mp hl
      rw [← at_right _ hh, ← at_left _ hh]
      simp only [H, triples, sum_add_distrib, sum_mul, add_mul]

variable {B M O : ℝ} {w : ℕ} {R : ℕ → ℝ}

/-- A common budget for both terms. Positive coefficients can require
eligibility of just the two sites whose payments are compared. -/
theorem pay (E : Finset ℕ) (T : ℕ → ℝ) (hB : 0 ≤ B)
    (hr : ∀ a b c, a < b → b < c → c < n →
      0 ≤ F a b c ∧ (0 < F a b c → a ∈ E ∧ b ∈ E))
    (hl : ∀ a b c, a < b → b < c → c < n →
      0 ≤ G a b c ∧ (0 < G a b c → b ∈ E ∧ c ∈ E))
    (hh : ∀ k ≤ n, right n k F + left n k G ≤ B) :
    triples n (fun a b c => F a b c * max 0 (T a - T b) +
      G a b c * max 0 (T b - T c)) ≤
    B * (first E T + ∑ i ∈ E, loss E T i) := by
  have step {i j : ℕ} {v : ℝ} (hij : i < j) (hv : 0 ≤ v ∧ (0 < v → i ∈ E ∧ j ∈ E)) :
      v * max 0 (T i - T j) ≤ v * (∑ l ∈ Ico i j, cost E T l) := by
    rcases hv.1.eq_or_lt with h | h
    · simp [← h]
    exact mul_le_mul_of_nonneg_left (cost_pair E T (hv.2 h).1 (hv.2 h).2 hij) hv.1
  calc
    _ ≤ triples n (fun a b c => F a b c * (∑ l ∈ Ico a b, cost E T l) +
        G a b c * (∑ l ∈ Ico b c, cost E T l)) :=
      le_triples _ _ fun a b c hab hbc hc => add_le_add
        (step hab (hr a b c hab hbc hc)) (step hbc (hl a b c hab hbc hc))
    _ ≤ B * ∑ l ∈ range n, cost E T l := by
      rw [all_cuts, mul_sum]
      exact sum_le_sum fun l h => mul_le_mul_of_nonneg_right (hh (l+1) (mem_range.mp h))
        (cost_nn E T l)
    _ ≤ _ := mul_le_mul_of_nonneg_left (budget E T n) hB

/-- Maximum positive coefficients after removing the density factors.
M also pays for the steep negative derivative at the middle site. -/
def outerR (R : ℕ → ℝ) (M O : ℝ) (i j q : ℕ) : ℝ :=
  (M * R q + O) * R i * R j * Q R (i+1) j * Q R (j+1) q

def outerL (R : ℕ → ℝ) (M O : ℝ) (i j q : ℕ) : ℝ :=
  (M * R i + O) * R j * R q * Q R (i+1) j * Q R (j+1) q

theorem coefficients (hR : ∀ a < n, 0 ≤ R a ∧ R a ≤ 1) (hw : 0 < w)
    (win : ∀ a, a + w ≤ n → Q R a (a+w) ≤ 1 / 2)
    (hm : 0 ≤ M) (ho : 0 ≤ O)
    (hr : ∀ a b c, a < b → b < c → c < n → F a b c ≤ outerR R M O a b c)
    (hl : ∀ a b c, a < b → b < c → c < n → G a b c ≤ outerL R M O a b c)
    (hh : h ≤ n) :
    right n h F + left n h G ≤ 2 * M + 4 * O * w := by
  have h₁ : right n h F ≤ M * 1 + O * (2 * w) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (middle_right hR hh) hm)
      (mul_le_mul_of_nonneg_left (shorter_right hR hw win hh) ho))
    simp only [right, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun a ha => sum_le_sum fun b hb => sum_le_sum fun c hc => ?_
    have hah : a < h := (mem_Ico.mp ha).2
    have hhb : h ≤ b := (mem_Ico.mp hb).1
    refine (hr a b c (hah.trans_le hhb) (mem_Ico.mp hc).1 (mem_Ico.mp hc).2).trans ?_
    rw [outerR, ← Q_mul R (Nat.succ_le_of_lt hah) hhb]
    exact le_of_eq (by ring)
  have h₂ : left n h G ≤ M * 1 + O * (2 * w) := by
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left (middle_left hR hh) hm)
      (mul_le_mul_of_nonneg_left (shorter_left hR hw win hh) ho))
    simp only [left, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun a _ => sum_le_sum fun b hb => sum_le_sum fun c hc => ?_
    have hbh : b < h := (mem_Ico.mp hb).2
    have hhc : h ≤ c := (mem_Ico.mp hc).1
    refine (hl a b c (mem_Ico.mp hb).1 (hbh.trans_le hhc) (mem_Ico.mp hc).2).trans ?_
    rw [outerL, ← Q_mul R (Nat.succ_le_of_lt hbh) hhc]
    exact le_of_eq (by ring)
  linarith only [h₁, h₂]

end
end Traffic.CutSum

#print axioms Traffic.CutSum.all_cuts
#print axioms Traffic.CutSum.pay
#print axioms Traffic.CutSum.coefficients

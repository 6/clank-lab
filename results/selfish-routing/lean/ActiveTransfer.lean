import Transfer

/-! Charge transfer with a cost only at decreases of the weight. -/
namespace Traffic.V2.Transfer.Sheet
noncomputable section
open Finset

variable {g : Grid} (S : Sheet g) {P : Profile g.m → Profile g.m}

/-- A drop at b charges the forward increments on the next row. -/
def dropCost (P : Profile g.m → Profile g.m) (w : ℕ → ℝ) :=
  ∑ b ∈ range S.V, max (w b - w (b+1)) 0 *
    ∑ a ∈ range S.L, S.forward P a (b+1)

theorem replace_drop (hp : Charges g P) {w : ℕ → ℝ}
    (h₀ : 0 ≤ w 0) (hn : w S.V = 0) {a : ℕ} (ha : a ≤ S.L) :
    S.charge P w S.L ≤ S.charge P w a + S.dropCost P w := by
  let G b := S.J P S.L b - S.J P a b
  have ht := sum_range_sub (fun b => w b * G b) S.V
  rw [hn, zero_mul, zero_sub] at ht
  apply sub_le_iff_le_add'.mp
  rw [charge, charge, ← sum_sub_distrib]
  calc
    _ = ∑ b ∈ range S.V, ((w b - w (b+1)) * G (b+1) +
          (w (b+1) * G (b+1) - w b * G b)) := by
      apply sum_congr rfl
      intro b _
      dsimp [G]
      ring
    _ ≤ ∑ b ∈ range S.V, (w b - w (b+1)) * G (b+1) := by
      rw [sum_add_distrib, ht]
      exact add_le_of_nonpos_right
        (neg_nonpos.mpr (mul_nonneg h₀ (S.gap hp ha (Nat.zero_le _)).1))
    _ ≤ _ := by
      unfold dropCost
      apply sum_le_sum
      intro b hb
      have h := S.gap hp ha (show b+1 ≤ S.V from mem_range.mp hb)
      exact mul_le_mul (le_max_left _ _) h.2 h.1 (le_max_right _ _)

/-- No uniform upper bound on the drops is required. -/
theorem transfer_drop (hp : Charges g P) {w : ℕ → ℝ}
    (hw : ∀ b ≤ S.V, 0 ≤ w b) (hn : w S.V = 0) {N : ℕ} (hN : N ≤ S.L) :
    S.H N * (S.charge P w S.L - S.dropCost P w) ≤
      ∑ b ∈ range S.V, S.τ * (w b / S.q b) * S.boundary P N b := by
  refine le_trans ?_ (S.average hp (fun b hb => hw b hb.le) hN)
  rw [H, sum_mul]
  apply sum_le_sum
  intro a ha
  have hi := (mem_range.mp ha).trans_le hN
  apply mul_le_mul_of_nonneg_left _ (div_nonneg S.ht.le (S.p_pos hi).le)
  exact sub_le_iff_le_add.mpr (S.replace_drop hp (hw 0 (Nat.zero_le _)) hn hi.le)

/-- With a uniform cap K, only rows at strict decreases contribute. -/
theorem transfer_active (hp : Charges g P) {w : ℕ → ℝ} {K : ℝ}
    (hk : 0 ≤ K) (hw : ∀ b ≤ S.V, 0 ≤ w b) (hn : w S.V = 0)
    (hd : ∀ b < S.V, w b - w (b+1) ≤ K) {N : ℕ} (hN : N ≤ S.L) :
    S.H N * (S.charge P w S.L - K * (∑ b ∈ range S.V, ∑ a ∈ range S.L,
      if w b > w (b+1) then S.forward P a (b+1) else 0)) ≤
      ∑ b ∈ range S.V, S.τ * (w b / S.q b) * S.boundary P N b := by
  refine le_trans ?_ (S.transfer_drop hp hw hn hN)
  have hH : 0 ≤ S.H N := sum_nonneg fun _ ha =>
    div_nonneg S.ht.le (S.p_pos ((mem_range.mp ha).trans_le hN)).le
  apply mul_le_mul_of_nonneg_left _ hH
  apply sub_le_sub_left
  rw [dropCost, mul_sum]
  apply sum_le_sum
  intro b hb
  by_cases h : w b > w (b+1)
  · simp only [ite_eq_left h]
    exact mul_le_mul_of_nonneg_right (max_le (hd b (mem_range.mp hb)) hk)
      (sum_nonneg fun _ ha => S.signs hp (mem_range.mp ha) (mem_range.mp hb))
  · have hz : w b - w (b+1) ≤ 0 := sub_nonpos.mpr (le_of_not_gt h)
    simp only [ite_eq_right h, sum_const_zero, max_eq_right hz, zero_mul, mul_zero, le_refl]

/-- Increase the coefficient only on the nonnegative cross terms.
The signed difference of I keeps the exact coefficient. -/
theorem boundary_post (hp : Charges g P) {N : ℕ} (hN : N ≤ S.L)
    {b : ℕ} (hb : b < S.V) (hq : S.τ ≤ S.q b)
    {w d : ℝ} (hw : w = (S.q b + S.τ) * d) (hd : 0 ≤ d) :
    S.τ * (w / S.q b) * S.boundary P N b ≤
      S.τ * (w / S.q b) * (S.I P N b - S.I P 0 b) +
      2 * (S.τ * d) * ∑ a ∈ range N, S.cross P a b := by
  rw [boundary, mul_add, hw]
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_right (S.factor hb hq hd)
  apply sum_nonneg
  intro a ha
  have hi := (mem_range.mp ha).trans_le hN
  exact add_nonneg (mul_nonneg (div_nonneg (S.q_pos hb.le).le (S.p_pos hi).le)
    (S.signs hp hi hb.le)) (S.rev_sign hp hi.le hb)

/-- Use the post-step weights throughout the charge and drop cost.
The endpoint w V is specified separately from the charged rows. -/
theorem transfer_post (hp : Charges g P) {w d : ℕ → ℝ}
    (hw : ∀ b < S.V, w b = (S.q b + S.τ) * d b) (hn : w S.V = 0)
    (hd : ∀ b < S.V, 0 ≤ d b) (hq : ∀ b < S.V, S.τ ≤ S.q b)
    {N : ℕ} (hN : N ≤ S.L) :
    S.H N * (S.charge P w S.L - S.dropCost P w) ≤
      ∑ b ∈ range S.V, (S.τ * (w b / S.q b) * (S.I P N b - S.I P 0 b) +
        2 * (S.τ * d b) * ∑ a ∈ range N, S.cross P a b) := by
  have hw₀ : ∀ b ≤ S.V, 0 ≤ w b := by
    intro b hb
    rcases hb.eq_or_lt with rfl | h
    · exact hn.ge
    rw [hw b h]
    exact mul_nonneg (add_nonneg (S.q_pos hb).le S.ht.le) (hd b h)
  refine (S.transfer_drop hp hw₀ hn hN).trans ?_
  apply sum_le_sum
  intro b hb
  have h := mem_range.mp hb
  exact S.boundary_post hp hN h (hq b h) (hw b h) (hd b h)

end
end Traffic.V2.Transfer.Sheet

#print axioms Traffic.V2.Transfer.Sheet.replace_drop
#print axioms Traffic.V2.Transfer.Sheet.transfer_drop
#print axioms Traffic.V2.Transfer.Sheet.transfer_active
#print axioms Traffic.V2.Transfer.Sheet.boundary_post
#print axioms Traffic.V2.Transfer.Sheet.transfer_post

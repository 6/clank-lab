import Curl
import WalkBudget

/-! Variation charges for the ordered singles. Along a line in direction i,
the weighted sum on the strict suffix is increasing. Adding the price at i
with any fixed weight ξ below the varying slopes keeps it increasing. -/
namespace Traffic.Line
noncomputable section
open Finset Curl

variable {m : ℕ} {g : Grid} {Y : Prices g.m} {p : Profile g.m}
    {i j : Fin g.m} {τ ξ P : ℝ}

def tail (Z : Prices m) (a : Fin m) (x : Profile m) : ℝ :=
  ∑ b, if a < b then x b * Z.price x b else 0

def pot (Z : Prices m) (a : Fin m) (w : ℝ) (x : Profile m) : ℝ :=
  w * Z.price x a + tail Z a x

def single (Z : Prices m) (a : Fin m) (w : ℝ) (x : Profile m) : ℝ :=
  -(w * Z.price x a)

/-- These bounds are needed only at the endpoints of the line. -/
theorem endpoints (hb : WalkBudget.Weighted Y P p) (hw : 0 ≤ ξ) (hi : ξ ≤ p i) :
    |pot Y i ξ p| ≤ P ∧ |single Y i ξ p| ≤ P := by
  have h : |ξ * Y.price p i| + |tail Y i p| ≤ P := by
    have he : |ξ * Y.price p i| = ∑ b, |bump i ξ b * Y.price p b| := by
      rw [sum_eq_single i]
      · simp [bump]
      · intro b _ hb'
        simp [bump, hb']
      · simp
    rw [he]
    refine (add_le_add le_rfl (abs_sum_le_sum_abs _ _)).trans ?_
    rw [← sum_add_distrib]
    refine le_trans (sum_le_sum ?_) hb
    intro b _
    by_cases hbi : b = i
    · subst b
      simp only [bump, ite_true, lt_self_iff_false, ite_false, abs_zero,
        add_zero, abs_mul, abs_of_nonneg hw, abs_of_nonneg (hw.trans hi)]
      exact mul_le_mul_of_nonneg_right hi (abs_nonneg _)
    · by_cases hlt : i < b <;> simp [bump, hbi, hlt]
      positivity
  exact ⟨(abs_add_le _ _).trans h, by
    rw [single, abs_neg]
    exact (le_add_of_nonneg_right (abs_nonneg _)).trans h⟩

theorem pay_full (ht : Tests g Y) {x q : Profile g.m} (hx : g.has x) (hq : g.has q)
    (hs : ∀ k, stamp x k ≤ stamp q k) : 0 ≤ pay Y x q q := by
  have hh := WalkBudget.full_service ht hx hq hs
  simpa only [pay, mul_sub, sum_sub_distrib, WalkBudget.total, WalkBudget.value] using
    sub_nonneg.mpr (show WalkBudget.value Y q x ≤ WalkBudget.total Y q from hh)

theorem stamp_raise (x : Profile m) (a : Fin m) (ht : 0 ≤ τ) (k : ℕ) :
    stamp x k ≤ stamp (x + bump a τ) k := by
  rw [stamp_bump]
  apply le_add_of_nonneg_right
  split
  · exact div_nonneg ht (Nat.cast_nonneg _)
  · exact le_rfl

theorem stamp_move (x : Profile m) {a b : Fin m} (hab : a < b)
    (ht : 0 ≤ τ) (k : ℕ) :
    stamp (x + bump b τ) k ≤ stamp (x + bump a τ) k := by
  rw [stamp_bump, stamp_bump]
  apply add_le_add_right
  by_cases h : b.val < k
  · simp [h, Nat.lt_trans hab h]
  · rw [ite_eq_right h]
    split
    · exact div_nonneg ht (Nat.cast_nonneg _)
    · exact le_rfl

theorem tail_steps (ht : Tests g Y) (hp : g.has p) (hi : g.has (p + bump i τ))
    (hs : 0 ≤ τ) :
    0 ≤ delta i τ (tail Y i) p ∧
    0 ≤ (p i + τ) * (Y.price (p + bump i τ) i - Y.price p i) +
      delta i τ (tail Y i) p := by
  have hpay := pay_full ht hp hi (stamp_raise p i hs)
  have ht' : delta i τ (tail Y i) p =
      ∑ b, if i < b then p b * (Y.price (p + bump i τ) b - Y.price p b) else 0 := by
    unfold delta tail
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : i < b
    · simp [hb, bump, hb.ne.symm, mul_sub]
    · simp [hb]
  rw [ht']
  constructor
  · apply sum_nonneg
    intro b _
    split
    · rename_i h
      exact mul_nonneg (g.pos.le.trans (g.least _ (hp b)))
        (sub_nonneg.mpr (forward_tie ht hp hi hs h))
    · exact le_rfl
  · rw [← pay_bump, pay, ← sum_add_distrib]
    refine hpay.trans (sum_le_sum fun b _ => ?_)
    by_cases h : b = i
    · subst b
      simp [bump]
    · rcases lt_or_gt_of_ne h with h' | h'
      · have hn := mul_nonpos_of_nonneg_of_nonpos
          (g.pos.le.trans (g.least _ (hi b)))
          (sub_nonpos.mpr (reverse_tie ht hp hi hs h'))
        simpa only [bump, h, not_lt.mpr h'.le, ite_false, zero_mul, zero_add] using hn
      · simp [bump, h, h']

theorem monotone_pot (ht : Tests g Y) (hp : g.has p) (hi : g.has (p + bump i τ))
    (hs : 0 ≤ τ) (hw : 0 ≤ ξ) (hl : ξ ≤ p i) :
    0 ≤ delta i τ (pot Y i ξ) p ∧
    ξ * (Y.price (p + bump i τ) i - Y.price p i) ≤ delta i τ (pot Y i ξ) p := by
  obtain ⟨hd, hf⟩ := tail_steps ht hp hi hs
  have he : delta i τ (pot Y i ξ) p =
      ξ * (Y.price (p + bump i τ) i - Y.price p i) + delta i τ (tail Y i) p := by
    unfold delta pot
    ring
  rw [he]
  refine ⟨?_, le_add_of_nonneg_right hd⟩
  rcases le_total (Y.price p i) (Y.price (p + bump i τ) i) with h | h
  · exact add_nonneg (mul_nonneg hw (sub_nonneg.mpr h)) hd
  · exact hf.trans (add_le_add
      (mul_le_mul_of_nonpos_right (hl.trans (le_add_of_nonneg_right hs)) (sub_nonpos.mpr h))
      le_rfl)

theorem monotone_single (ht : Tests g Y) (hp : g.has p) (hj : g.has (p + bump j τ))
    (hs : 0 ≤ τ) (hw : 0 ≤ ξ) (hij : i < j) :
    0 ≤ delta j τ (single Y i ξ) p := by
  apply sub_nonneg.mpr
  exact neg_le_neg (mul_le_mul_of_nonneg_left (reverse_tie ht hp hj hs hij) hw)

theorem last_loss (ht : Tests g Y) (hp : g.has p) (hi : g.has (p + bump i τ))
    (hs : 0 ≤ τ) (hw : 0 ≤ ξ) (hl : ξ ≤ p i) :
    ξ * max 0 (-T Y p i τ) ≤ τ * delta i τ (pot Y i ξ) p := by
  obtain ⟨hd, he⟩ := monotone_pot ht hp hi hs hw hl
  have hf := pay_full ht hp hi (stamp_raise p i hs)
  rw [pay_raise] at hf
  change 0 ≤ T Y p i τ + _ at hf
  rcases le_total 0 (-T Y p i τ) with h | h
  · rw [max_eq_right h]
    have ha : -T Y p i τ ≤ τ * (Y.price (p + bump i τ) i - Y.price p i) := by
      linarith only [hf]
    refine (mul_le_mul_of_nonneg_left ha hw).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left he hs
  · rw [max_eq_left h, mul_zero]
    exact mul_nonneg hs hd

theorem pair_loss (ht : Tests g Y) (hp : g.has p) (hi : g.has (p + bump i τ))
    (hj : g.has (p + bump j τ)) (hs : 0 ≤ τ) (hw : 0 ≤ ξ) (hl : ξ ≤ p i)
    (hij : i < j) :
    ξ * max 0 (-A Y p i j τ) ≤
      τ * (delta i τ (pot Y i ξ) p + delta j τ (single Y i ξ) p) := by
  obtain ⟨hd, he⟩ := monotone_pot ht hp hi hs hw hl
  have hu := monotone_single ht hp hj hs hw hij
  have hf := pay_full ht hj hi (stamp_move p hij hs)
  rw [pay_raise] at hf
  have hc := pay_chain Y p (p + bump j τ) (p + bump i τ) p
  have ha : -A Y p i j τ ≤ τ * (Y.price (p + bump i τ) i - Y.price (p + bump j τ) i) := by
    unfold A T
    linarith only [hc, hf]
  rcases le_total 0 (-A Y p i j τ) with h | h
  · rw [max_eq_right h]
    refine (mul_le_mul_of_nonneg_left ha hw).trans ?_
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hs
    simp only [delta, single] at he ⊢
    linarith only [he]
  · rw [max_eq_left h, mul_zero]
    exact mul_nonneg hs (add_nonneg hd hu)

/-- Only the two endpoints need a price budget. The weight can contain
any additional cutoff or conditioning loss. -/
theorem weighted_line {f : Profile m → ℝ} {a : Fin m} {C : ℝ}
    {n : ℕ} {x : ℕ → Profile m} {w : ℕ → ℝ} (hs : 0 ≤ τ) (hc : 0 ≤ C)
    (h₀ : |f (x 0)| ≤ P) (h₁ : |f (x n)| ≤ P)
    (hx : ∀ k < n, x (k+1) = x k + bump a τ)
    (hm : ∀ k < n, 0 ≤ delta a τ f (x k))
    (hw : ∀ k < n, w k ≤ C * τ) :
    (∑ k ∈ range n, w k * (τ * delta a τ f (x k))) ≤ C * τ^2 * (2 * P) := by
  have he : (∑ k ∈ range n, delta a τ f (x k)) = f (x n) - f (x 0) := by
    rw [← sum_range_sub (fun k => f (x k))]
    exact sum_congr rfl fun k hk => by rw [hx k (mem_range.mp hk)]; rfl
  calc
    _ ≤ ∑ k ∈ range n, C * τ^2 * delta a τ f (x k) := by
      refine sum_le_sum fun k hk => ?_
      refine (mul_le_mul_of_nonneg_right (hw _ (mem_range.mp hk))
        (mul_nonneg hs (hm _ (mem_range.mp hk)))).trans ?_
      exact le_of_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum, he]
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hc (sq_nonneg _))
      linarith only [(abs_le.mp h₀).1, (abs_le.mp h₁).2]

/-- One line pays for a last position. -/
theorem weighted_last (ht : Tests g Y) {C : ℝ} {n : ℕ} {x : ℕ → Profile g.m}
    {w : ℕ → ℝ} (hs : 0 ≤ τ) (hl : 0 ≤ ξ) (hc : 0 ≤ C)
    (hg : ∀ a ≤ n, g.has (x a) ∧ ξ ≤ x a i ∧ WalkBudget.Weighted Y P (x a))
    (hi : ∀ a < n, x (a+1) = x a + bump i τ)
    (hw : ∀ a < n, 0 ≤ w a ∧ w a ≤ C * τ) :
    ξ * (∑ a ∈ range n, w a * max 0 (-T Y (x a) i τ)) ≤ C * τ^2 * (2 * P) := by
  have hb (a : ℕ) (ha : a ≤ n) := (endpoints (hg a ha).2.2 hl (hg a ha).2.1).1
  have hk (a : ℕ) (ha : a < n) : g.has (x a + bump i τ) :=
    hi a ha ▸ (hg (a+1) ha).1
  rw [mul_sum]
  refine le_trans ?_ (weighted_line hs hc (hb 0 (Nat.zero_le _)) (hb n le_rfl) hi
    (fun a ha => (monotone_pot ht (hg a ha.le).1 (hk _ ha) hs hl (hg a ha.le).2.1).1)
    (fun a ha => (hw a ha).2))
  apply sum_le_sum
  intro a ha
  have h := mem_range.mp ha
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (last_loss ht (hg a h.le).1 (hk _ h) hs hl (hg a h.le).2.1) (hw a h).1

/-- Two line bounds suffice even for an arbitrary deletion of pairs.
u and v can be subprobabilities. In particular w may be their product
restricted to the enlarged event, with each atom at most Cτ. -/
theorem weighted_pair (ht : Tests g Y) {C : ℝ} {n r : ℕ}
    {x : ℕ → ℕ → Profile g.m} {w : ℕ → ℕ → ℝ} {u v : ℕ → ℝ}
    (hs : 0 ≤ τ) (hl : 0 ≤ ξ) (hc : 0 ≤ C) (hP : 0 ≤ P) (hij : i < j)
    (hg : ∀ a ≤ n, ∀ b ≤ r,
      g.has (x a b) ∧ ξ ≤ x a b i ∧ WalkBudget.Weighted Y P (x a b))
    (hi : ∀ a < n, ∀ b ≤ r, x (a+1) b = x a b + bump i τ)
    (hj : ∀ a ≤ n, ∀ b < r, x a (b+1) = x a b + bump j τ)
    (hu : ∀ a < n, 0 ≤ u a) (hv : ∀ b < r, 0 ≤ v b)
    (hU : ∑ a ∈ range n, u a ≤ 1) (hV : ∑ b ∈ range r, v b ≤ 1)
    (hw : ∀ a < n, ∀ b < r, 0 ≤ w a b ∧ w a b ≤ C * v b * τ ∧ w a b ≤ C * u a * τ) :
    ξ * (∑ a ∈ range n, ∑ b ∈ range r, w a b * max 0 (-A Y (x a b) i j τ)) ≤
      C * τ^2 * (4 * P) := by
  have hb (a : ℕ) (ha : a ≤ n) (b : ℕ) (hb : b ≤ r) :=
    endpoints (hg a ha b hb).2.2 hl (hg a ha b hb).2.1
  have h₁ (a : ℕ) (ha : a < n) (b : ℕ) (hb : b ≤ r) :
      g.has (x a b + bump i τ) := hi a ha b hb ▸ (hg (a+1) ha b hb).1
  have h₂ (a : ℕ) (ha : a ≤ n) (b : ℕ) (hb : b < r) :
      g.has (x a b + bump j τ) := hj a ha b hb ▸ (hg a ha (b+1) hb).1
  let F (a b : ℕ) := w a b * (τ * delta i τ (pot Y i ξ) (x a b))
  let H (a b : ℕ) := w a b * (τ * delta j τ (single Y i ξ) (x a b))
  have hF : (∑ a ∈ range n, ∑ b ∈ range r, F a b) ≤ C * τ^2 * (2 * P) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ b ∈ range r, v b * (C * τ^2 * (2 * P)) := by
        apply sum_le_sum
        intro b hbr
        have h := mem_range.mp hbr
        refine (weighted_line (x := fun a => x a b) (w := fun a => w a b)
          hs (mul_nonneg hc (hv b h)) (hb 0 (Nat.zero_le _) b h.le).1 (hb n le_rfl b h.le).1
          (fun a ha => hi a ha b h.le)
          (fun a ha => (monotone_pot ht (hg a ha.le b h.le).1 (h₁ a ha b h.le)
            hs hl (hg a ha.le b h.le).2.1).1)
          (fun a ha => (hw a ha b h).2.1)).trans ?_
        exact le_of_eq (by ring)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left (by positivity) hV
  have hH : (∑ a ∈ range n, ∑ b ∈ range r, H a b) ≤ C * τ^2 * (2 * P) := by
    calc
      _ ≤ ∑ a ∈ range n, u a * (C * τ^2 * (2 * P)) := by
        apply sum_le_sum
        intro a han
        have h := mem_range.mp han
        refine (weighted_line (x := x a) (w := w a)
          hs (mul_nonneg hc (hu a h)) (hb a h.le 0 (Nat.zero_le _)).2 (hb a h.le r le_rfl).2
          (hj a h.le)
          (fun b hbr => monotone_single ht (hg a h.le b hbr.le).1 (h₂ a h.le b hbr) hs hl hij)
          (fun b hbr => (hw a h b hbr).2.2)).trans ?_
        exact le_of_eq (by ring)
      _ ≤ _ := by
        rw [← sum_mul]
        exact mul_le_of_le_one_left (by positivity) hU
  calc
    _ ≤ ∑ a ∈ range n, ∑ b ∈ range r, (F a b + H a b) := by
      rw [mul_sum]
      refine sum_le_sum fun a han => ?_
      rw [mul_sum]
      refine sum_le_sum fun b hbr => ?_
      have ha := mem_range.mp han
      have h := mem_range.mp hbr
      dsimp only [F, H]
      rw [mul_left_comm, ← mul_add, ← mul_add]
      exact mul_le_mul_of_nonneg_left
        (pair_loss ht (hg a ha.le b h.le).1 (h₁ a ha b h.le) (h₂ a ha.le b h)
          hs hl (hg a ha.le b h.le).2.1 hij) (hw a ha b h).1
    _ ≤ _ := by
      simp only [sum_add_distrib]
      linarith only [hF, hH]

end
end Traffic.Line

#print axioms Traffic.Line.endpoints
#print axioms Traffic.Line.monotone_pot
#print axioms Traffic.Line.monotone_single
#print axioms Traffic.Line.last_loss
#print axioms Traffic.Line.pair_loss
#print axioms Traffic.Line.weighted_line
#print axioms Traffic.Line.weighted_last
#print axioms Traffic.Line.weighted_pair

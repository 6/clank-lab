import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic
import Tour.Ham

/-! The signed count of words with few sign changes, and necessity. -/
namespace Alternating
open Finset
set_option autoImplicit false

theorem count_eq_sum {n : ℕ} (u : Marks n) (m : ℕ) (h : m ≤ n) :
    count u m = ∑ i : Fin m, (u ⟨i, by omega⟩).toNat := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [count, ih (by omega), dite_eq_left (show m < n by omega), Fin.sum_univ_castSucc]
    rfl

theorem changes_eq {n : ℕ} (x : Sign (n+1)) :
    Changes x = ∑ i : Fin n, (x i.castSucc ^^ x i.succ).toNat := by
  unfold Changes
  rw [count_eq_sum _ _ (by omega)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dite_eq_left (show i.val + 1 < n + 1 by omega)]
  rfl

theorem changes_cons {n : ℕ} (b : Bool) (y : Sign (n+1)) :
    Changes (Fin.cons b y : Sign (n+2)) = (b ^^ y 0).toNat + Changes y := by
  rw [changes_eq, changes_eq, Fin.sum_univ_succ]
  congr 1

def sg (b : Bool) : ℤ := if b then -1 else 1
def sgn {n : ℕ} (x : Sign n) : ℤ := ∏ i, sg (x i)

/-- Signed count of words of length `n+1` that start with `b` and have fewer than `k` changes. -/
def A (n k : ℕ) (b : Bool) : ℤ :=
  ∑ x : Sign (n+1), if x 0 = b ∧ Changes x < k then sgn x else 0

theorem A_succ (n k : ℕ) (b : Bool) :
    A (n+1) k b = sg b * (A n k b + A n (k-1) (!b)) := by
  unfold A
  rw [← (Fin.consEquiv (fun _ : Fin (n+2) => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have e : ∀ c, (Fin.consEquiv (fun _ : Fin (n+2) => Bool)) (c, y) =
      (Fin.cons c y : Sign (n+2)) := fun _ => rfl
  simp only [e, Fin.cons_zero, changes_cons, sgn, Fin.prod_univ_succ (n := n+1),
    Fin.cons_succ]
  rcases b <;> cases h : y 0 <;> simp [sg] <;> (try split) <;> (try split) <;> (try omega)

theorem A_zero (k : ℕ) (b : Bool) : A 0 k b = if 0 < k then sg b else 0 := by
  unfold A
  rw [← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool]
  have c : ∀ x : Sign 1, Changes x = 0 := fun x => by rw [changes_eq]; simp
  simp only [c, sgn]
  rcases b <;> simp [sg]

theorem A_one (k : ℕ) (b : Bool) : A 1 k b = if k = 1 then 1 else 0 := by
  rw [A_succ, A_zero, A_zero]
  rcases b <;> rcases k with _ | _ | k <;> simp [sg]

theorem A_two_step (n k : ℕ) (b : Bool) :
    A (n+2) k b = A n k b - A n (k-2) b := by
  rw [A_succ, A_succ, A_succ, Nat.sub_sub, Bool.not_not]
  rcases b <;> simp [sg] <;> ring

theorem A_even (m r : ℕ) (b : Bool) :
    A (2*m+1) (2*r+1) b = (-1)^r * (m.choose r) ∧ A (2*m+1) (2*r) b = 0 := by
  induction m generalizing r with
  | zero => rcases r with _ | r <;> simp [A_one]
  | succ m ih =>
    rw [show 2*(m+1)+1 = (2*m+1)+2 by ring, A_two_step, A_two_step]
    rcases r with _ | r
    · have := (ih 0).1; have := (ih 0).2; simp_all [A]
    · rw [show 2*(r+1)+1-2 = 2*r+1 by omega, show 2*(r+1)-2 = 2*r by omega,
        (ih (r+1)).1, (ih (r+1)).2, (ih r).1, (ih r).2, Nat.choose_succ_succ]
      push_cast
      exact ⟨by ring, by simp⟩

/-- Signed count of all words of length `n` with at most `k` changes. -/
def total' (n k : ℕ) : ℤ := ∑ x : Sign n, if Changes x ≤ k then sgn x else 0

theorem total_split (n k : ℕ) : total' (n+1) k = A n (k+1) false + A n (k+1) true := by
  unfold total' A
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases x 0 <;> simp

theorem total_even_even (m r : ℕ) :
    total' (2*m+2) (2*r) = 2 * ((-1)^r * (m.choose r)) := by
  rw [total_split, (A_even m r _).1, (A_even m r _).1]; ring

theorem total_even_odd (m r : ℕ) : total' (2*m+2) (2*r+1) = 0 := by
  rw [total_split, show 2*r+1+1 = 2*(r+1) by ring, (A_even m _ _).2, (A_even m _ _).2]; rfl

theorem changes_neg {n : ℕ} (x : Sign n) : Changes (fun i => !x i) = Changes x := by
  unfold Changes
  congr 1
  funext i
  split <;> simp

theorem total_odd (n k : ℕ) (h : n % 2 = 1) : total' n k = 0 := by
  have e : total' n k = - total' n k := by
    conv_lhs => unfold total'
    let f : Sign n → Sign n := fun x i => !x i
    have inv : Function.Involutive f := fun x => by funext i; simp [f]
    rw [← Equiv.sum_comp (inv.toPerm f)]
    unfold total'
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have a : (inv.toPerm f) x = fun i => !x i := rfl
    rw [a, changes_neg]
    have s : sgn (fun i => !x i) = - sgn x := by
      unfold sgn
      have : ∀ i, sg (!x i) = (-1) * sg (x i) := fun i => by cases x i <;> simp [sg]
      simp only [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [Odd.neg_one_pow (Nat.odd_iff.mpr h)]; ring
    rw [s]; split <;> simp
  linarith

/-- The signed count vanishes exactly in the balanced cases. -/
theorem total_zero_iff (n k : ℕ) (hk : k < n) (hn : 2 ≤ n) :
    total' n k = 0 ↔ (n % 2 = 1 ∨ k % 2 = 1) := by
  rcases Nat.mod_two_eq_zero_or_one n with a | a
  · obtain ⟨m, rfl⟩ : ∃ m, n = 2*m+2 := ⟨n/2-1, by omega⟩
    rcases Nat.mod_two_eq_zero_or_one k with b | b
    · obtain ⟨r, rfl⟩ : ∃ r, k = 2*r := ⟨k/2, by omega⟩
      rw [total_even_even]
      have : (m.choose r : ℤ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos (by omega)).ne'
      simp only [mul_eq_zero, pow_eq_zero_iff', this]
      norm_num
    · obtain ⟨r, rfl⟩ : ∃ r, k = 2*r+1 := ⟨k/2, by omega⟩
      simp [total_even_odd, b]
  · simp [total_odd n k a, a]

theorem sgn_adj {n : ℕ} {x y : Sign n} (h : Adj x y) : sgn y = - sgn x := by
  obtain ⟨j, h⟩ := h
  unfold sgn
  rw [← Finset.mul_prod_erase _ _ (mem_univ j), ← Finset.mul_prod_erase _ _ (mem_univ j)]
  have a : sg (y j) = - sg (x j) := by rw [h]; cases x j <;> simp [sg]
  rw [a, Finset.prod_congr rfl (fun i hi => by rw [h, ite_eq_right (Finset.ne_of_mem_erase hi)])]
  ring

/-- A spanning two-regular subgraph of a properly two-coloured set balances the colours. -/
theorem balanced_of_ham {n k : ℕ} (ham : Ham (@Tope n k) Adj) : total' n k = 0 := by
  classical
  obtain ⟨R, t, fit⟩ := ham
  have deg : ∀ x, Tope k x → ∑ y, (if R x y then sgn y else 0) = -2 * sgn x := by
    intro x hx
    obtain ⟨u, v, ne, D⟩ := t.two hx
    have : ∀ y, (if R x y then sgn y else 0) =
        (if y = u then sgn u else 0) + (if y = v then sgn v else 0) := by
      intro y
      by_cases a : y = u
      · subst a; simp [(D y).mpr (.inl rfl), ne]
      · by_cases b : y = v
        · subst b; simp [(D y).mpr (.inr rfl), a]
        · simp [a, b, mt (D y).mp (by tauto)]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]
    rw [sgn_adj (fit ((D u).mpr (.inl rfl))), sgn_adj (fit ((D v).mpr (.inr rfl)))]; ring
  have card : ∀ y, Tope k y → ∑ x, (if R x y then sgn y else 0) = 2 * sgn y := by
    intro y hy
    obtain ⟨u, v, ne, D⟩ := t.two hy
    have : ∀ x, (if R x y then sgn y else 0) =
        (if x = u then sgn y else 0) + (if x = v then sgn y else 0) := by
      intro x
      have e : R x y ↔ x = u ∨ x = v := ⟨fun r => (D x).mp (t.sym r), fun r => t.sym ((D x).mpr r)⟩
      simp only [e]
      by_cases a : x = u
      · subst a; simp [ne]
      · simp [a]
    simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ite_true]; ring
  have one : ∑ x, ∑ y, (if R x y then sgn y else 0) = -2 * total' n k := by
    unfold total'
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : Tope k x
    · rw [deg x hx, ite_eq_left (show Changes x ≤ k from hx)]
    · rw [ite_eq_right (show ¬ Changes x ≤ k from hx), mul_zero]
      exact Finset.sum_eq_zero fun y _ => ite_eq_right fun r => hx (t.mem r)
  have two : ∑ x, ∑ y, (if R x y then sgn y else 0) = 2 * total' n k := by
    unfold total'
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : Tope k y
    · rw [card y hy, ite_eq_left (show Changes y ≤ k from hy)]
    · rw [ite_eq_right (show ¬ Changes y ≤ k from hy), mul_zero]
      exact Finset.sum_eq_zero fun x _ => ite_eq_right fun r => hy (t.mem (t.sym r))
  linarith

end Alternating

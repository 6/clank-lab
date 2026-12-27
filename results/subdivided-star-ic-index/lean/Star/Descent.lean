import Std

namespace Spider
abbrev Arm := Nat × Nat  -- inner, outer

def weight : List Arm → Nat
  | [] => 0
  | (a,b) :: rest => a + b + weight rest

def outside (A : List Arm) (x : Nat) : Prop :=
  ∃ a b, (a,b) ∈ A ∧ (x = a ∨ x = b ∨ x = a+b)

-- An absorbed block contributes offsets from 0 to k-1.
def offsets (k : Nat) : List Arm → Nat → Prop
  | [], t => t < k
  | (a,b) :: rest, t =>
    ∃ u, offsets k rest u ∧ (t = u ∨ t = u+a ∨ t = u+a+b)

def covers (k c : Nat) (A : List Arm) : Prop :=
  0 < c ∧ (∀ p ∈ A, 0 < p.1 ∧ 0 < p.2) ∧
  ∀ x, 0 < x → x ≤ c + (k-1) + weight A →
    x < k ∨ outside A x ∨ ∃ t, offsets k A t ∧ x = c+t

def Bad (k c : Nat) (A : List Arm) : Prop :=
  covers k c A ∧ k * 3^A.length + 4 ≤ c + (k-1) + weight A

def Claim : Prop :=
  ∀ n : Nat, 4 ≤ n →
    (∃ c A, List.length A = n ∧ covers 1 c A ∧ c + weight A = 3^n + 3) ∧
    (∀ c A, List.length A = n → covers 1 c A → c + weight A ≤ 3^n + 3)

structure Inputs : Prop where
  salehiLeeKhatirinejad24 : ∀ n : Nat, 4 ≤ n →
    ∃ c A, List.length A = n ∧ covers 1 c A ∧ c + weight A = 3^n + 3
  small : ∀ c A, 4 ≤ List.length A → A.length ≤ 5 → ¬ Bad 1 c A
  initial : ∀ c A, 6 ≤ List.length A → Bad 1 c A →
    c ≤ 4 ∧ ∃ B : List Arm, B.length + 2 = A.length ∧ Bad 9 c B
  advance : ∀ k c A, 9 ≤ k → c ≤ 4 → 3 ≤ List.length A → Bad k c A →
    ∃ B : List Arm, B.length + 1 = A.length ∧ Bad (3*k) c B
  two : ∀ k c A, 81 ≤ k → c ≤ 4 → List.length A = 2 → Bad k c A →
    ∃ K, ∃ B : List Arm, 3*k-2 ≤ K ∧ K ≤ 3*k ∧ B.length = 1 ∧ Bad K c B
  last : ∀ k c A, 9 ≤ k → c ≤ 4 → List.length A = 1 → ¬ Bad k c A

theorem descent (h : Inputs) (r k c : Nat) (A : List Arm)
    (len : A.length = r) (hr : 2 ≤ r) (hk : 9 ≤ k)
    (hk3 : r ≤ 3 → 27 ≤ k) (hk2 : r = 2 → 81 ≤ k)
    (hc : c ≤ 4) (bad : Bad k c A) : False := by
  induction r generalizing k A with
  | zero => omega
  | succ r ih =>
    by_cases eq : r+1 = 2
    · obtain ⟨K,B,lo,_,hb,b⟩ := h.two k c A (hk2 eq) hc (by omega) bad
      exact h.last K c B (by omega) hc hb b
    obtain ⟨B,hb,b⟩ := h.advance k c A hk hc (by omega) bad
    exact ih (3*k) B (by omega) (by omega) (by omega) (by omega) (by omega) b

theorem main_of_inputs : Inputs → Claim := by
  intro h n hn
  refine ⟨h.salehiLeeKhatirinejad24 n hn, ?_⟩
  intro c A len valid
  apply Nat.le_of_not_lt
  intro e
  have b : Bad 1 c A := ⟨valid, by simp [len]; omega⟩
  by_cases sm : n ≤ 5
  · exact h.small c A (by omega) (by omega) b
  obtain ⟨hc,B,hb,b'⟩ := h.initial c A (by omega) b
  exact descent h B.length 9 c B rfl (by omega) (by omega) (by omega) (by omega) hc b'

end Spider

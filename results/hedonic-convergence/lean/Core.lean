import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

noncomputable section
open Finset
namespace Club

abbrev Scale := ℕ → ℝ
abbrev Net (V : Type) := V → V → ℝ
def Positive (a : Scale) := ∀ k, 1 ≤ k → 0 < a k
def Falling (a : Scale) := ∀ k, 1 ≤ k → a (k+1) < a k
def Hospitable (a : Scale) :=
  ∀ k : ℕ, 2 ≤ k → ((k:ℝ)-1) * a k ≤ k * a (k+1)
def Flat (a : Scale) := ∀ k, 2 ≤ k → a k = a 2
def fraction : Scale := fun k => 1 / k

variable {V L : Type}
def Undir (w : Net V) := (∀ i, w i i = 0) ∧ ∀ i j, w i j = w j i
def Binary (w : Net V) := ∀ i j, w i j = 0 ∨ w i j = 1
def Nonneg (w : Net V) := ∀ i j, 0 ≤ w i j
def util (a : Scale) (w : Net V) (i : V) (C : Finset V) :=
  a C.card * ∑ j ∈ C, w i j

variable [Fintype V] [DecidableEq L]
def block (p : V → L) (l : L) := univ.filter fun i => p i = l
def pay (a : Scale) (w : Net V) (p : V → L) (i : V) :=
  util a w i (block p (p i))

def Step (a : Scale) (w : Net V) (p q : V → L) :=
  ∃ i, p i ≠ q i ∧ (∀ j, j ≠ i → p j = q j) ∧
    pay a w p i < pay a w q i ∧
    ∀ j, p j = q i → pay a w p j ≤ pay a w q j

def Stops (a : Scale) (w : Net V) (T : Type) [DecidableEq T] :=
  ¬ ∃ p : ℕ → V → T, ∀ t, Step a w (p t) (p (t+1))

def Universal (a : Scale) (pos : Bool) :=
  ∀ (V L : Type) [Fintype V] [Fintype L] [DecidableEq L] (w : Net V),
    Undir w → (pos = true → Nonneg w) → Stops a w L

def Claim : Prop :=
  (∀ (V L : Type) [Fintype V] [Fintype L] [DecidableEq L] (w : Net V),
    Undir w → Binary w →
    (∀ a, Positive a → Falling a → Stops a w L) ∧
    (0 < Fintype.card V → ∀ (p : ℕ → V → L) (r : ℕ),
      (∀ t < r, Step fraction w (p t) (p (t+1))) → r < Fintype.card V ^ 3)) ∧
  (∀ a, Positive a → Hospitable a →
    (Universal a false ↔ Flat a) ∧ (Universal a true ↔ Flat a))

def Advances (a : Scale) (w : Net V) (T : Type) [DecidableEq T] :=
  ∃ F : (V → T) → ℝ, ∀ p q, Step a w p q → F p < F q

def Meter (w : Net V) (T : Type) [DecidableEq T] :=
  ∃ F : (V → T) → ℝ, (∀ p, 0 ≤ F p ∧ F p < (Fintype.card V : ℝ)^3) ∧
    ∀ p q, Step fraction w p q → F p + 1 ≤ F q

def Loop (a : Scale) :=
  ∃ (V : Type) (_ : Fintype V) (w : Net V), Undir w ∧ Nonneg w ∧
    ∃ (p : ℕ → V → Fin 3) (r : ℕ), 0 < r ∧ p r = p 0 ∧
      ∀ t < r, Step a w (p t) (p (t+1))

structure Inputs : Prop where
  simple : ∀ (V L : Type) [Fintype V] [Fintype L] [DecidableEq L] (w : Net V),
    Undir w → Binary w → ∀ a, Positive a → Falling a → Advances a w L
  cubic : ∀ (V L : Type) [Fintype V] [Fintype L] [DecidableEq L] (w : Net V),
    Undir w → Binary w → 0 < Fintype.card V → Meter w L
  additive : ∀ (V L : Type) [Fintype V] [Fintype L] [DecidableEq L] (w : Net V),
    Undir w → ∀ a, Positive a → Flat a → Advances a w L
  travelling : ∀ (a : Scale), Positive a → ∀ k : ℕ, 2 ≤ k →
    a k ≠ a (k+1) → a k < 2 * a (k+1) → Loop a
  boundary : ∀ (a : Scale), Positive a → a 2 = 2 * a 3 → a 3 = a 4 → Loop a

theorem finite_ascent [Fintype L] {a : Scale} {w : Net V}
    (h : Advances a w L) : Stops a w L := by
  classical
  obtain ⟨F, hf⟩ := h
  rintro ⟨p, hp⟩
  have hm : StrictMono (fun t => F (p t)) :=
    strictMono_nat_of_lt_succ fun t => hf _ _ (hp t)
  have hi : Function.Injective p := fun _ _ e => hm.injective (congrArg F e)
  have := Finite.of_injective p hi
  exact not_finite ℕ

theorem repeat_loop {a : Scale} (c : Loop a) (b : Bool) : ¬ Universal a b := by
  obtain ⟨V, inst, w, hw, hn, p, r, hr, he, h⟩ := c
  intro hu
  apply hu V (Fin 3) w hw (fun _ => hn)
  refine ⟨fun n => p (n % r), ?_⟩
  intro n
  have lt := Nat.mod_lt n hr
  have m : (n+1)%r = (n%r+1)%r := by rw [Nat.mod_add_mod]
  dsimp only
  rw [m]
  by_cases eq : n%r+1 = r
  · have s := h _ lt
    rw [eq, he] at s
    rwa [eq, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (show n%r+1 < r by omega)]
    exact h _ lt

theorem obstruction (d : Inputs) (a : Scale) (ha : Positive a)
    (hh : Hospitable a) (nf : ¬ Flat a) : Loop a := by
  by_cases ex : ∃ k : ℕ, 3 ≤ k ∧ a k ≠ a (k+1)
  · obtain ⟨k,hk,ne⟩ := ex
    apply d.travelling a ha k (by omega) ne
    have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
    have pos := ha (k+1) (by omega)
    have h := hh k (by omega)
    by_contra bad
    nlinarith [mul_nonneg (show 0 ≤ (k:ℝ)-1 by linarith)
      (show 0 ≤ a k - 2 * a (k+1) by linarith),
      mul_nonneg (show 0 ≤ (k:ℝ)-3 by linarith) pos.le]
  have eq (k : ℕ) (hk : 3 ≤ k) : a k = a (k+1) :=
    Classical.byContradiction fun ne => ex ⟨k,hk,ne⟩
  have diff : a 2 ≠ a 3 := by
    intro e
    apply nf
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k hk ih =>
      rw [← show a k = a (k+1) from by
        by_cases h : k = 2
        · subst k; exact e
        · exact eq k (by omega)]
      exact ih
  have le := hh 2 le_rfl
  norm_num at le
  rcases lt_or_eq_of_le (show a 2 ≤ 2 * a 3 by linarith) with lt|e
  · exact d.travelling a ha 2 le_rfl diff lt
  · exact d.boundary a ha e (eq 3 le_rfl)

theorem main_of_inputs (d : Inputs) : Claim := by
  constructor
  · intro V L v l e w hw hb
    refine ⟨fun a ha hd => finite_ascent (d.simple V L w hw hb a ha hd), ?_⟩
    intro hn p r hp
    obtain ⟨F, bounds, grows⟩ := d.cubic V L w hw hb hn
    have aux (n : ℕ) (h : n ≤ r) : (n:ℝ) ≤ F (p n) := by
      induction n with
      | zero => simpa using (bounds (p 0)).1
      | succ n ih =>
        rw [Nat.cast_succ]
        exact le_trans (add_le_add (ih (by omega)) le_rfl) (grows _ _ (hp n h))
    exact_mod_cast (aux r le_rfl).trans_lt (bounds (p r)).2
  · intro a ha hh
    suffices H : ∀ b, Universal a b ↔ Flat a from ⟨H _, H _⟩
    intro b
    constructor
    · intro h
      by_contra nf
      exact repeat_loop (obstruction d a ha hh nf) b h
    · intro flat V L v l e w hw _
      exact finite_ascent (d.additive V L w hw a ha flat)

#print axioms main_of_inputs
end Club

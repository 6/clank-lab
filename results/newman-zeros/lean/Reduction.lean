import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Conditional reduction for the missing exclusion in Hare–Jankauskas 2.5.
All arithmetic outside the Schur form and the root count is integral.
The finite table lists the two initial strings and the two periods.
Here d=0 means no second, delayed copy. -/
namespace HJ
open Polynomial
noncomputable section
abbrev Word := ℕ → ℤ

def bad (n : ℕ) : Prop := n % 30 ∈ ([1,7,15,21,25,27] : List ℕ)
def binary (j : ℕ) (a : Word) : Prop :=
  a 0 = 1 ∧ ∀ i < j, a i = 0 ∨ a i = 1
def rev (n : ℕ) (a : Word) : Word := fun i => a (n-i)
def pol (n : ℕ) (a : Word) : ℂ[X] :=
  ∑ i ∈ Finset.range (n+1), C (a i : ℂ) * X^i
def alt (n : ℕ) (a : Word) : ℤ :=
  ∑ i ∈ Finset.range (n+1), (-1 : ℤ)^i * a i

def two (n : ℕ) (a : Word) : Prop :=
  (∀ z : ℂ, ‖z‖ = 1 → (pol n a).eval z ≠ 0) ∧
  ((pol n a).roots.filter fun z => ‖z‖ < 1).card = 2

def Claim : Prop :=
  ∀ (n : ℕ) (a : Word), 21 ≤ n → bad n → binary (n+1) a → a n = 1 → ¬two n a

def lower (j : ℕ) (a : Word) : Matrix (Fin j) (Fin j) ℝ :=
  Matrix.of fun i l => if l.val ≤ i.val then (a (i.val-l.val) : ℝ) else 0
def form (j : ℕ) (a b : Word) : Matrix (Fin j) (Fin j) ℝ :=
  lower j a * (lower j a).transpose - lower j b * (lower j b).transpose

def live (j : ℕ) (a b : Word) : Prop :=
  binary j a ∧ binary j b ∧
    ∀ P : Matrix (Fin j) (Fin 3) ℝ, Function.Injective P.mulVec →
    ∃ x : Fin 3 → ℝ, 0 < dotProduct (P.mulVec x) ((form j a b).mulVec (P.mulVec x))

structure Row where
  a : List ℤ
  x : List ℤ
  b : List ℤ
  y : List ℤ

def rows : List Row := [
  ⟨[1], [0,1,0,0], [1], [0,0,0,0]⟩,
  ⟨[1], [0,1,0,0], [1], [0,0,0,1]⟩,
  ⟨[1], [0,1,1,0,0], [1], [0,0,0,0,0]⟩,
  ⟨[1], [0,1,1,0], [1], [0,0,0,0]⟩,
  ⟨[1], [0,1,1,1,0,0], [1], [0,0,0,0,0,0]⟩,
  ⟨[1], [0,1,1,0], [1], [0,0,1,1]⟩,
  ⟨[1], [0,1,1,0,0], [1], [1,0,0,0,1]⟩,
  ⟨[1], [0,1,1,1,0,0], [1], [1,1,0,0,0,1]⟩,
  ⟨[1], [1,0,0,1,0], [1], [0,0,0,0,0]⟩,
  ⟨[1,1,0], [0,1], [1,0,0], [0,0]⟩,
  ⟨[1,1,0], [0,1], [1,0,0], [0,1]⟩,
  ⟨[1], [1,0,0,1,0], [1], [0,0,1,0,1]⟩,
  ⟨[1], [1,0], [1], [0,0]⟩,
  ⟨[1,1,0,1], [1,0], [1,0,0,1], [0,0]⟩,
  ⟨[1], [1,0], [1], [0,1]⟩,
  ⟨[1,1,0,1], [1,0], [1,0,1,0], [1,0]⟩,
  ⟨[1], [1,1,0,1,0,0,1,0], [1], [0,0,0,0,0,0,0,0]⟩,
  ⟨[1], [1,1,0], [1], [0,0,0]⟩,
  ⟨[1,1], [1,0,0], [1,0], [0,1,0]⟩,
  ⟨[1], [1,1,0,1,0,0,1,0], [1], [0,1,1,0,1,0,0,1]⟩,
  ⟨[1,1], [1,0,0], [1,1], [0,0,0]⟩,
  ⟨[1], [1,1,0], [1], [1,0,1]⟩]

def periodic (a x : List ℤ) (i : ℕ) : ℤ :=
  if i < a.length then a[i]?.getD 0 else x[(i-a.length) % x.length]?.getD 0
def delayed (d : ℕ) (u : Word) (i : ℕ) : ℤ :=
  u i + if 0 < d ∧ d ≤ i then u (i-d) else 0

def agrees (j : ℕ) (a b : Word) (r : Row) (d : ℕ) : Prop :=
  ∀ i < j, a i = delayed d (periodic r.a r.x) i ∧
            b i = delayed d (periodic r.b r.y) i

def good (j : ℕ) (a b : Word) : Prop :=
  ∃ r ∈ rows, ∃ d : ℕ, (d = 0 ∨ (r ∈ rows.take 2 ∧ d%2 = 1 ∧ d < j)) ∧
    agrees j a b r d
def special (j : ℕ) (a b : Word) : Prop :=
  agrees j a b ⟨[1,1,0,1],[1,0],[1,0,1,0],[1,0]⟩ 0

structure Inputs : Prop where
  sign : ∀ n a, binary (n+1) a → a n = 1 → two n a → 0 < alt n a
  schur : ∀ n a, 21 ≤ n → binary (n+1) a → a n = 1 → two n a →
    (∀ j ≤ n, live j a (rev n a)) ∧ 0 < (form n a (rev n a)).det
  short : ∀ n a, 21 ≤ n → n ≤ 70 → bad n → binary (n+1) a → a n = 1 →
    live n a (rev n a) → 0 < (form n a (rev n a)).det → alt n a ≤ 0
  finiteEnds : ∀ k a b, 55 ≤ k → k ≤ 85 → live (k+16) a b → good (k+1) a b
  shorten : ∀ k a b, 56 ≤ k → live (k+16) a b → good k a b →
    ¬ good (k+1) a b → ¬ special k a b →
    ∃ l u v, 56 ≤ l ∧ l ≤ 85 ∧ live (l+16) u v ∧ ¬ good (l+1) u v
  afterSix : ∀ j a b, 6 ≤ j → live j a b → special 6 a b →
    ∀ i, 6 ≤ i → i ≤ j → 0 < (form i a b).det
  repeated : ∀ k a b, 56 ≤ k → binary (k+16) a → binary (k+16) b →
    special k a b → ¬ good (k+1) a b → ∃ c, 1 ≤ c ∧ c ≤ 16 ∧ (form (k+c) a b).det ≤ 0
  overlap : ∀ n a, 71 ≤ n → bad n → binary (n+1) a → a n = 1 →
    good (n-15) a (rev n a) → alt n a ≤ 0

theorem main_of_inputs (h : Inputs) : Claim := by
  intro n a hn hb ha he ht
  have pos := h.sign n a ha he ht
  obtain ⟨blocks, det⟩ := h.schur n a hn ha he ht
  by_cases low : n ≤ 70
  · exact (h.short n a hn low hb ha he (blocks n le_rfl) det).not_gt pos
  let b := rev n a
  have extend (m : ℕ) (h₁ : 56 ≤ m) (h₂ : m ≤ n-15) : good m a b := by
    induction m, h₁ using Nat.le_induction with
    | base => exact h.finiteEnds 55 a b (by decide) (by decide) (blocks 71 (by omega))
    | succ k hk ih =>
      have prev := ih (by omega)
      have ok : live (k+16) a b := blocks _ (by omega)
      by_contra fail
      by_cases exc : special k a b
      · have init : special 6 a b := fun i hi => exc i (by omega)
        obtain ⟨c,hc,hu,hd⟩ := h.repeated k a b hk ok.1 ok.2.1 exc fail
        exact hd.not_gt (h.afterSix _ a b (by omega) ok init (k+c) (by omega) (by omega))
      · obtain ⟨l,u,v,hl,hu,ok',fail'⟩ := h.shorten k a b hk ok prev fail exc
        exact fail' (h.finiteEnds l u v (by omega) hu ok')
  exact (h.overlap n a (by omega) hb ha he (extend _ (by omega) le_rfl)).not_gt pos

#print axioms main_of_inputs
end
end HJ

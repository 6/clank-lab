import Std

/- The algebraic implication of the labelled integer certificate.
   C₆ and C₅ are free chains, with coordinates in their oriented face bases.
   This file uses no mathlib and declares no axioms. The paper-specific
   inputs to the final theorem are explicit hypotheses. -/
namespace RookExponent

abbrev Chain (I : Type) := I → Int

structure Boundary (U V : Type) where
  apply : Chain U → Chain V
  add : ∀ a b i, apply (fun j => a j + b j) i = apply a i + apply b i
  sub : ∀ a b i, apply (fun j => a j - b j) i = apply a i - apply b i

def KillsThree {U V} (d : Boundary U V) (x : Chain V) : Prop :=
  ∃ w : Chain U, ∀ i, d.apply w i = 3 * x i

/-- The checkers compute ∂w−3z = 9v integrally. The published exponent
    bound, applied to the verified cycle v, supplies ∂q = 9v. -/
theorem kills_generator {U V} (d : Boundary U V) (w : Chain U) (z v : Chain V)
    (cert : ∀ i, d.apply w i - 3 * z i = 9 * v i)
    (nine : ∃ q : Chain U, ∀ i, d.apply q i = 9 * v i) : KillsThree d z := by
  obtain ⟨q, hq⟩ := nine
  refine ⟨fun j => w j - q j, ?_⟩
  intro i
  rw [d.sub, hq i]
  have := cert i
  omega

/-- Integral linear span of an orbit in homology, lifted back to chains.
    Adding boundaries accounts for equality of homology classes. -/
inductive Span {U V} (d : Boundary U V) (orbit : Chain V → Prop) : Chain V → Prop where
  | gen {x} (h : orbit x) : Span d orbit x
  | bdy (q) : Span d orbit (d.apply q)
  | add {x y} : Span d orbit x → Span d orbit y → Span d orbit (fun i => x i + y i)
  | sub {x y} : Span d orbit x → Span d orbit y → Span d orbit (fun i => x i - y i)

theorem kills_span {U V} (d : Boundary U V) (orbit : Chain V → Prop)
    (kills_orbit : ∀ x, orbit x → KillsThree d x)
    {x : Chain V} (hx : Span d orbit x) : KillsThree d x := by
  induction hx with
  | gen h => exact kills_orbit _ h
  | bdy q =>
    refine ⟨fun j => (q j + q j) + q j, ?_⟩
    intro i
    rw [d.add, d.add]
    omega
  | add _ _ ihx ihy =>
    obtain ⟨u, hu⟩ := ihx
    obtain ⟨v, hv⟩ := ihy
    refine ⟨fun j => u j + v j, ?_⟩
    intro i
    rw [d.add, hu i, hv i]
    exact (Int.mul_add _ _ _).symm
  | sub _ _ ihx ihy =>
    obtain ⟨u, hu⟩ := ihx
    obtain ⟨v, hv⟩ := ihy
    refine ⟨fun j => u j - v j, ?_⟩
    intro i
    rw [d.sub, hu i, hv i]
    exact (Int.mul_sub _ _ _).symm

/-- Positive sizes m ≤ n in the two open clauses of Theorem 1.7.
    Writing the inequalities with addition avoids truncated subtraction. -/
def InRange (m n : Nat) : Prop :=
  0 < m ∧ m ≤ n ∧ (((m + n) % 3 = 0 ∧ n + 9 ≤ 2*m) ∨
                      ((m + n) % 3 = 2 ∧ n + 13 ≤ 2*m))

example : InRange 9 9 := by unfold InRange; decide

def bottomDegree (m n : Nat) : Nat := min m ((m + n + 1) / 3) - 1
example : bottomDegree 9 9 = 5 ∧ bottomDegree 7 8 = 4 := by decide

theorem exponent_three_of_inputs {U V P : Type} (d : Boundary U V)
    (cycle : Chain V → Prop) (act : P → Chain V → Chain V)
    (exp : Nat → Nat → Nat) (w : Chain U) (z v : Chain V)
    (cert : ∀ i, d.apply w i - 3 * z i = 9 * v i) (vcycle : cycle v)
    (swNine : ∀ x, cycle x → ∃ q : Chain U, ∀ i, d.apply q i = 9 * x i)
    (equivariance : ∀ g x, KillsThree d x → KillsThree d (act g x))
    (swGeneration : ∀ x, cycle x → Span d (fun y => ∃ g, y = act g z) x)
    (exponentDividesAnnihilator : (∀ x, cycle x → KillsThree d x) → exp 9 9 ∣ 3)
    (swTransfer : ∀ m n, InRange m n → exp m n ∣ exp 9 9)
    (swNontrivial : ∀ m n, InRange m n → 1 < exp m n) :
    ∀ m n, InRange m n → exp m n = 3 := by
  have hz := kills_generator d w z v cert (swNine v vcycle)
  have hsquare : ∀ x, cycle x → KillsThree d x := by
    intro x hx
    apply kills_span d _ _ (swGeneration x hx)
    rintro y ⟨g, rfl⟩
    exact equivariance g z hz
  intro m n hmn
  have hd := Nat.dvd_trans (swTransfer m n hmn) (exponentDividesAnnihilator hsquare)
  have hi := Nat.le_of_dvd (by decide : 0 < 3) hd
  have lo := swNontrivial m n hmn
  have h2 : ¬ 2 ∣ (3 : Nat) := by decide
  by_cases two : exp m n = 2
  · exact False.elim (h2 (two ▸ hd))
  · omega

#print axioms exponent_three_of_inputs
end RookExponent

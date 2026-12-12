import CyclicResultants

open Polynomial

namespace CyclicResultantsChallenge

def MonicReciprocal {K : Type} [Field K] (g : ℕ) (f : K[X]) : Prop :=
  f.Monic ∧ f.natDegree = 2 * g ∧
    ∀ j ≤ 2 * g, f.coeff j = f.coeff (2 * g - j)

def freeCoefficients {K : Type} [Field K] (g : ℕ) (f : K[X]) (i : Fin g) : K :=
  f.coeff (i.val + 1)

noncomputable def cyclicResultant {K : Type} [Field K] (f : K[X]) (n : ℕ) : K :=
  f.resultant (X ^ n - 1)

theorem recovery (K : Type) [Field K] [CharZero K] [IsAlgClosed K]
    (g : ℕ) (hg : 0 < g) :
    ∃ D : MvPolynomial (Fin g) K, D ≠ 0 ∧
      (∃ f : K[X], MonicReciprocal g f ∧ MvPolynomial.eval (freeCoefficients g f) D ≠ 0) ∧
      ∀ f q : K[X], MonicReciprocal g f → MonicReciprocal g q →
        MvPolynomial.eval (freeCoefficients g f) D ≠ 0 →
        (∀ n : ℕ, 1 ≤ n → n ≤ g + 1 → cyclicResultant f n = cyclicResultant q n) →
        f = q :=
  SZ.recovery K g hg

/-- info: 'SZ.generic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SZ.generic

/-- info: 'SZ.recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms SZ.recovery

/-- info: 'CyclicResultantsChallenge.recovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms recovery

end CyclicResultantsChallenge

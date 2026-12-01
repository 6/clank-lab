import BsdCyclicFixedSha
import Std

namespace CyclicFixedSha

open BsdCyclicFixedSha

/-- A field object represents an abelian p-extension of the fixed base.
Positive exponents encode cyclic factors of a finite abelian p-group. -/
structure Objects (Field Packet : Type) where
  blocks : Packet → List (Nat × Nat)
  primeSupport : Packet → List Nat
  tameOrderExponent : Packet → Nat
  logDegree : Field → Nat
  tameCount : Field → Nat
  tameSupport : Field → List Nat
  diagonal : Packet → Nat → Field
  cyclicReal : Field → Prop
  goodSupport : Field → Prop
  totalAtP : Field → Prop
  wildNormOnto : Field → Prop
  rankZero : Field → Prop
  finiteMW : Field → Prop
  finitePrimarySha : Field → Prop
  fixedType : Field → List Nat
  localType : Field → List Nat
  centralNonzero : Packet → Nat → Nat → Prop

/-- K interprets the residue field of modular-symbol coefficients. Each
arithmetic input is a hypothesis, proved or sourced in the arithmetic arguments of
the accompanying paper. The imported module deduces a closed form and nonvanishing
of primitive differences from the initial values and the recurrence modulo p. It
also proves the character-order and optimal-pairing statements. -/
structure Inputs {F P K : Type} [Lean.Grind.Field K] (o : Objects F P)
    (p : Nat) (S : Nat → K) (a c : K) : Prop where
  prime : Prime p
  /-- Selection of primes with prescribed local factors. -/
  select : ∀ A, (∀ x ∈ A, 0 < x) → ∃ h, o.blocks h = pairFactors A
  /-- CRT and inertia with fixed tame support throughout the family. -/
  fieldData : ∀ h n, o.tameOrderExponent h < n →
    o.logDegree (o.diagonal h n) = n ∧ o.cyclicReal (o.diagonal h n) ∧
    o.goodSupport (o.diagonal h n) ∧ o.totalAtP (o.diagonal h n) ∧
    o.tameSupport (o.diagonal h n) = o.primeSupport h ∧
    o.tameCount (o.diagonal h n) = (o.blocks h).length
  /-- Hecke and integrality identities modulo p. -/
  ordinary : a ≠ 0
  nonanomalous : a ≠ 1
  symbolUnit : c ≠ 0
  initial : S 0 = c
  first : S 1 = (a - 1) * c
  step : ∀ n, S (n + 2) = a * S (n + 1)
  /-- Unit of each primitive character sum implies its complex
  L-value is nonzero. Level zero uses the untwisted value. -/
  pureFromSymbols : S 0 ≠ 0 → (∀ m, S (m + 2) - S (m + 1) ≠ 0) →
    ∀ h n j, j < p ^ n → p ^ o.tameOrderExponent h ∣ j → o.centralNonzero h n j
  /-- Rohrlich gives finitely many exceptional primitive characters
  with support in the chosen packet and p. Record their orders. -/
  exceptions : ∀ h, ∃ orders : List Nat, ∀ n, o.tameOrderExponent h < n →
    ∀ j, j < p ^ n → ¬ o.centralNonzero h n j →
      cyclicPowerOrder (p ^ n) j ∈ orders
  factor : ∀ h n, o.tameOrderExponent h < n →
    (∀ j, j < p ^ n → o.centralNonzero h n j) → o.rankZero (o.diagonal h n)
  kato : ∀ L, o.cyclicReal L → o.rankZero L → o.finiteMW L ∧ o.finitePrimarySha L
  /-- A group isomorphism gives the same list of elementary
  divisors up to permutation. -/
  descent : ∀ L, o.cyclicReal L → o.finiteMW L → (o.fixedType L).Perm (o.localType L)
  /-- The wild norm and the independently calculated tame types. -/
  wild : ∀ h n, o.tameOrderExponent h < n → o.wildNormOnto (o.diagonal h n)
  localNormType : ∀ h n, o.tameOrderExponent h < n →
    (o.localType (o.diagonal h n)).Perm (packedFactors (o.blocks h))
  width : ∀ L, o.cyclicReal L → o.goodSupport L → o.wildNormOnto L →
    (o.localType L).length ≤ 2 * o.tameCount L

/-- One tame support works for every sufficiently large degree. The same
minimum holds throughout the comparison class for the prescribed group. -/
def Claim {F P : Type} (o : Objects F P) : Prop :=
  ∀ A, (∀ x ∈ A, 0 < x) →
    (∃ support B, ∀ n, B ≤ n → ∃ L, o.logDegree L = n ∧ o.cyclicReal L ∧
      o.goodSupport L ∧ o.totalAtP L ∧ o.tameSupport L = support ∧
      o.wildNormOnto L ∧ o.rankZero L ∧ o.finiteMW L ∧ o.finitePrimarySha L ∧
      (o.fixedType L).Perm A ∧ o.tameCount L = (A.length + 1) / 2) ∧
    ∀ L, o.cyclicReal L → o.goodSupport L → o.wildNormOnto L → o.finiteMW L →
      (o.fixedType L).Perm A → (A.length + 1) / 2 ≤ o.tameCount L

theorem main_of_inputs {F P K : Type} [Lean.Grind.Field K] {o : Objects F P}
    {p : Nat} {S : Nat → K} {a c : K} (i : Inputs o p S a c) : Claim o := by
  intro A positive
  obtain ⟨h, hA⟩ := i.select A positive
  obtain ⟨orders, exceptions⟩ := i.exceptions h
  obtain ⟨levelZero, primitive⟩ := hecke_primitive_nonzero S a c
    i.ordinary i.nonanomalous i.symbolUnit i.initial i.first i.step
  have pure := i.pureFromSymbols levelZero (fun m => (primitive m).2)
  obtain ⟨_, packed, countSlots, _⟩ := optimal_ramification_packing A positive
  constructor
  · refine ⟨o.primeSupport h, o.tameOrderExponent h + orders.sum + 1, ?_⟩
    intro n hn
    have tame : o.tameOrderExponent h < n := by omega
    obtain ⟨deg, cyc, good, total, support, count⟩ := i.fieldData h n tame
    have rank := i.factor h n tame (by
      intro j hj
      by_cases hpure : p ^ o.tameOrderExponent h ∣ j
      · exact pure h n j hj hpure
      · apply Classical.byContradiction
        intro bad
        exact diagonal_avoids_finite_exceptions i.prime orders n hn j hpure
          (exceptions n tame j hj bad))
    obtain ⟨mw, sha⟩ := i.kato _ cyc rank
    refine ⟨o.diagonal h n, deg, cyc, good, total, support, i.wild h n tame,
      rank, mw, sha, ?_, ?_⟩
    · exact (i.descent _ cyc mw).trans ((i.localNormType h n tame).trans (by simpa only [hA] using packed))
    · rw [count, hA, countSlots]
  · intro L cyc good wild mw fixed
    have equalLength := ((i.descent L cyc mw).symm.trans fixed).length_eq
    exact ramification_lower_bound (equalLength ▸ i.width L cyc good wild)

#print axioms main_of_inputs

end CyclicFixedSha

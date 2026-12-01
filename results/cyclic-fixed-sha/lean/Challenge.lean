import Assembly
import CmSquare

/-! Public statements of the two conditional deductions: Corollary 2 (curves
without complex multiplication) and Corollary 3 (curves with complex
multiplication). Arithmetic hypotheses and their interpretation are given in
the paper. Elements of `A` and `B` are the positive exponents of the cyclic
factors, counted with multiplicity. Theorem 1 itself is not formalized. -/

namespace CyclicFixedSha

example {F P K : Type} [Lean.Grind.Field K] {o : Objects F P} {p : Nat}
    {S : Nat → K} {a c : K} (i : Inputs o p S a c) :
    ∀ A, (∀ x ∈ A, 0 < x) →
      (∃ support B, ∀ n, B ≤ n → ∃ L,
        o.logDegree L = n ∧ o.cyclicReal L ∧ o.goodSupport L ∧
        o.totalAtP L ∧ o.tameSupport L = support ∧ o.wildNormOnto L ∧
        o.rankZero L ∧ o.finiteMW L ∧ o.finitePrimarySha L ∧
        (o.fixedType L).Perm A ∧ o.tameCount L = (A.length + 1) / 2) ∧
      ∀ L, o.cyclicReal L → o.goodSupport L → o.wildNormOnto L → o.finiteMW L →
        (o.fixedType L).Perm A → (A.length + 1) / 2 ≤ o.tameCount L :=
  main_of_inputs i

/-- Corollary 3: every square `B ⊕ B` occurs on `B.length` tame primes in all
large degrees, that number is minimal, and every fixed group in the comparison
class is a square. -/
example {F P K : Type} [Lean.Grind.Field K] {o : Objects F P} {p : Nat}
    {S : Nat → K} {a c : K} (i : CMInputs o p S a c) :
    (∀ B, (∀ x ∈ B, 0 < x) →
      (∃ support N, ∀ n, N ≤ n → ∃ L, o.logDegree L = n ∧ o.cyclicReal L ∧
        o.goodSupport L ∧ o.totalAtP L ∧ o.tameSupport L = support ∧
        o.wildNormOnto L ∧ o.rankZero L ∧ o.finiteMW L ∧ o.finitePrimarySha L ∧
        (o.fixedType L).Perm (B ++ B) ∧ o.tameCount L = B.length) ∧
      ∀ L, o.cyclicReal L → o.goodSupport L → o.wildNormOnto L → o.finiteMW L →
        (o.fixedType L).Perm (B ++ B) → B.length ≤ o.tameCount L) ∧
    ∀ L A, o.cyclicReal L → o.goodSupport L → o.wildNormOnto L → o.finiteMW L →
      (o.fixedType L).Perm A → ∃ B : List Nat, A.Perm (B ++ B) ∧ B.length ≤ o.tameCount L :=
  cm_main_of_inputs i

/-- The split Cartan case: determinant one modulo `p ^ k` gives equal capped
valuations, so the fixed module is a square. -/
example {p k : Nat} {α β : Int} (hdet : (p : Int) ^ k ∣ α * β - 1) :
    BsdCyclicFixedSha.cappedVal p k (α - 1) = BsdCyclicFixedSha.cappedVal p k (β - 1) :=
  BsdCyclicFixedSha.split_cartan_capped_eq hdet

/-- The antidiagonal case: no nonzero fixed vector for an odd prime `p`. -/
example {p k : Nat} (hp : BsdCyclicFixedSha.Prime p) (hodd : p ≠ 2) {q x y v₁ v₂ : Int}
    (hq : (p : Int) ∣ q - 1) (hdet : x * y = -q)
    (h₁ : (p : Int) ^ k ∣ x * v₂ - v₁) (h₂ : (p : Int) ^ k ∣ y * v₁ - v₂) :
    (p : Int) ^ k ∣ v₁ ∧ (p : Int) ^ k ∣ v₂ :=
  BsdCyclicFixedSha.antidiagonal_no_fixed hp hodd hq hdet h₁ h₂

open BsdCyclicFixedSha

example : pairFactors [3, 2, 1] = [(3, 2), (1, 0)] := by decide
example : pairFactors [] = [] := by decide
example : cyclicPowerOrder (3 ^ 5) 3 = 3 ^ 4 := by decide
example : squareSlots [2, 1] = [(2, 2), (1, 1)] := by decide
example : ¬ ∃ B : List Nat, [1].Perm (B ++ B) := odd_not_square (by decide)

/-- info: 'BsdCyclicFixedSha.hecke_succ_total' does not depend on any axioms -/
#guard_msgs in
#print axioms BsdCyclicFixedSha.hecke_succ_total

/-- info: 'BsdCyclicFixedSha.cyclicPowerOrder_dvd_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BsdCyclicFixedSha.cyclicPowerOrder_dvd_iff

/-- info: 'BsdCyclicFixedSha.diagonalPowerOrder_dvd_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BsdCyclicFixedSha.diagonalPowerOrder_dvd_iff

/-- info: 'BsdCyclicFixedSha.tame_trivial_iff_order_dvd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BsdCyclicFixedSha.tame_trivial_iff_order_dvd

/-- info: 'BsdCyclicFixedSha.diagonal_power_dichotomy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BsdCyclicFixedSha.diagonal_power_dichotomy

/-- info: 'BsdCyclicFixedSha.diagonal_avoids_finite_exceptions' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BsdCyclicFixedSha.diagonal_avoids_finite_exceptions

/-- info: 'BsdCyclicFixedSha.ramification_lower_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BsdCyclicFixedSha.ramification_lower_bound

/-- info: 'BsdCyclicFixedSha.optimal_ramification_packing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BsdCyclicFixedSha.optimal_ramification_packing

/-- info: 'BsdCyclicFixedSha.hecke_primitive_nonzero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BsdCyclicFixedSha.hecke_primitive_nonzero

/-- info: 'CyclicFixedSha.main_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CyclicFixedSha.main_of_inputs

/-- info: 'BsdCyclicFixedSha.split_cartan_capped_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BsdCyclicFixedSha.split_cartan_capped_eq

/-- info: 'BsdCyclicFixedSha.antidiagonal_no_fixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BsdCyclicFixedSha.antidiagonal_no_fixed

/-- info: 'BsdCyclicFixedSha.square_slots_pack' depends on axioms: [propext] -/
#guard_msgs in
#print axioms BsdCyclicFixedSha.square_slots_pack

/-- info: 'BsdCyclicFixedSha.odd_not_square' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms BsdCyclicFixedSha.odd_not_square

/-- info: 'CyclicFixedSha.cm_main_of_inputs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms CyclicFixedSha.cm_main_of_inputs

end CyclicFixedSha

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RepresentationTheory.Irreducible
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Solvable

/- The four published theorems, in Mathlib's terms. They are hypotheses, never
axioms. The classes only carry them through the internal files. The statements
of the paper take them as ordinary arguments, written out in full. -/
namespace Lewis

/-- Itô's theorem for solvable groups. If `p` divides no degree of an irreducible
complex representation of `X`, then `X` has a normal abelian Sylow `p`-subgroup. -/
class HasIto : Prop where
  out : ∀ (X : Type) [Group X] [Finite X] [Group.IsSolvable X] (p : ℕ), p.Prime →
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ X V), ρ.IsIrreducible → ¬ p ∣ Module.finrank ℂ V) →
    ∃ P : Sylow p X, (P : Subgroup X).Normal ∧ IsMulCommutative P

/-- Casolo, Dolfi, Pacifici and Sanus, Lemma 3.6, for a solvable group `X` acting
on an abelian group `A`. The image of `X` in the permutations of `A` is `J`. -/
class HasCDPS36 : Prop where
  out : ∀ (X A : Type) [Group X] [Finite X] [Group.IsSolvable X] [AddCommGroup A] [Finite A]
      [DistribMulAction X A] (s : ℕ), s.Prime → s ∣ Nat.card (MulAction.toPermHom X A).range →
    (∀ x : A, x ≠ 0 → ∃ S : Sylow s X, (S : Subgroup X) ≤ MulAction.stabilizer X x ∧
      ((S : Subgroup X).subgroupOf (MulAction.stabilizer X x)).Normal) →
    (∃ p : ℕ, p.Prime ∧ ∀ x : A, p • x = 0) ∧
    ((s = 3 ∧ Nat.card A = 9) ∨ ∃ (K : Type) (_ : Field K) (e : A ≃+ K),
      (∀ g : X, ∃ (c : K) (σ : K ≃+* K), c ≠ 0 ∧ ∀ x : A, e (g • x) = c * σ (e x)) ∧
      (∀ B : AddSubgroup A, (∀ g : X, (∃ c : K, ∀ x : A, e (g • x) = c * e x) →
        ∀ x ∈ B, g • x ∈ B) → B = ⊥ ∨ B = ⊤) ∧
      ¬ s ∣ {j | j ∈ (MulAction.toPermHom X A).range ∧
        ∃ c : K, ∀ x : A, e (j x) = c * e x}.ncard)

/-- Casolo, Dolfi, Pacifici and Sanus, Lemma 3.5, for one prime `s`, with (a) implying
(c) and the divisibility stated before them. The group `J` acts faithfully and
semilinearly on the additive group of a field `K` with `t ^ n` elements. -/
class HasCDPS35 : Prop where
  out : ∀ (K : Type) [Field K] [Finite K] (t n : ℕ), t.Prime → Nat.card K = t ^ n →
    ∀ (J : Type) [Group J] [Finite J] [DistribMulAction J K] [FaithfulSMul J K],
    (∀ g : J, ∃ (c : K) (σ : K ≃+* K), c ≠ 0 ∧ ∀ x : K, g • x = c * σ x) →
    ∀ s : ℕ, s.Prime → s ∣ Nat.card J →
    ¬ s ∣ {g : J | ∃ c : K, ∀ x : K, g • x = c * x}.ncard →
    ∀ D : Sylow s J, (∀ x : K, ∃ h : J, ∀ g ∈ D, (h * g * h⁻¹) • x = x) →
    Nat.card D ∣ n ∧
    (t ^ n - 1) / (t ^ (n / Nat.card D) - 1) ∣
      {g : J | ∃ c : K, ∀ x : K, g • x = c * x}.ncard ∧
    (Nat.card D).Coprime (t ^ n - 1)

/-- The theorem of Bang and Zsigmondy for a base above one and an exponent above two. -/
class HasZsigmondy : Prop where
  out : ∀ t n : ℕ, 1 < t → 2 < n → ¬ (t = 2 ∧ n = 6) →
    ∃ z : ℕ, z.Prime ∧ z ∣ t ^ n - 1 ∧ ∀ i, 0 < i → i < n → ¬ z ∣ t ^ i - 1

end Lewis

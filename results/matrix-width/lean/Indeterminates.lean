import GenericModel
import Mathlib.Algebra.Central.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

namespace Width.GenericModel
noncomputable section
open Challenge

abbrev MatR (n : ℕ) := Matrix (Fin n) (Fin n) (R n)
def genericRing (n : ℕ) : Subalgebra ℂ (MatR n) :=
  Algebra.adjoin ℂ (Set.range fun k => Matrix.of (genVar n k))

variable {n : ℕ}

theorem gen_const (n : ℕ) (z : ℂ) :
    Matrix.of (gen n (.const z)) = algebraMap ℂ (MatR n) z := by
  apply Matrix.ext; intro i j
  change (if i = j then MvPolynomial.C z else 0) = _
  rw [Algebra.algebraMap_eq_smul_one]
  by_cases h : i = j <;> simp [h, Algebra.smul_def]

theorem gen_mul (n : ℕ) (p q : Poly ℂ) :
    Matrix.of (gen n (.mul p q)) = Matrix.of (gen n p) * Matrix.of (gen n q) := by
  change Matrix.of (prod (gen n p) (gen n q)) = _
  rw [prod_eq_mul, Equiv.apply_symm_apply]

theorem gen_mem (n : ℕ) (p : Poly ℂ) : Matrix.of (gen n p) ∈ genericRing n := by
  induction p with
  | var i => exact Algebra.subset_adjoin ⟨i,rfl⟩
  | const c => rw [gen_const]; exact Subalgebra.algebraMap_mem _ _
  | add p q hp hq => exact Subalgebra.add_mem _ hp hq
  | mul p q hp hq => rw [gen_mul]; exact Subalgebra.mul_mem _ hp hq

theorem mem_gen {A : MatR n} (h : A ∈ genericRing n) :
    ∃ p : Poly ℂ, A = Matrix.of (gen n p) := by
  induction h using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨k,rfl⟩ := hx; exact ⟨.var k,rfl⟩
  | algebraMap z => exact ⟨.const z,(gen_const _ _).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨p,rfl⟩ := hx
    obtain ⟨q,rfl⟩ := hy
    exact ⟨.add p q,rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p,rfl⟩ := hx
    obtain ⟨q,rfl⟩ := hy
    exact ⟨.mul p q,(gen_mul _ _ _).symm⟩

def points (n : ℕ) : MatR n →ₐ[ℂ] ((ℕ → MatrixN n) → MatrixN n) :=
  AlgHom.pi fun x => (MvPolynomial.aeval (pt x)).mapMatrix

theorem points_gen (x : ℕ → MatrixN n) (p : Poly ℂ) :
    points n (Matrix.of (gen n p)) x = Matrix.of (eval x p) := by
  apply Matrix.ext; intro i j
  change MvPolynomial.aeval (pt x) (gen n p i j) = eval x p i j
  rw [MvPolynomial.aeval_eq_eval]
  exact spec_complex_apply x p i j

theorem points_injective (n : ℕ) : Function.Injective (points n) := by
  intro A B h
  apply Matrix.ext; intro i j
  apply (eq_iff_points _ _).mpr
  intro x
  rw [← MvPolynomial.aeval_eq_eval]
  exact congrArg (fun f : (ℕ → MatrixN n) → MatrixN n => f x i j) h

/-- Amitsur, as stated by Kanel-Belov, Malev, Rowen and Yavich, SIGMA 16
(2020), 071, §1.4.1 and Proposition 1.31 (p. 11). For generic n × n matrices
over K with commuting indeterminates ξᵢⱼ⁽ᵏ⁾ (1 ≤ i,j ≤ n, k ≥ 1), their
algebra is a domain whose fraction ring is a division algebra of degree n
inside the matrices over the rational function field in the ξ. Proposition
1.31 also states that the algebra with traces is a domain embedding in this
division algebra of central fractions. We use the ordinary generic algebra,
over ℂ, n ≥ 2, generator r : ℕ corresponding to k = r + 1. Degree n means
dimension n² over the center (also arXiv:1310.1598v1, §2). K below denotes
that center. The checked source was SIGMA. Rowen's book was not checked. -/
structure AmitsurInputs : Prop where
  amitsur : ∀ n, 2 ≤ n →
    ∃ (K D : Type) (_ : Field K) (_ : Algebra ℂ K) (_ : DivisionRing D)
      (_ : Algebra K D) (_ : Algebra ℂ D) (_ : IsScalarTower ℂ K D)
      (_ : Algebra.IsCentral K D) (_ : FiniteDimensional K D),
      Module.finrank K D = n ^ 2 ∧ ∃ i : genericRing n →ₐ[ℂ] D, Function.Injective i ∧
      ∀ x : D, ∃ a z : genericRing n, z ∈ Set.center (genericRing n) ∧ z ≠ 0 ∧ i a = i z * x
end
end Width.GenericModel

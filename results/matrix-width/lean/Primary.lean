import Quadratic
import Mathlib.Algebra.Central.Defs
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.TensorProduct.Maps

namespace Width.Division
open Module
open scoped TensorProduct

/-- The empty tensor is F. Each subsequent factor is central division of
the specified degree. No hypothesis about subfields or embeddings. -/
def TensorOf (F : Type) [Field F] :
    List ℕ → (A : Type) → [Ring A] → [Algebra F A] → Prop
  | [], A, _, _ => Nonempty (A ≃ₐ[F] F)
  | d :: ds, A, _, _ =>
    ∃ (B : Type) (_ : DivisionRing B) (_ : Algebra F B) (_ : Algebra.IsCentral F B)
      (_ : FiniteDimensional F B), finrank F B = d^2 ∧
    ∃ (C : Type) (_ : Ring C) (_ : Algebra F C), TensorOf F ds C ∧
      Nonempty (A ≃ₐ[F] B ⊗[F] C)

noncomputable def degrees (n : ℕ) := n.primeFactors.toList.map fun p => p ^ n.factorization p

/-- Gille and Szamuely, Proposition 4.5.16 (Brauer), existence clause. -/
structure PrimaryInputs : Prop where
  brauer : ∀ (F D : Type) [Field F] [DivisionRing D] [Algebra F D]
    [Algebra.IsCentral F D] [FiniteDimensional F D] (n : ℕ),
    0 < n → finrank F D = n^2 → TensorOf F (degrees n) D

theorem factor_embedding {F : Type} [Field F] {d : ℕ} {ds : List ℕ} (m : d ∈ ds)
    {A : Type} [Ring A] [Algebra F A] (t : TensorOf F ds A) :
    ∃ (B : Type) (_ : DivisionRing B) (_ : Algebra F B) (_ : Algebra.IsCentral F B)
      (_ : FiniteDimensional F B), finrank F B = d^2 ∧ Nonempty (B →ₐ[F] A) := by
  induction ds generalizing A with
  | nil => simp at m
  | cons b ds ih =>
    rw [TensorOf] at t
    obtain ⟨B,br,ba,bc,bf,h,C,cr,ca,tail,⟨e⟩⟩ := t
    rcases List.mem_cons.mp m with rfl|mem
    · exact ⟨B,br,ba,bc,bf,h,⟨e.symm.toAlgHom.comp Algebra.TensorProduct.includeLeft⟩⟩
    obtain ⟨E,er,ea,ec,ef,g,⟨j⟩⟩ := ih mem tail
    exact ⟨E,er,ea,ec,ef,g,⟨e.symm.toAlgHom.comp (Algebra.TensorProduct.includeRight.comp j)⟩⟩

theorem two_mem {a m : ℕ} (ha : 0 < a) (hm : Odd m) :
    2^a ∈ degrees (2^a*m) := by
  have nz : m ≠ 0 := by obtain ⟨k,hk⟩ := hm; omega
  have nd : ¬ 2 ∣ m := by obtain ⟨k,hk⟩ := hm; omega
  have p : (2^a*m).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) nz, Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd nd, add_zero]
  refine List.mem_map.mpr ⟨2,Finset.mem_toList.mpr (Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') _, by positivity⟩),?_⟩
  rw [p]

/-- The division-algebra condition in the odd-factor theorem. -/
def AllQuadratic (n : ℕ) : Prop :=
  ∀ (F D : Type) [Field F] [Algebra ℂ F] [DivisionRing D] [Algebra F D]
    [Algebra.IsCentral F D] [FiniteDimensional F D],
    finrank F D = n^2 → QuadraticSubfield F D

theorem primary_lift (I : PrimaryInputs) {a m : ℕ} (ha : 0 < a) (hm : Odd m)
    (h : AllQuadratic (2^a)) : AllQuadratic (2^a*m) := by
  intro F D _ _ _ _ _ _ dim
  have pos : 0 < m := by obtain ⟨k,hk⟩ := hm; omega
  obtain ⟨B,_,_,_,_,b,⟨j⟩⟩ := factor_embedding (two_mem ha hm)
    (I.brauer F D _ (by positivity) dim)
  exact (h F B b).map j

/-- info: 'Width.Division.primary_lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms primary_lift

end Width.Division

import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.TensorProduct.Basic
import Challenge
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

namespace Width.Division

open scoped TensorProduct
open Width

/-- Evaluation of a `Width.Poly ℂ` in a complex algebra; constants go through `algebraMap`. -/
noncomputable def ev {A : Type} [Ring A] [Algebra ℂ A] (x : ℕ → A) : Width.Poly ℂ → A
  | .const a => algebraMap ℂ A a
  | .var i => x i
  | .add p q => ev x p + ev x q
  | .mul p q => ev x p * ev x q

/-- `p` is a polynomial identity of `A`. -/
def PI (A : Type) [Ring A] [Algebra ℂ A] (p : Width.Poly ℂ) : Prop := ∀ x : ℕ → A, ev x p = 0

/-- Evaluation with an arbitrary constant map (internal). -/
def evG {B : Type} [Ring B] (f : ℂ → B) (x : ℕ → B) : Width.Poly ℂ → B
  | .const a => f a
  | .var i => x i
  | .add p q => evG f x p + evG f x q
  | .mul p q => evG f x p * evG f x q

theorem ev_eq_evG {A : Type} [Ring A] [Algebra ℂ A] (x : ℕ → A) (p : Width.Poly ℂ) :
    ev x p = evG (algebraMap ℂ A) x p := by
  induction p with
  | const a => rfl
  | var i => rfl
  | add p q hp hq => simp only [ev, evG, hp, hq]
  | mul p q hp hq => simp only [ev, evG, hp, hq]

theorem map_evG {B C : Type} [Ring B] [Ring C] (φ : B →+* C) (f : ℂ → B) (g : ℂ → C)
    (h : ∀ c, φ (f c) = g c) (x : ℕ → B) (p : Width.Poly ℂ) :
    φ (evG f x p) = evG g (fun i => φ (x i)) p := by
  induction p with
  | const a => exact h a
  | var i => rfl
  | add p q hp hq => simp only [evG, map_add, hp, hq]
  | mul p q hp hq => simp only [evG, map_mul, hp, hq]

/-- Ring homomorphisms commuting with the complex structure maps commute with `ev`. -/
theorem map_ev {B C : Type} [Ring B] [Algebra ℂ B] [Ring C] [Algebra ℂ C] (φ : B →ₐ[ℂ] C)
    (x : ℕ → B) (p : Width.Poly ℂ) : φ (ev x p) = ev (fun i => φ (x i)) p := by
  rw [ev_eq_evG, ev_eq_evG]
  exact map_evG φ.toRingHom _ _ (fun c => φ.commutes c) x p

/-- Transport of identities under complex algebra isomorphisms. -/
theorem PI_congr {B C : Type} [Ring B] [Algebra ℂ B] [Ring C] [Algebra ℂ C] (e : B ≃ₐ[ℂ] C)
    (p : Width.Poly ℂ) : PI B p ↔ PI C p := by
  constructor
  · intro h y
    have := map_ev (e : B →ₐ[ℂ] C) (fun i => e.symm (y i)) p
    rw [h, map_zero] at this
    have hy : (fun i => (e : B →ₐ[ℂ] C) (e.symm (y i))) = y := funext fun i => by simp
    rw [hy] at this
    exact this.symm
  · intro h x
    have := map_ev e.toAlgHom x p
    rw [h] at this
    simpa using this

section Extension

variable {F A : Type} [Field F] [Algebra ℂ F] [Ring A] [Algebra ℂ A] [Algebra F A]
  [IsScalarTower ℂ F A] [FiniteDimensional F A]

local notation "ι" => Fin (Module.finrank F A)
local notation "bA" => Module.finBasis F A
local notation "σ" => ℕ × Fin (Module.finrank F A)

/-- The generic algebra and its generic point. -/
noncomputable def xgen : ℕ → MvPolynomial σ F ⊗[F] A :=
  fun i => ∑ j, (MvPolynomial.X (i, j) : MvPolynomial σ F) ⊗ₜ (bA) j

noncomputable def fgen : ℂ → MvPolynomial σ F ⊗[F] A :=
  fun c => algebraMap F (MvPolynomial σ F ⊗[F] A) (algebraMap ℂ F c)

/-- Specialization of the generic algebra at a point of `F`. -/
noncomputable def spec (v : σ → F) : MvPolynomial σ F ⊗[F] A →ₐ[F] A :=
  (Algebra.TensorProduct.lid F A).toAlgHom.comp
    (Algebra.TensorProduct.map (MvPolynomial.aeval v) (AlgHom.id F A))

omit [Algebra ℂ F] [Algebra ℂ A] [IsScalarTower ℂ F A] [FiniteDimensional F A] in
theorem spec_tmul (v : σ → F) (P : MvPolynomial σ F) (a : A) :
    spec v (P ⊗ₜ a) = MvPolynomial.eval v P • a := by
  simp [spec]

omit [FiniteDimensional F A] in
theorem infinite_F : Infinite F :=
  Infinite.of_injective (algebraMap ℂ F) (algebraMap ℂ F).injective

/-- If `p` is an identity of `A`, it vanishes at the generic point. -/
theorem generic_zero (p : Width.Poly ℂ) (hA : PI A p) :
    evG (fgen (F := F) (A := A)) xgen p = 0 := by
  have := infinite_F (F := F)
  set g := evG (fgen (F := F) (A := A)) xgen p with hg
  set B := Algebra.TensorProduct.basis (MvPolynomial σ F) (bA)
  have coord : ∀ j, B.repr g j = 0 := by
    intro j
    apply MvPolynomial.funext
    intro v
    rw [map_zero]
    have hz : spec v g = 0 := by
      change (spec v).toRingHom (evG _ xgen p) = 0
      rw [map_evG (spec v).toRingHom _ (algebraMap ℂ A)]
      · rw [← ev_eq_evG]; exact hA _
      · intro c
        simp only [fgen, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
        exact (IsScalarTower.algebraMap_apply ℂ F A c).symm
    have hsum : spec v g = ∑ k, MvPolynomial.eval v (B.repr g k) • (bA) k := by
      conv_lhs => rw [← B.sum_repr g]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Algebra.TensorProduct.basis_repr_symm_apply', spec_tmul]
    rw [hsum] at hz
    exact (Fintype.linearIndependent_iff.mp (bA).linearIndependent _ hz) j
  have : B.repr g = 0 := Finsupp.ext coord
  simpa using congrArg B.repr.symm this

variable {S : Type} [CommRing S] [Algebra F S] [Algebra ℂ S] [IsScalarTower ℂ F S]

omit [Algebra ℂ A] [IsScalarTower ℂ F A] [FiniteDimensional F A] in
theorem algebraMap_tensor (c : ℂ) :
    algebraMap F (S ⊗[F] A) (algebraMap ℂ F c) = algebraMap ℂ (S ⊗[F] A) c := by
  rw [Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply,
    ← IsScalarTower.algebraMap_apply]

/-- Identities of `A` hold in every commutative base change. -/
theorem PI_baseChange (p : Width.Poly ℂ) (hA : PI A p) : PI (S ⊗[F] A) p := by
  intro y
  set BS := Algebra.TensorProduct.basis S (bA)
  let c : σ → S := fun ij => BS.repr (y ij.1) ij.2
  let ψ : MvPolynomial σ F ⊗[F] A →ₐ[F] S ⊗[F] A :=
    Algebra.TensorProduct.map (MvPolynomial.aeval c) (AlgHom.id F A)
  have hy : ∀ i, ψ (xgen i) = y i := by
    intro i
    simp only [xgen, map_sum, ψ, Algebra.TensorProduct.map_tmul, MvPolynomial.aeval_X,
      AlgHom.id_apply, c]
    conv_rhs => rw [← BS.sum_repr (y i)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Algebra.TensorProduct.basis_repr_symm_apply']
  have key := map_evG ψ.toRingHom (fgen (F := F) (A := A)) (algebraMap ℂ (S ⊗[F] A))
    (fun c => by
      simp only [fgen, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
      exact algebraMap_tensor c) xgen p
  rw [generic_zero p hA, map_zero] at key
  rw [ev_eq_evG]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hy] at key
  exact key.symm

omit [Algebra ℂ F] [Algebra ℂ A] [IsScalarTower ℂ F A] [Algebra ℂ S] [IsScalarTower ℂ F S]
  [FiniteDimensional F A] in
/-- `a ↦ 1 ⊗ a` is injective when `algebraMap F S` is. -/
theorem includeRight_inj (hS : Function.Injective (algebraMap F S)) [Module.Free F A] :
    Function.Injective (Algebra.TensorProduct.includeRight : A →ₐ[F] S ⊗[F] A) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  set b := Module.Free.chooseBasis F A
  apply b.repr.injective
  ext j
  have := congrArg (fun z => (Algebra.TensorProduct.basis S b).repr z j) ha
  simp only [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.basis_repr_tmul,
    one_smul, Finsupp.mapRange_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply] at this
  simpa using hS (this.trans (map_zero _).symm)

omit [FiniteDimensional F A] in
/-- Identities of a nontrivial commutative base change are identities of `A`. -/
theorem PI_of_baseChange (hS : Function.Injective (algebraMap F S)) (p : Width.Poly ℂ)
    (h : PI (S ⊗[F] A) p) : PI A p := by
  intro x
  let j : A →ₐ[ℂ] S ⊗[F] A :=
    { (Algebra.TensorProduct.includeRight : A →ₐ[F] S ⊗[F] A).toRingHom with
      commutes' := fun c => by
        simp only [AlgHom.toRingHom_eq_coe, RingHom.toMonoidHom_eq_coe,
          OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe, MonoidHom.coe_coe, RingHom.coe_coe]
        rw [IsScalarTower.algebraMap_apply ℂ F A, AlgHom.commutes, algebraMap_tensor] }
  have hj : Function.Injective j := includeRight_inj hS
  apply hj
  rw [map_ev, map_zero]
  exact h _

end Extension

/-- Main statement: for a field extension `L/F` over `ℂ`, the identities of a
finite-dimensional `F`-algebra `A` and of `L ⊗[F] A` coincide. -/
theorem PI_extension_iff {F A L : Type} [Field F] [Algebra ℂ F] [Ring A] [Algebra ℂ A]
    [Algebra F A] [IsScalarTower ℂ F A] [FiniteDimensional F A]
    [Field L] [Algebra F L] [Algebra ℂ L] [IsScalarTower ℂ F L] (p : Width.Poly ℂ) :
    PI A p ↔ PI (L ⊗[F] A) p :=
  ⟨PI_baseChange p, PI_of_baseChange (algebraMap F L).injective p⟩

/-- info: 'Width.Division.PI_extension_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PI_extension_iff

/-- info: 'Width.Division.PI_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms PI_congr

end Width.Division

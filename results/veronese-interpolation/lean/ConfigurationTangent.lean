import VeroneseEuler
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Finite rational certificate bridge for a degree-d Veronese tangent matrix.
A indexes variables, B the monomials of degree d, and I the evaluation points. -/

namespace VeroneseConfig

variable {A B I : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable [Fintype I] {d : ℕ}

/-- A listing of the monomials, with lookup used only on degree-d exponents. -/
structure Monomials (A B : Type*) [Fintype A] (d : ℕ) where
  exp : B → A → ℕ
  index : (A → ℕ) → B
  degree : ∀ b, ∑ a, exp b a = d
  index_exp : ∀ b, index (exp b) = b
  exp_index : ∀ β : A → ℕ, (∑ a, β a) = d → exp (index β) = β

def raiseAt (β : A → ℕ) (j a : A) : ℕ := β a + if j = a then 1 else 0

/-- The coefficient of the target monomial b in X_a ∂_j of the source monomial c. -/
def entry (m : Monomials A B d) (j : A) (b : B) (a : A) (c : B) : ℚ :=
  let α := raiseAt (m.exp b) j
  if 0 < α a ∧ m.index (VeroneseEuler.predecessor α a) = c
    then (VeroneseEuler.predecessor α a j : ℚ) else 0

def hCoeff (m : Monomials A B d) (F : A → B → ℚ) (j : A) (b : B) : ℚ :=
  ∑ a, ∑ c, entry m j b a c * F a c

private theorem hCoeff_eq_output (m : Monomials A B d) (F : A → B → ℚ) (j : A) (b : B) :
    hCoeff m F j b =
      VeroneseEuler.output (raiseAt (m.exp b) j)
        (VeroneseEuler.selected (fun a β => F a (m.index β)) (raiseAt (m.exp b) j)) j := by
  unfold hCoeff VeroneseEuler.output
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : 0 < raiseAt (m.exp b) j a <;>
    simp [entry, VeroneseEuler.selected, h, ite_mul]

private theorem hCoeff_injective (m : Monomials A B d) (hd : d ≠ 0)
    (F : A → B → ℚ) (h : ∀ j b, hCoeff m F j b = 0) : ∀ a b, F a b = 0 := by
  let f := fun a β => F a (m.index β)
  have hg : ∀ α : A → ℕ, (∑ a, α a) = d + 1 → ∀ j, 0 < α j →
      VeroneseEuler.output α (VeroneseEuler.selected f α) j = 0 := by
    intro α hα j hj
    let β := VeroneseEuler.predecessor α j
    have hb : raiseAt β j = α := by
      funext a
      by_cases ha : j = a
      · subst a
        simpa [raiseAt, β, VeroneseEuler.predecessor] using Nat.sub_add_cancel hj
      · simp [raiseAt, β, VeroneseEuler.predecessor, ha]
    have hbdeg : (∑ a, β a) = d := by
      have hr : ∑ a, raiseAt β j a = (∑ a, β a) + 1 := by
        simp [raiseAt, Finset.sum_add_distrib]
      rw [hb, hα] at hr
      omega
    have h0 := h j (m.index β)
    rwa [hCoeff_eq_output, m.exp_index β hbdeg, hb] at h0
  have hall := VeroneseEuler.all_coefficients_zero d hd f hg
  intro a b
  simpa [f, m.index_exp] using hall a (m.exp b) (m.degree b)

omit [Fintype I] in
/-- Evaluation commutes with X_a ∂_j if it does on each source monomial. -/
private theorem eval_hCoeff (m : Monomials A B d) (x : I → A → ℚ) (V : I → B → ℚ)
    (D : I → A → B → ℚ)
    (hprod : ∀ i j a c, (∑ b, V i b * entry m j b a c) = x i a * D i j c)
    (F : A → B → ℚ) (i : I) (j : A) :
    ∑ b, V i b * hCoeff m F j b = ∑ a, x i a * ∑ c, D i j c * F a c := by
  calc
    _ = ∑ a, ∑ c, (∑ b, V i b * entry m j b a c) * F a c := by
      simp only [hCoeff, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_comm]
    _ = _ := by simp only [hprod, Finset.mul_sum, mul_assoc]

/-- Ambient and pointwise gradient equations on a covector of the affine tangent target. -/
def Annihilates (V : I → B → ℚ) (D : I → A → B → ℚ) (G : I → B → ℚ) : Prop :=
  (∀ b c, ∑ i, V i c * G i b = 0) ∧ (∀ i j, ∑ b, G i b * D i j b = 0)

/-- Interpolation, a full-support weighted kernel, and the monomial evaluation identities
    force every left annihilator of the configuration tangent matrix to vanish. -/
theorem annihilator_zero (m : Monomials A B d) (hd : d ≠ 0)
    (x : I → A → ℚ) (w : I → ℚ) (V : I → B → ℚ) (D : I → A → B → ℚ)
    (hw : ∀ i, w i ≠ 0)
    (hun : ∀ g : B → ℚ, (∀ i, ∑ b, V i b * g b = 0) → ∀ b, g b = 0)
    (hker : ∀ u : I → ℚ, (∀ c, ∑ i, V i c * u i = 0) →
      ∃ f : A → ℚ, ∀ i, u i = w i * ∑ a, x i a * f a)
    (hprod : ∀ i j a c, (∑ b, V i b * entry m j b a c) = x i a * D i j c)
    (G : I → B → ℚ) (hG : Annihilates V D G) : ∀ i b, G i b = 0 := by
  classical
  choose z hz using fun b => hker (fun i => G i b) (hG.1 b)
  let F := fun a b => z b a
  have hF : ∀ j b, hCoeff m F j b = 0 := by
    intro j
    apply hun
    intro i
    apply (mul_eq_zero_iff_right (hw i)).mp
    calc
      _ = ∑ c, G i c * D i j c := by
        rw [eval_hCoeff m x V D hprod]
        simp_rw [hz, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro c _
        apply Finset.sum_congr rfl
        intro a _
        dsimp [F]
        ring
      _ = 0 := hG.2 i j
  have hz0 := hCoeff_injective m hd F hF
  intro i b
  rw [hz]
  simp [show ∀ a, z b a = 0 from fun a => hz0 a b]

/-- The differential at the identity: vary a matrix in End(W) and each point independently. -/
def tangent (V : I → B → ℚ) (D : I → A → B → ℚ) :
    ((B → B → ℚ) × (I → A → ℚ)) →ₗ[ℚ] ((I × B) → ℚ) where
  toFun u p := (∑ c, u.1 p.2 c * V p.1 c) + ∑ j, u.2 p.1 j * D p.1 j p.2
  map_add' u v := by
    funext p
    simp [add_mul, Finset.sum_add_distrib]
    abel
  map_smul' r u := by
    funext p
    simp [mul_add, Finset.mul_sum, mul_assoc]

section UnitVectors

variable [DecidableEq I]

/-- On a coordinate space a functional is its dot product with the values on the unit vectors. -/
private theorem expand_functional (L : ((I × B) → ℚ) →ₗ[ℚ] ℚ) (v : (I × B) → ℚ) :
    L v = ∑ i, ∑ b, v (i,b) * L (fun p => if (i,b) = p then 1 else 0) := by
  classical
  conv_lhs => rw [pi_eq_sum_univ v]
  simp only [map_sum, map_smul, smul_eq_mul]
  rw [Fintype.sum_prod_type]

private theorem column_equations (V : I → B → ℚ) (D : I → A → B → ℚ)
    (L : ((I × B) → ℚ) →ₗ[ℚ] ℚ) (hL : ∀ u, L (tangent V D u) = 0) :
    Annihilates V D (fun i b => L (fun p => if (i,b) = p then 1 else 0)) := by
  classical
  constructor
  · intro b c
    let u : (B → B → ℚ) × (I → A → ℚ) :=
      (fun k l => if k = b then (if l = c then 1 else 0) else 0, 0)
    have hu : tangent V D u = fun p => if p.2 = b then V p.1 c else 0 := by
      funext p
      by_cases h : p.2 = b <;> simp [tangent, u, h, ite_mul]
    have he := hL u
    rw [hu, expand_functional] at he
    simpa [ite_mul] using he
  · intro i j
    let u : (B → B → ℚ) × (I → A → ℚ) :=
      (0, fun k a => if k = i then (if a = j then 1 else 0) else 0)
    have hu : tangent V D u = fun p => if p.1 = i then D i j p.2 else 0 := by
      funext p
      by_cases h : p.1 = i <;> simp [tangent, u, h, ite_mul]
    have he := hL u
    rw [hu, expand_functional] at he
    simpa [ite_mul, Finset.sum_ite_irrel, mul_comm] using he

end UnitVectors

/-- Quotient coordinates separate a point from the range of a linear map over ℚ. -/
private theorem onto_of_annihilating_functionals {P Z : Type*}
    [AddCommGroup P] [Module ℚ P] [AddCommGroup Z] [Module ℚ Z] (T : P →ₗ[ℚ] Z)
    (h : ∀ L : Z →ₗ[ℚ] ℚ, (∀ u, L (T u) = 0) → ∀ y, L y = 0) :
    Function.Surjective T := by
  classical
  let S := LinearMap.range T
  let b := Module.Free.chooseBasis ℚ (Z ⧸ S)
  intro y
  change y ∈ S
  apply (Submodule.Quotient.mk_eq_zero S).1
  apply b.forall_coord_eq_zero_iff.mp
  intro j
  apply h ((b.coord j).comp S.mkQ) _ y
  intro u
  have eq0 : S.mkQ (T u) = 0 :=
    (Submodule.Quotient.mk_eq_zero S).2 (T.mem_range_self u)
  simp [eq0]

/-- The four checks on a rational configuration imply surjectivity of its affine
    configuration differential with independently varying source points and ambient matrix. -/
theorem tangent_surjective (m : Monomials A B d) (hd : d ≠ 0)
    (x : I → A → ℚ) (w : I → ℚ) (V : I → B → ℚ) (D : I → A → B → ℚ)
    (hw : ∀ i, w i ≠ 0)
    (hun : ∀ g : B → ℚ, (∀ i, ∑ b, V i b * g b = 0) → ∀ b, g b = 0)
    (hker : ∀ u : I → ℚ, (∀ c, ∑ i, V i c * u i = 0) →
      ∃ f : A → ℚ, ∀ i, u i = w i * ∑ a, x i a * f a)
    (hprod : ∀ i j a c, (∑ b, V i b * entry m j b a c) = x i a * D i j c) :
    Function.Surjective (tangent V D) := by
  classical
  apply onto_of_annihilating_functionals
  intro L hL y
  have hG := annihilator_zero m hd x w V D hw hun hker hprod _
    (column_equations V D L hL)
  rw [expand_functional]
  simp [hG]

#print axioms annihilator_zero
#print axioms tangent_surjective

end VeroneseConfig

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
The rank of a bilinear form is the dimension of the image of its map to the dual.
Codimension is the dimension of the quotient by the subspace.
-/

namespace CasselsTateRank

open Module
open scoped Quotient

section RankNullity

variable {K V U : Type*} [Field K]
variable [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable [AddCommGroup U] [Module K U]

/-- Restriction of the source embeds its kernel in the original kernel. -/
private theorem finrank_ker_domRestrict_le (f : V →ₗ[K] U) (S : Submodule K V) :
    finrank K (LinearMap.ker (f.domRestrict S)) ≤ finrank K (LinearMap.ker f) := by
  let i : LinearMap.ker (f.domRestrict S) →ₗ[K] LinearMap.ker f :=
    LinearMap.codRestrict (LinearMap.ker f)
      (S.subtype.comp (LinearMap.ker (f.domRestrict S)).subtype) fun x =>
        LinearMap.mem_ker.mpr (LinearMap.mem_ker.mp x.property)
  exact i.finrank_le_finrank_of_injective fun x y h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker f => (z : V)) h))

/-- A map on the first image loses only dimensions from the second kernel. -/
private theorem finrank_range_le_comp_add_ker
    {T : Type*} [AddCommGroup T] [Module K T] [FiniteDimensional K U]
    (f : V →ₗ[K] U) (g : U →ₗ[K] T) :
    finrank K (LinearMap.range f) ≤
      finrank K (LinearMap.range (g.comp f)) + finrank K (LinearMap.ker g) := by
  let onImage : LinearMap.range f →ₗ[K] T := g.domRestrict (LinearMap.range f)
  have himage : LinearMap.range onImage = LinearMap.range (g.comp f) := by
    rw [LinearMap.range_domRestrict, LinearMap.range_comp]
  have h := onImage.finrank_range_add_finrank_ker
  rw [← h, himage]
  exact Nat.add_le_add_left (finrank_ker_domRestrict_le g (LinearMap.range f)) _

/-- Restricting both inputs costs at most twice the codimension. -/
theorem rank_le_rank_restrict_add_twice_codim (B : LinearMap.BilinForm K V)
    (W : Submodule K V) :
    finrank K (LinearMap.range B) ≤
      finrank K (LinearMap.range (B.restrict W)) + 2 * finrank K (V ⧸ W) := by
  -- First restrict the source to W, keeping the codomain V*.
  let first : W →ₗ[K] Module.Dual K V := B.domRestrict W
  have hfirst : finrank K (LinearMap.range B) ≤
      finrank K (LinearMap.range first) + finrank K (V ⧸ W) := by
    have hB := B.finrank_range_add_finrank_ker
    have hW := first.finrank_range_add_finrank_ker
    have hcodim := W.finrank_quotient_add_finrank
    have hker : finrank K (LinearMap.ker first) ≤ finrank K (LinearMap.ker B) :=
      finrank_ker_domRestrict_le B W
    omega
  -- On the first image, restrict the values of the functionals to W.
  let restrictDual : Module.Dual K V →ₗ[K] Module.Dual K W := W.subtype.dualMap
  have hrestrict : B.restrict W = restrictDual.comp first := by
    ext x y
    rfl
  have hdualKer : finrank K (LinearMap.ker restrictDual) = finrank K (V ⧸ W) := by
    change finrank K (LinearMap.ker W.subtype.dualMap) = _
    rw [LinearMap.ker_dualMap_eq_dualAnnihilator_range, Submodule.range_subtype]
    exact (Subspace.quotEquivAnnihilator W).finrank_eq.symm
  have hsecond : finrank K (LinearMap.range first) ≤
      finrank K (LinearMap.range (B.restrict W)) + finrank K (V ⧸ W) := by
    rw [hrestrict, ← hdualKer]
    exact finrank_range_le_comp_add_ker first restrictDual
  have h := hfirst.trans (Nat.add_le_add_right hsecond (finrank K (V ⧸ W)))
  simpa only [Nat.add_assoc, two_mul] using h

end RankNullity

section CharacteristicTwo

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
variable [FiniteDimensional (ZMod 2) V]

/-- The Cassels–Tate rank inequality for an alternating form over F₂. -/
theorem alternating_rank_restriction (B : LinearMap.BilinForm (ZMod 2) V)
    (_hB : B.IsAlt) (W : Submodule (ZMod 2) V) :
    finrank (ZMod 2) (LinearMap.range B) ≤
      finrank (ZMod 2) (LinearMap.range (B.restrict W)) + 2 * finrank (ZMod 2) (V ⧸ W) :=
  rank_le_rank_restrict_add_twice_codim B W

/-- A subspace with nondegenerate restriction splits off its orthogonal complement. -/
theorem alternating_orthogonal_complement (B : LinearMap.BilinForm (ZMod 2) V)
    (hB : B.IsAlt) (W : Submodule (ZMod 2) V) (hW : (B.restrict W).Nondegenerate) :
    IsCompl W (B.orthogonal W) :=
  LinearMap.BilinForm.isCompl_orthogonal_of_restrict_nondegenerate
    (B := B) (W := W) hB.isRefl hW

end CharacteristicTwo

local notation "F₂" => ZMod 2
local notation "Plane" => (F₂ × F₂)

private def planeForm : LinearMap.BilinForm F₂ Plane :=
  (LinearMap.fst F₂ F₂ F₂).smulRight (LinearMap.snd F₂ F₂ F₂) -
    (LinearMap.snd F₂ F₂ F₂).smulRight (LinearMap.fst F₂ F₂ F₂)

private def axis : Submodule F₂ Plane := LinearMap.ker (LinearMap.snd F₂ F₂ F₂)

private theorem planeForm_apply (x y : Plane) :
    planeForm x y = x.1 * y.2 - x.2 * y.1 := rfl

/-- Replacing the coefficient 2 by 1 is false even for an alternating form over F₂. -/
theorem codim_only_bound_false :
    ∃ (B : LinearMap.BilinForm F₂ Plane) (W : Submodule F₂ Plane),
      B.IsAlt ∧ finrank F₂ (Plane ⧸ W) = 1 ∧
      finrank F₂ (LinearMap.range B) = 2 ∧
      finrank F₂ (LinearMap.range (B.restrict W)) = 0 ∧
      ¬ finrank F₂ (LinearMap.range B) ≤
          finrank F₂ (LinearMap.range (B.restrict W)) + finrank F₂ (Plane ⧸ W) := by
  have halt : planeForm.IsAlt := by
    intro x
    rw [planeForm_apply, mul_comm x.1 x.2, sub_self]
  have hcodim : finrank F₂ (Plane ⧸ axis) = 1 := by
    let p : Plane →ₗ[F₂] F₂ := LinearMap.snd F₂ F₂ F₂
    have hp : Function.Surjective p := fun y => ⟨(0, y), rfl⟩
    change finrank F₂ (Plane ⧸ LinearMap.ker p) = 1
    rw [(LinearMap.quotKerEquivOfSurjective p hp).finrank_eq, finrank_self]
  have hinj : Function.Injective planeForm := by
    intro x y h
    apply Prod.ext
    · simpa [planeForm_apply] using
        congrArg (fun φ : Module.Dual F₂ Plane => φ (0, 1)) h
    · simpa [planeForm_apply] using
        congrArg (fun φ : Module.Dual F₂ Plane => φ (1, 0)) h
  have hrank : finrank F₂ (LinearMap.range planeForm) = 2 := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_prod, finrank_self]
  have hzero : planeForm.restrict axis = 0 := by
    ext x y
    have hx : (x : Plane).2 = 0 := LinearMap.mem_ker.mp x.property
    have hy : (y : Plane).2 = 0 := LinearMap.mem_ker.mp y.property
    change planeForm (x : Plane) (y : Plane) = 0
    simp [planeForm_apply, hx, hy]
  have hzrank : finrank F₂ (LinearMap.range (planeForm.restrict axis)) = 0 := by
    rw [hzero, LinearMap.range_zero, finrank_bot]
  exact ⟨planeForm, axis, halt, hcodim, hrank, hzrank, by omega⟩

end CasselsTateRank

#print axioms CasselsTateRank.rank_le_rank_restrict_add_twice_codim
#print axioms CasselsTateRank.alternating_rank_restriction
#print axioms CasselsTateRank.alternating_orthogonal_complement
#print axioms CasselsTateRank.codim_only_bound_false

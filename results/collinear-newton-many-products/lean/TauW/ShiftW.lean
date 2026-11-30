import Tau.Exposure
import TauW.StatementW

/-! The coefficient shift and bracket over a domain. -/

namespace TauNewton.W

open AddMonoidAlgebra

abbrev Poly (R : Type*) [Semiring R] := AddMonoidAlgebra R Point

/-- Powers of a unit, indexed additively and pairwise distinct. -/
structure Powers (R : Type*) [CommRing R] where
  atInt : ℤ → R
  zero : atInt 0 = 1
  add : ∀ a b, atInt (a + b) = atInt a * atInt b
  injective : Function.Injective atInt

variable {R : Type*} [CommRing R]

theorem Powers.ne_zero [Nontrivial R] (Q : Powers R) (a : ℤ) : Q.atInt a ≠ 0 := by
  intro hz
  have h := Q.add a (-a)
  rw [add_neg_cancel, Q.zero, hz, zero_mul] at h
  exact one_ne_zero h

noncomputable def shift (Q : Powers R) (d : Point) : Poly R →ₐ[R] Poly R :=
  AddMonoidAlgebra.lift R (Poly R) Point {
    toFun := fun p => single p.toAdd (Q.atInt (wt d p.toAdd))
    map_one' := by rw [show (1 : Multiplicative Point).toAdd = 0 from rfl,
      wt_zero_point, Q.zero, ← one_def]
    map_mul' := fun p q => by
      change single (p.toAdd + q.toAdd) (Q.atInt (wt d (p.toAdd + q.toAdd))) =
        single p.toAdd _ * single q.toAdd _
      rw [single_mul_single, wt_add_point, Q.add] }

theorem coeff_shift (Q : Powers R) (d : Point) (g : Poly R) (p : Point) :
    (shift Q d g).coeff p = g.coeff p * Q.atInt (wt d p) := by
  classical
  rw [shift, AddMonoidAlgebra.lift_apply]
  simp only [Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, coeff_smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single p]
  · simp
  · intro x _ hne
    simp [Ne.symm hne]
  · intro hp
    simp [Finsupp.notMem_support_iff.mp hp]

theorem support_shift [IsDomain R] (Q : Powers R) (d : Point) (g : Poly R) :
    (shift Q d g).coeff.support = g.coeff.support := by
  classical
  ext p
  simp only [Finsupp.mem_support_iff, coeff_shift]
  rw [mul_ne_zero_iff]
  exact and_iff_left (Q.ne_zero _)

theorem shift_fixed (Q : Powers R) (d : Point) (g : Poly R)
    (hg : ∀ p ∈ g.coeff.support, wt d p = 0) : shift Q d g = g := by
  ext p
  rw [coeff_shift]
  by_cases hp : p ∈ g.coeff.support
  · rw [hg p hp, Q.zero, mul_one]
  · simp [Finsupp.notMem_support_iff.mp hp]

/-- The bracket is additive in its second argument. -/
noncomputable def bracket (Q : Powers R) (d : Point) (P : Poly R) : Poly R →+ Poly R where
  toFun := fun g => P * shift Q d g - g * shift Q d P
  map_zero' := by simp
  map_add' := fun g h => by simp only [map_add]; ring

theorem bracket_apply (Q : Powers R) (d : Point) (P g : Poly R) :
    bracket Q d P g = P * shift Q d g - g * shift Q d P := rfl

@[simp] theorem bracket_self (Q : Powers R) (d : Point) (P : Poly R) :
    bracket Q d P P = 0 := sub_self _

theorem bracket_mul_fixed (Q : Powers R) (d : Point) (P b g : Poly R)
    (hb : shift Q d b = b) : bracket Q d P (b * g) = b * bracket Q d P g := by
  simp only [bracket_apply, map_mul, hb]
  ring

end TauNewton.W

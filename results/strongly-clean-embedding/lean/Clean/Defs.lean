import Mathlib.LinearAlgebra.Dual.Lemmas

/- Products of endomorphisms act right to left. -/
namespace Clean
open Module
universe u v

def SC {R : Type*} [Ring R] (a : R) : Prop :=
  ∃ e : R, e * e = e ∧ e * a = a * e ∧ IsUnit (a - e)

def StableOne (R : Type*) [Ring R] : Prop :=
  ∀ a b p q : R, a * p + b * q = 1 → ∃ c d : R, (a + b * c) * d = 1

variable (K : Type u) [Field K]

def Step : Prop :=
  ∀ (R : Type (max u v)) [Ring R] [Algebra K R],
    ∃ (S : Type (max u v)) (_ : Ring S) (_ : Algebra K S) (f : R →ₐ[K] S),
      Function.Injective f ∧ ∀ a, SC (f a)

def Extension : Prop :=
  ∀ (R : Type v) [Ring R] [Algebra K R],
    ∃ (S : Type (max u v)) (_ : Ring S) (_ : Algebra K S) (f : R →ₐ[K] S),
      Function.Injective f ∧ ∀ a : S, SC a

def Bad : Prop :=
  ∃ (S : Type u) (_ : Ring S) (_ : Algebra K S),
    (∀ a : S, SC a) ∧ (∃ x y : S, x*y = 1 ∧ y*x ≠ 1) ∧ ¬StableOne S

def DualClean : Prop :=
  ∀ (V : Type v) [AddCommGroup V] [Module K V] (T : End K V), SC T.dualMap

structure Inputs : Prop where
  dual : DualClean.{u, max u v} K
  embed : DualClean.{u, max u v} K → Step.{u,v} K
  iterate : Step.{u,v} K → Extension.{u,max u v} K
  shifts : Extension.{u,u} K → Bad K

theorem main_of_inputs (h : Inputs.{u,u} K) : Extension.{u,u} K ∧ Bad K :=
  let g := h.iterate (h.embed h.dual)
  ⟨g, h.shifts g⟩

end Clean

namespace Clean

/-- Comparison with the sum-of-commuting-elements definition. -/
theorem sc_iff {R : Type*} [Ring R] (x : R) :
    SC x ↔ ∃ e u : R, e * e = e ∧ IsUnit u ∧ e * u = u * e ∧ x = e + u := by
  constructor
  · rintro ⟨e,he,hc,hu⟩
    exact ⟨e,x-e,he,hu,by rw [mul_sub,sub_mul,hc],(add_sub_cancel _ _).symm⟩
  · rintro ⟨e,u,he,hu,hc,rfl⟩
    exact ⟨e,he,by rw [mul_add,add_mul,hc],by rwa [add_sub_cancel_left]⟩
end Clean

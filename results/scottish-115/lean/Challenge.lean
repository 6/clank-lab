import Scottish115

/-!
Compare the three conclusions directly with Mathlib's notions of
homeomorphism, iteration, density and the usual Euclidean topology.
The two maps in the first example are chosen separately.
-/

namespace Challenge

abbrev Space := EuclideanSpace ℝ (Fin 3)
abbrev Punctured := {x : Space // x ≠ 0}
abbrev Sphere := ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

variable {X : Type*} [TopologicalSpace X]

def orbit (f : X ≃ₜ X) (x : X) : Set X :=
  {y | ∃ n : ℕ, (f : X → X)^[n] x = y ∨ (f.symm : X → X)^[n] x = y}

example : (∃ f : Space ≃ₜ Space, ∀ x, Dense (orbit f x)) ∧
    (∃ f : Punctured ≃ₜ Punctured, ∀ x, Dense (orbit f x)) :=
  Scottish115.scottish115

example : ∃ g : Space ≃ₜ Space, g 0 = 0 ∧ (∀ x, x ≠ 0 → Dense (orbit g x)) ∧
    ∃ f : Punctured ≃ₜ Punctured,
      (∀ x, (f x).val = g x.val) ∧ ∀ x, Dense (orbit f x) :=
  Scottish115.fixed_origin

example : ∀ p q : Sphere, ∃ g : Sphere ≃ₜ Sphere, g p = p ∧ g q = q ∧
    ∀ x, x ≠ p → x ≠ q → Dense (orbit g x) :=
  Scottish115.sphere

-- Both directions of time, including the common starting point.
example (f : X ≃ₜ X) (x : X) : x ∈ orbit f x := ⟨0, Or.inl rfl⟩
example (f : X ≃ₜ X) (x : X) : f x ∈ orbit f x := ⟨1, Or.inl rfl⟩
example (f : X ≃ₜ X) (x : X) : f.symm x ∈ orbit f x := ⟨1, Or.inr rfl⟩

end Challenge

import Clean.Dual
import Clean.Embedding
import Clean.Tower
import Clean.Shifts

namespace Clean
universe u v
variable (K : Type u) [Field K]

theorem inputs : Inputs.{u,v} K :=
  ⟨dual_clean K, embedStep K, iterateStep, shiftBad K⟩

/-- A simultaneous extension, allowing even a smaller universe for the algebra. -/
theorem bergman : Extension.{u,v} K := by
  intro R _ _
  have H := inputs.{u,v} K
  obtain ⟨S,s,a,f,hf,sc⟩ := H.iterate (H.embed H.dual) (Module.End K (Module.Dual K R))
  exact ⟨S,s,a,f.comp (rightDual K R),hf.comp (rightDual_inj K R),sc⟩

theorem nicholson : Bad K := (main_of_inputs K (inputs K)).2

end Clean

namespace Clean
universe u v

/-- Bergman's element question, in the commuting sum formulation. -/
theorem bergman_element (K : Type u) [Field K] (R : Type v) [Ring R] [Algebra K R] (x : R) :
    ∃ (S : Type (max u v)) (_ : Ring S) (_ : Algebra K S) (f : R →ₐ[K] S),
      Function.Injective f ∧ ∃ e a : S, e * e = e ∧ IsUnit a ∧ e * a = a * e ∧ f x = e + a := by
  obtain ⟨S,r,b,f,hf,h⟩ := bergman K R
  exact ⟨S,r,b,f,hf,(sc_iff _).mp (h _)⟩

/-- An unconditional counterexample. The same pair obstructs stable range one. -/
theorem counterexample :
    ∃ (S : Type) (_ : Ring S),
      (∀ z : S, ∃ e a : S, e * e = e ∧ IsUnit a ∧ e * a = a * e ∧ z = e + a) ∧
      (∃ x y : S, x * y = 1 ∧ y * x ≠ 1) ∧ ¬StableOne S := by
  obtain ⟨S,r,_,h,h'⟩ := nicholson ℚ
  exact ⟨S,r,fun z => (sc_iff z).mp (h z),h'⟩

end Clean

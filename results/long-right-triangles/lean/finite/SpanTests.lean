import Interp
import Rational
open Complex
namespace Graham.Axes


theorem axis_nonempty (E : Subfield ℂ) (hI : Complex.I ∈ E)
    (a : ℂ) (ha : UnitIn E a) : Nonempty (Axis E a) := by
  obtain ⟨w, hu, hs⟩ := Interp.tests E hI a ha.1 ha.2
  exact ⟨⟨w, fun m n _ => hu m n, fun s h => (hs s h).1, fun s h => (hs s h).2⟩⟩

#print axioms axis_nonempty

/-- The assignment is
defined only on the selected finite set and may vary arbitrarily. -/
theorem spanning {J : Type} [Finite J] [Nonempty J] {E : Subfield ℂ}
    (hi : I ∈ E) (q : J → ℂ) (hq : ∀ j, UnitIn E (q j)) :
    ∃ S : Finset {z // UnitIn E z}, ∀ f : S → J,
      let V := Submodule.span ℚ (Set.range fun s : S => q (f s) * s.val.val)
      (1 : ℂ) ∈ V ∧ I ∈ V := by
  classical
  obtain ⟨S,h⟩ := finite_tests hi hq (fun j => Classical.choice (axis_nonempty E hi _ (hq j)))
  refine ⟨S,fun f => ?_⟩
  let g (z : {z // UnitIn E z}) := if h : z ∈ S then f ⟨z,h⟩ else Classical.arbitrary J
  have inc : (fun z => z.val * q (g z)) '' (S : Set {z // UnitIn E z}) ⊆
      Set.range (fun s : S => q (f s) * s.val.val) := by
    rintro _ ⟨z,hz,rfl⟩
    exact ⟨⟨z,hz⟩,by simp [g,show z ∈ S from hz,mul_comm]⟩
  exact ⟨Submodule.span_mono inc (h g).1,Submodule.span_mono inc (h g).2⟩

#print axioms spanning
end Graham.Axes

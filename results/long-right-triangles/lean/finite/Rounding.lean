import Sites
import RoundGrid
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real


namespace Graham
open TriangleRound TriangleRound.Law Complex

/-- The ordered choice is Borel on the entire ambient space. -/
theorem measurable_choice : Measurable (Law.choose (R := ℝ)) := by
  unfold Law.choose
  repeat' first | apply Measurable.ite | apply measurable_const
  all_goals
    repeat' first | apply MeasurableSet.inter | apply measurableSet_le | apply measurableSet_lt | fun_prop
  · change MeasurableSet {a : Fin 3 → ℝ | 4 * a 0 < 1}
    apply measurableSet_lt <;> fun_prop
  · change MeasurableSet {a : Fin 3 → ℝ | a 0 ≤ a 1}
    apply measurableSet_le <;> fun_prop
  · change MeasurableSet {a : Fin 3 → ℝ | a 0 ≤ a 2}
    apply measurableSet_le <;> fun_prop
  · change MeasurableSet {a : Fin 3 → ℝ | 4 * a 1 < 1}
    apply measurableSet_lt <;> fun_prop
  · change MeasurableSet {a : Fin 3 → ℝ | a 1 ≤ a 2}
    apply measurableSet_le <;> fun_prop

variable {Ω : Type} {E : Subfield ℂ}

/-- The two signs supply the four constraints. Only values on E are used.
The sample space may be restricted to a common conull set first. -/
theorem rectangle_rule (L : Law Ω E ℝ) {z : E} {h : ℝ}
    (hz : (z:ℂ) = I * h) (hh : h ≠ 0)
    (avoid : ∀ (a s : E), ‖(s:ℂ)‖ = 1 → ∀ w : E, w = z ∨ w = -z →
      ∀ ω, L.lab a ω = L.lab (a+s) ω → L.lab a ω ≠ L.lab (a+w*s) ω)
    (half : ∀ (a s : E), ‖(s:ℂ)‖ = 1 → ∀ w : E, w = z ∨ w = -z →
      ∀ c, 2 * L.p a c = 1 → 2 * L.p (a+s) c = 1 → 2 * L.p (a+w*s) c ≠ 1)
    (x t : E) (ht : ‖(t:ℂ)‖ = 1) :
    Clean L.rounded x (x+t) (x+z*t) (x+t+z*t) := by
  let g (i j : ℤ) := x + (i + j*z)*t
  have right (i j : ℤ) : g (i+1) j = g i j + t := by unfold g; push_cast; ring
  have up (i j : ℤ) : g i (j+1) = g i j + z*t := by unfold g; push_cast; ring
  have neg : ‖((-t:E):ℂ)‖ = 1 := by simpa
  have four (R : E → E → E → Prop)
      (both : ∀ (a s : E), ‖(s:ℂ)‖ = 1 → ∀ w : E, w = z ∨ w = -z → R a (a+s) (a+w*s))
      (a : E) :
      R a (a+t) (a+z*t) ∧ R (a+t) a (a+t+z*t) ∧
      R (a+z*t) (a+t+z*t) a ∧ R (a+t+z*t) (a+z*t) (a+t) := by
    refine ⟨both _ t ht _ (.inl rfl),?_,?_,?_⟩
    · convert both (a+t) (-t) neg _ (.inr rfl) using 1 <;> ring
    · convert both (a+z*t) t ht _ (.inr rfl) using 1 <;> ring
    · convert both (a+t+z*t) (-t) neg _ (.inl rfl) using 1 <;> ring
  have grid : L.OnGrid g := by
    constructor
    · intro i j k l eq
      apply Prod.mk.inj
      apply distinct_sites x t ht hh
      simpa [g,hz,mul_assoc] using congrArg (fun a : E => (a:ℂ)) eq
    · intro i j ω
      rw [up,up,right]
      have := four (fun a b c => L.lab a ω = L.lab b ω → L.lab a ω ≠ L.lab c ω)
        (fun a s hs w hw => avoid a s hs w hw ω) (g i j)
      unfold Clean
      grind
    · intro i j c
      dsimp only
      rw [up,up,right]
      have := four (fun a b d => 2 * L.p a c = 1 → 2 * L.p b c = 1 → 2 * L.p d c ≠ 1)
        (fun a s hs w hw => half a s hs w hw c) (g i j)
      grind
  simpa only [up,right,show g 0 0 = x by simp [g]] using grid.round 0 0

#print axioms measurable_choice
#print axioms rectangle_rule
end Graham

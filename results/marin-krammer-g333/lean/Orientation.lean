import Marking

/- Change path order without reversing the local circle. -/
namespace Marin.Paths
open Rigidity
noncomputable section

def flipT : Fin 4 → Fin 4 := ![0,1,3,2]

def revWord (w : Word) : Word := w.reverse.map fun l => (flipT l.1,l.2)

lemma revWord_append (u v) : revWord (u ++ v) = revWord v ++ revWord u := by
  simp [revWord]

lemma revWord_rel {u v} (h : Relator u v) : WordCongr (revWord u) (revWord v) := by
  cases h with
  | cancel i b =>
    cases b
    · exact .rel (.cancel (flipT i) true)
    · exact .rel (.cancel (flipT i) false)
  | braid i hi =>
    exact .rel (.braid (flipT i) (by revert hi; fin_cases i <;> decide))
  | eqVU => exact .trans (.symm (.rel .eqTV)) (.rel .eqVU)
  | eqTV => exact .symm (.rel .eqTV)

lemma revWord_congr {u v} (h : WordCongr u v) : WordCongr (revWord u) (revWord v) := by
  induction h with
  | rel h => exact revWord_rel h
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ h k => exact .trans h k
  | append _ _ h k => rw [revWord_append,revWord_append]; exact .append k h

def opposite : Braid → Braid := Quotient.lift (fun w => Braid.ofWord (revWord w))
  (fun _ _ h => Braid.ofWord_eq_iff.mpr (revWord_congr h))

lemma opposite_mul (x y) : opposite (x*y) = opposite y * opposite x := by
  refine Quotient.inductionOn₂ x y fun u v => ?_
  exact congrArg Braid.ofWord (revWord_append u v)

lemma opposite_twice : Function.Involutive opposite := by
  intro x
  refine Quotient.inductionOn x fun w => congrArg Braid.ofWord ?_
  change revWord (revWord w) = w
  induction w with
  | nil => rfl
  | cons a w ih =>
    change revWord (revWord ([a] ++ w)) = _
    rw [revWord_append,revWord_append,ih]
    rcases a with ⟨i,b⟩
    fin_cases i <;> rfl

/-- A presentation in chronological order gives a marking with Mathlib's
order. The positive S is fixed and the subscripts on T are negated mod 3. -/
theorem of_chronological {r : Root} (q : Braid → B r)
    (sur : Function.Surjective q) (rev : ∀ a b, q (a*b) = q b * q a)
    (s : ∃ x : B r, x * q (generators 0) * x⁻¹ = generator r 0) : Marked r := by
  have one : q 1 = 1 := by
    apply mul_left_cancel (a := q 1)
    rw [← rev,one_mul,mul_one]
  let p : Braid →* B r := {
    toFun := fun a => q (opposite a)
    map_one' := one
    map_mul' := fun a b => by rw [opposite_mul,rev] }
  exact ⟨p,sur.comp opposite_twice.surjective,s⟩

#print axioms of_chronological
end
end Marin.Paths

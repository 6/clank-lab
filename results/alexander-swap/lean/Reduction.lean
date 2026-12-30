import Std

/-!
D ranges over the connected alternating diagrams of one
fixed oriented link. A move records the absolute Alexander coefficients
of the result in ascending order, starting with the first nonzero term.
-/

namespace Swaps

abbrev Coeffs := List Int

def interior (a b : Coeffs) : Coeffs :=
  ((List.zipWith (· - ·) a b).drop 1).take (a.length - 2)

/-- Necessary for a trapezoid of the specified full interior span.
For a degenerate plateau this permits equality at every step. -/
def Rises (c : Coeffs) : Prop :=
  ∀ i : Nat, i < c.length / 2 → c[i]?.getD 0 ≤ c[i+1]?.getD 0

structure Model (D : Type) where
  std : D
  reduced : D → Prop
  view : D → D → Prop
  flype : D → D → Prop
  crossings : D → Nat
  cpx : D → Nat
  alex : Coeffs
  move : D → Coeffs → Prop

inductive Reached {D : Type} (m : Model D) : D → Prop
  | base : Reached m m.std
  | step {d e : D} : Reached m d → m.flype d e → Reached m e

def Claim {D : Type} (m : Model D) : Prop :=
  (∀ d, 0 < m.cpx d) ∧
  ¬ ∃ d b, (∀ e, m.cpx d ≤ m.cpx e) ∧ m.move d b ∧ Rises (interior m.alex b)

/-- "view std d" permits spherical isotopy, change of viewpoint and
global reversal. Include planar isotopy among the flype steps. -/
structure Inputs {D : Type} (m : Model D) (a : Coeffs) (bs : List Coeffs) : Prop where
  stdCpx : m.cpx m.std = 4
  original : m.alex = a
  images : ∀ b, m.move m.std b → b ∈ bs
  obstruction : ∀ b ∈ bs, ¬ Rises (interior a b)
  flyping : ∀ d, m.reduced d → Reached m d
  refl : m.view m.std m.std
  rigid : ∀ d e, m.view m.std d → m.flype d e → m.view m.std e
  viewCpx : ∀ d, m.view m.std d → m.cpx d = m.cpx m.std
  viewMoves : ∀ d b, m.view m.std d → m.move d b → m.move m.std b
  smooth : ∀ d, ¬ m.reduced d → ∃ e, m.crossings e < m.crossings d ∧
    m.cpx e ≤ m.cpx d ∧ (m.cpx e = m.cpx d → ∀ b, m.move d b → m.move e b)

variable {D : Type} {m : Model D} {a : Coeffs} {bs : List Coeffs}

theorem normalize (h : Inputs m a bs) (d : D) :
    4 ≤ m.cpx d ∧ (m.cpx d = 4 → ∀ b, m.move d b → b ∈ bs) := by
  induction d using (measure m.crossings).wf.induction with
  | h d ih =>
    by_cases red : m.reduced d
    · have v : m.view m.std d := by
        have r := h.flyping d red
        clear ih red
        induction r with
        | base => exact h.refl
        | step _ f h' => exact h.rigid _ _ h' f
      exact ⟨Nat.le_of_eq (h.stdCpx.symm.trans (h.viewCpx d v).symm),
        fun _ b t => h.images b (h.viewMoves d b v t)⟩
    · obtain ⟨e, lt, le, keep⟩ := h.smooth d red
      obtain ⟨low, eval⟩ := ih e lt
      exact ⟨Nat.le_trans low le, fun eq b t =>
        eval (by omega) b (keep (by omega) b t)⟩

theorem main_of_inputs (h : Inputs m a bs) : Claim m := by
  constructor
  · exact fun d => Nat.lt_of_lt_of_le (by decide : 0 < 4) (normalize h d).1
  · rintro ⟨d,b,minimal,mv,ok⟩
    have le := minimal m.std
    rw [h.stdCpx] at le
    obtain ⟨low, eval⟩ := normalize h d
    rw [h.original] at ok
    exact h.obstruction b (eval (Nat.le_antisymm le low) b mv) ok

def original : Coeffs := [1,7,24,51,82,109,126,131,126,109,82,51,24,7,1]
def first : Coeffs := [1,6,19,38,59,79,95,101,95,79,59,38,19,6,1]
def second : Coeffs := [1,6,19,39,63,86,103,109,103,86,63,39,19,6,1]
def third : Coeffs := [1,6,19,38,60,82,99,105,99,82,60,38,19,6,1]
def choices := [first, second, third]

theorem valley : ∀ b ∈ choices, ¬ Rises (interior original b) := by
  intro b hb ok
  simp only [choices, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl <;>
    have bad := ok 5 (by decide) <;> revert bad <;> decide

end Swaps

import Mathlib.Computability.RE
import Mathlib.Computability.StateTransition

/-! Patterns, their languages and two-counter machines. -/

namespace EPattern

/-- A pattern over the terminal alphabet `α`: a word in terminals and variables. -/
abbrev Pattern (α : Type) := List (α ⊕ ℕ)

/-- Replace every variable `n` by the word `σ n`, keeping terminals. -/
def subst {α : Type} (σ : ℕ → List α) (p : Pattern α) : List α :=
  p.flatMap (Sum.elim (fun a => [a]) σ)

/-- The erasing pattern language: all substitution instances, empty words allowed. -/
def language {α : Type} (p : Pattern α) : Set (List α) :=
  Set.range fun σ : ℕ → List α => subst σ p

/-- `(c, none)` increments counter `c` and advances. `(c, some j)` decrements counter `c`
and jumps to `j` if it is positive, and otherwise advances. Counter `false` is the first. -/
abbrev Machine := List (Bool × Option ℕ)

/-- Instruction address and the values of the two counters. -/
abbrev Config := ℕ × ℕ × ℕ

/-- One step. There is no step from an address without an instruction. -/
def step (M : Machine) (c : Config) : Option Config :=
  match M[c.1]?, c with
  | none, _ => none
  | some (false, none), (i, a, b) => some (i + 1, a + 1, b)
  | some (true, none), (i, a, b) => some (i + 1, a, b + 1)
  | some (false, some _), (i, 0, b) => some (i + 1, 0, b)
  | some (false, some j), (_, a + 1, b) => some (j, a, b)
  | some (true, some _), (i, a, 0) => some (i + 1, a, 0)
  | some (true, some j), (_, a, b + 1) => some (j, a, b)

/-- The machine halts from `c`: Mathlib's evaluation of `step M`, which repeats the step until
there is none, is defined at `c`. -/
def Halts (M : Machine) (c : Config) : Prop := (StateTransition.eval (step M) c).Dom

theorem Halts.stop {M : Machine} {c : Config} (h : step M c = none) : Halts M c :=
  Part.dom_iff_mem.mpr ⟨c, StateTransition.mem_eval.mpr ⟨.refl, h⟩⟩

theorem Halts.more {M : Machine} {c d : Config} (h : step M c = some d) (hd : Halts M d) :
    Halts M c := by
  obtain ⟨b, hb⟩ := Part.dom_iff_mem.mp hd
  obtain ⟨h1, h2⟩ := StateTransition.mem_eval.mp hb
  exact Part.dom_iff_mem.mpr ⟨b, StateTransition.mem_eval.mpr ⟨.head h h1, h2⟩⟩

end EPattern

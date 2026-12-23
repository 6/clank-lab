import EPattern.Paper

/-! # Equivalence of erasing pattern languages is undecidable

The definitions `Pattern`, `subst`, `language`, `Machine`, `Config`, `step` and `Halts` are in
`EPattern/Defs.lean`. The examples below test them on small inputs. The numbered statements of the
paper are in `EPattern/Paper.lean`. Nothing here uses an axiom beyond Lean's standard three: the
undecidability of halting, a cited theorem, is the hypothesis `halting`. -/

namespace Challenge
open EPattern

/-- Two fixed letters: no computable function decides equality of languages of nonempty patterns. -/
theorem binary
    (halting : ¬ ComputablePred fun i : List (Bool × Option ℕ) × ℕ × ℕ × ℕ =>
      (StateTransition.eval (step i.1) i.2).Dom) :
    ¬ ∃ f : List (Fin 2 ⊕ ℕ) × List (Fin 2 ⊕ ℕ) → Bool, Computable f ∧
      ∀ p q, p ≠ [] → q ≠ [] →
        (f (p, q) = true ↔
          (Set.range fun σ : ℕ → List (Fin 2) => p.flatMap (Sum.elim (fun a => [a]) σ)) =
          (Set.range fun σ : ℕ → List (Fin 2) => q.flatMap (Sum.elim (fun a => [a]) σ))) :=
  binary_equivalence_undecidable halting

/-- The alphabet size is part of the input. -/
theorem uniform
    (halting : ¬ ComputablePred fun i : List (Bool × Option ℕ) × ℕ × ℕ × ℕ =>
      (StateTransition.eval (step i.1) i.2).Dom) :
    ¬ ∃ f : ℕ × List (ℕ ⊕ ℕ) × List (ℕ ⊕ ℕ) → Bool, Computable f ∧
      ∀ k, 2 ≤ k → ∀ p q : List (Fin k ⊕ ℕ), p ≠ [] → q ≠ [] →
        (f (k, p.map (Sum.map Fin.val id), q.map (Sum.map Fin.val id)) = true ↔
          (Set.range fun σ : ℕ → List (Fin k) => p.flatMap (Sum.elim (fun a => [a]) σ)) =
          (Set.range fun σ : ℕ → List (Fin k) => q.flatMap (Sum.elim (fun a => [a]) σ))) :=
  uniform_equivalence_undecidable halting

/-- The reduction itself, which does not use the cited theorem. -/
theorem reduction (M : Machine) (c : Config) :
    P (M, c) ≠ [] ∧ Q (M, c) ≠ [] ∧ (language (P (M, c)) = language (Q (M, c)) ↔ ¬ Halts M c) :=
  ⟨P_ne_nil _, Q_ne_nil _, language_eq_iff _⟩

theorem effective : Primrec P ∧ Primrec Q := ⟨P_primrec, Q_primrec⟩

/-- info: 'Challenge.binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms binary
/-- info: 'Challenge.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms uniform
/-- info: 'Challenge.reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms reduction
/-- info: 'Challenge.effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms effective
/-- info: 'EPattern.Paper.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Paper.main
/-- info: 'EPattern.Paper.corollary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Paper.corollary
/-- info: 'EPattern.Paper.border' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Paper.border
/-- info: 'EPattern.Paper.errors' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Paper.errors
/-- info: 'EPattern.Paper.cover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Paper.cover
/-- info: 'EPattern.Paper.separate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Paper.separate
/-- info: 'EPattern.Paper.align' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Paper.align
/-- info: 'EPattern.Paper.switch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Paper.switch
/-- info: 'EPattern.Paper.select' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Paper.select
/-- info: 'EPattern.Paper.copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Paper.copy
/-- info: 'EPattern.Paper.similar_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Paper.similar_shape
/-- info: 'EPattern.Paper.similar_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Paper.similar_map
/-- info: 'EPattern.Paper.similar_undecidable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Paper.similar_undecidable

/-! ### Small tests of the definitions -/

-- The machine `[dec₀ 4, inc₀, dec₀ 0]` of Dudenhefner's Example 3.
def example3 : Machine := [(false, some 4), (false, none), (false, some 0)]
example : step example3 (0, 0, 7) = some (1, 0, 7) := rfl
example : step example3 (1, 0, 7) = some (2, 1, 7) := rfl
example : step example3 (2, 1, 7) = some (0, 0, 7) := rfl
example : step example3 (0, 3, 7) = some (4, 2, 7) := rfl
example : step example3 (4, 2, 7) = none := rfl
example : Halts example3 (0, 3, 7) := .more (d := (4, 2, 7)) rfl (.stop rfl)
example : step [(true, none), (true, some 5)] (0, 2, 0) = some (1, 2, 1) := rfl
example : step [(true, none), (true, some 5)] (1, 2, 1) = some (5, 2, 0) := rfl
example : step [(true, none), (true, some 5)] (1, 2, 0) = some (2, 2, 0) := rfl

-- `x 0 x` generates `0` (erasing `x`) and `101`, but not the empty word.
def x0x : Pattern (Fin 2) := [.inr 0, .inl 0, .inr 0]
example : [0] ∈ language x0x := ⟨fun _ => [], rfl⟩
example : [1, 0, 1] ∈ language x0x := ⟨fun _ => [1], rfl⟩
example : [] ∉ language x0x := by
  rintro ⟨σ, h⟩; have := congrArg List.length h; simp [subst, x0x] at this

-- `x a y a` and `x y a z a` are similar, `x a a` is not similar to them.
example : Paper.shape [.inr 0, .inl 0, .inr 1, .inl 0] =
    Paper.shape [.inr 0, .inr 1, .inl 0, .inr 2, .inl 0] := by decide
example : Paper.shape [.inr 0, .inl 0, .inr 1, .inl 0] ≠
    Paper.shape [.inr 0, .inl 0, .inl 0] := by decide

end Challenge

/-!
# Boolean combinations of deterministic top-down tree languages: definitions and the decidability statement

The definitions follow section 2 of C. Löding and W. Thomas, *On the Boolean closure of deterministic top-down tree
automata* (arXiv 2401.06596). This file proves nothing.

* The input `A : BottomUp rk` is any deterministic bottom-up automaton. It needn't be minimal, and may have states that no
  tree reaches and different states that no context separates.
* `BoolClosure` puts no bound on the number of top-down automata that are combined.
* `Decides d` is a statement about a *given* function `d`. (That *some* Boolean function answers a question correctly
  is true for every question, by excluded middle.) It is proved for the program `decideClosure` of `Procedure.lean`,
  whose definition doesn't use the axiom of choice and takes the alphabet and the automaton as its only arguments.
-/
namespace DTD

/-- Trees over the ranked alphabet with symbols `S` and ranks `rk`. A symbol of rank 0 is a constant and makes a
tree without children. With no constants there are no trees. -/
inductive Tree {S : Type} (rk : S → Nat) where
  | node (f : S) (children : Fin (rk f) → Tree rk) : Tree rk

/-- A tree language. -/
abbrev Lang {S : Type} (rk : S → Nat) := Tree rk → Prop

/-- Deterministic bottom-up tree automaton with states `Fin n`. For a constant, `step` has no state arguments. -/
structure BottomUp {S : Type} (rk : S → Nat) where
  n : Nat
  step : (f : S) → (Fin (rk f) → Fin n) → Fin n
  final : Fin n → Bool

/-- The state reached at the root. -/
def BottomUp.run {S : Type} {rk : S → Nat} (A : BottomUp rk) : Tree rk → Fin A.n
  | .node f c => A.step f (fun i => A.run (c i))

/-- The language of a bottom-up automaton. -/
def BottomUp.lang {S : Type} {rk : S → Nat} (A : BottomUp rk) : Lang rk := fun t => A.final (A.run t) = true

/-- Regular tree languages. -/
def Regular {S : Type} {rk : S → Nat} (L : Lang rk) : Prop := ∃ A : BottomUp rk, L = A.lang

/-- Deterministic top-down tree automaton (DTDA). `down q f i` is the state sent to child `i` (the source's `δ_i`, `i ≥ 1`).
`out q a` is the source's `δ_0 : Q × Σ_0 → Q`; only its values at constants `a` are ever used. -/
structure TopDown {S : Type} (rk : S → Nat) where
  n : Nat
  start : Fin n
  down : Fin n → (f : S) → Fin (rk f) → Fin n
  out : Fin n → S → Fin n
  final : Fin n → Bool

/-- `M.Reached t q p`: started in `q` at the root of `t`, `M` reaches `p` at the outer frontier
(`p ∈ δ_M(q, t)` in the source). -/
def TopDown.Reached {S : Type} {rk : S → Nat} (M : TopDown rk) : Tree rk → Fin M.n → Fin M.n → Prop
  | .node f c, q, p => (rk f = 0 ∧ p = M.out q f) ∨ ∃ i, M.Reached (c i) (M.down q f i) p

/-- A tree is accepted when *all* states reached at the outer frontier are final. -/
def TopDown.lang {S : Type} {rk : S → Nat} (M : TopDown rk) : Lang rk :=
  fun t => ∀ p, M.Reached t M.start p → M.final p = true

/-- The Boolean closure of the class of DTDA languages. Complements are within all trees over the alphabet.
(The empty union and intersection are `L ∩ Lᶜ` and `L ∪ Lᶜ`.) -/
inductive BoolClosure {S : Type} {rk : S → Nat} : Lang rk → Prop where
  | base (M : TopDown rk) : BoolClosure M.lang
  | compl {L} : BoolClosure L → BoolClosure (fun t => ¬ L t)
  | union {L L'} : BoolClosure L → BoolClosure L' → BoolClosure (fun t => L t ∨ L' t)
  | inter {L L'} : BoolClosure L → BoolClosure L' → BoolClosure (fun t => L t ∧ L' t)

/-- The type of a decision procedure: number of symbols, ranks, bottom-up automaton ↦ answer. -/
abbrev Procedure := (s : Nat) → (rk : Fin s → Nat) → BottomUp rk → Bool

/-- The statement to prove, for an explicit computable `d`. -/
def Decides (d : Procedure) : Prop :=
  ∀ (s : Nat) (rk : Fin s → Nat) (A : BottomUp rk), d s rk A = true ↔ BoolClosure A.lang

end DTD

import Mathlib

/-!
# ET0L languages and word problems

The definitions follow Ciobanu, Elder and Ferov, *Applications of L systems to group theory*,
Definition 1: finitely many tables, each a finite set of rules, a finite set of axioms, and all
occurrences rewritten at once with independent choices.
-/

namespace Et0l

/-- An ET0L system with terminal alphabet `A` and further symbols `V`.
`tables` is a finite list of finite tables. A table is a finite set of rules `(c, w)`. -/
structure System (A V : Type*) where
  tables : List (Finset ((A ⊕ V) × List (A ⊕ V)))
  /-- every table has a rule for every symbol (the source supplies `c → c` where none is given) -/
  total : ∀ t ∈ tables, ∀ c, ∃ y, (c, y) ∈ t
  axioms : Finset (List (A ⊕ V))

/-- One parallel step with the table `t`: every occurrence is rewritten by a rule of `t`. -/
def Step {S : Type*} (t : Finset (S × List S)) (u v : List S) : Prop :=
  ∃ ys : List (List S), List.Forall₂ (fun c y => (c, y) ∈ t) u ys ∧ v = ys.flatten

/-- Successive steps with a list of tables. -/
def Steps {S : Type*} : List (Finset (S × List S)) → List S → List S → Prop
  | [], u, v => u = v
  | t :: ts, u, v => ∃ w, Step t u w ∧ Steps ts w v

/-- The language of a system. -/
def System.language {A V : Type*} (H : System A V) : Set (List A) :=
  {w | ∃ u ∈ H.axioms, ∃ ts : List (Finset ((A ⊕ V) × List (A ⊕ V))),
    (∀ t ∈ ts, t ∈ H.tables) ∧ Steps ts u (w.map Sum.inl)}

/-- A language over `A` is ET0L if some system with finitely many further symbols generates it.
The universe of the further symbols does not matter, so they are taken to be `Fin k`. -/
def IsET0L {A : Type*} (L : Set (List A)) : Prop :=
  ∃ (k : ℕ) (H : System A (Fin k)), H.language = L

/-- The value of a word under an assignment of letters. -/
def eval {A G : Type*} [Group G] (φ : A → G) (w : List A) : G := (w.map φ).prod

/-- The word problem: all words with value one. -/
def wordProblem {A G : Type*} [Group G] (φ : A → G) : Set (List A) := {w | eval φ w = 1}

/-- A finite symmetric generating alphabet. -/
structure IsSymmGen {A G : Type*} [Group G] (φ : A → G) : Prop where
  symm : ∀ a, ∃ b, φ b = (φ a)⁻¹
  gen : Subgroup.closure (Set.range φ) = ⊤

/-- A group is virtually free if a subgroup of finite index is a free group. -/
def VirtuallyFree (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H

/-- Word length: the least length of a word with the given value. -/
noncomputable def wlen {A G : Type*} [Group G] (φ : A → G) (g : G) : ℕ :=
  sInf {k | ∃ w : List A, w.length = k ∧ eval φ w = g}

/-- The statement of the main theorem of the paper. It is not proved in these files. -/
def MainStatement : Prop :=
  ∀ (G : Type) [Group G] (k : ℕ) (φ : Fin k → G), IsSymmGen φ →
    (IsET0L (wordProblem φ) ↔ VirtuallyFree G)

end Et0l

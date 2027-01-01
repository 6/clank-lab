/-!
# The criterion for one finite algebra with binary operations: definitions and statement

`F` is the set of binary operations, `A` the finite algebra. Every element of `A` may label a leaf. A letter `(f, d)` is
an operation and the direction taken: `false` is the left child, `true` the right child. This file proves nothing.
-/
namespace OneLayer

inductive Tree (F A : Type) where
  | leaf : A → Tree F A
  | node : F → Tree F A → Tree F A → Tree F A

variable {F A : Type}

/-- Value of a tree in the algebra given by `op`. -/
def val (op : F → A → A → A) : Tree F A → A
  | .leaf a => a
  | .node f l r => op f (val op l) (val op r)

/-- All leaves: the path word from the root, and the leaf label. -/
def entries : Tree F A → List (List (F × Bool) × A)
  | .leaf a => [([], a)]
  | .node f l r =>
      (entries l).map (fun e => ((f, false) :: e.1, e.2)) ++
      (entries r).map (fun e => ((f, true) :: e.1, e.2))

/-- `t` and `t'` show the same set of pairs (state at the leaf, leaf label) for
the top-down automaton with transition function `δ` and start state `s`. -/
def SameType {Q : Type} (δ : Q → F × Bool → Q) (s : Q) (t t' : Tree F A) : Prop :=
  ∀ (q : Q) (a : A),
    (∃ u, (u, a) ∈ entries t ∧ u.foldl δ s = q) ↔
    (∃ u, (u, a) ∈ entries t' ∧ u.foldl δ s = q)

/-- Path-definable: some finite deterministic top-down automaton determines
the value of every tree by the set of pairs (state, label) at its leaves. -/
def Definable (op : F → A → A → A) : Prop :=
  ∃ (n : Nat) (δ : Fin n → F × Bool → Fin n) (s : Fin n),
    ∀ t t' : Tree F A, SameType δ s t t' → val op t = val op t'

/-- One node on the main path, with side value `b`. -/
def side (op : F → A → A → A) : F × Bool → A → A → A
  | (f, false), b => fun x => op f x b
  | (f, true),  b => fun x => op f b x

/-- `Phi op v m`: `m` is the map of the path word `v` for some choice of side
values. Maps compose outermost first. -/
def Phi (op : F → A → A → A) : List (F × Bool) → (A → A) → Prop
  | [], m => m = id
  | γ :: v, m => ∃ b m', Phi op v m' ∧ m = side op γ b ∘ m'

/-- Condition (S). -/
def CondS (op : F → A → A → A) : Prop :=
  ∀ v : List (F × Bool), v ≠ [] → (∀ m, Phi op (v ++ v) m ↔ Phi op v m) →
    ∀ e k k', Phi op v e → Phi op v k → Phi op v k' →
      e ∘ k ∘ k = e ∘ k ∧ e ∘ k ∘ k' = e ∘ k' ∘ k

/-- The leaf entry `(u, a)` occurs in some tree with value in `B`. -/
def Reach (op : F → A → A → A) (B : A → Prop) (u : List (F × Bool)) (a : A) : Prop :=
  ∃ m, Phi op u m ∧ B (m a)

/-- Every tree all of whose entries are reachable from `B` has its value in `B`. -/
def PathClosed (op : F → A → A → A) (B : A → Prop) : Prop :=
  ∀ t : Tree F A, (∀ e, e ∈ entries t → Reach op B e.1 e.2) → B (val op t)

/-- Condition (N). -/
def CondN (op : F → A → A → A) : Prop :=
  ∀ (v w : List (F × Bool)) (γ : F × Bool) (M R : A → A), Phi op v M → Phi op w R →
    (∃ b, M ∘ side op γ b ∘ R = M) →
    PathClosed op (fun b => M ∘ side op γ b ∘ R = M)

/-- The statement to prove, for finite `F` and `A`. -/
def MainStatement : Prop :=
  ∀ (p n : Nat) (op : Fin p → Fin n → Fin n → Fin n),
    Definable op ↔ CondS op ∧ CondN op

end OneLayer

import Speed.Forest
import Speed.Prune
import Speed.Reverse

namespace Forest
open T

def At (b c d : Board) (x i j : Nat) :=
  Glue b c d x ∧ c.live i ∧ b.row i x ∧ d.live j ∧ b.row j x

def Solo (b : Board) (i : Nat) (f : Bool) :=
  (∀ j, b.live j ↔ j = i) ∧
  (if f then ∃ x, ∀ y, b.row i y ↔ y = x else ∀ y, ¬b.row i y)

inductive Piece : Board → Nat → Bool → T → Prop where
  | tip : Solo b i f → Piece b i f tip
  | add : At b c d x i j → Piece c i f a → Piece d j true t →
      Piece b i f (add a t)

def Has : Choices → Host → Prop
  | .nil, _ => False
  | .cons a bs, h => h = a ∨ Has bs h

def SplitAt (b : Board) (x : Nat) (p : Nat → Nat) :=
  Separate (b.take x) p ∧
  ∀ i j, b.live i → b.live j → b.row i x → b.row j x → p i = p j → i = j

def Board.below (b : Board) (p : Nat → Nat) (x j : Nat) :=
  (b.take x).part p (p j)

def Other (b : Board) (i x j : Nat) := b.live j ∧ b.row j x ∧ j ≠ i

inductive View : Board → Nat → Host → Prop where
  | leaf : b.live i → (∀ x, ¬b.row i x) → View b i .leaf
  | more (child : Nat → Host) : b.live i → b.row i x → SplitAt b x p →
      View (b.below p x i) i a →
      (∀ j, Other b i x j → View (b.below p x j) j (child j)) →
      (∀ h, Has bs h ↔ ∃ j, Other b i x j ∧ child j = h) →
      View b i (.more a bs)

def Presents (b : Board) (roots : List Host) :=
  (∀ i, b.live i → ∃ h ∈ roots, View b i h) ∧
  (∀ h ∈ roots, ∃ i, View b i h)

def Real (b : Board) (i : Nat) (f : Bool) (t : T) :=
  ∃ c, Incl c b ∧ Piece c i f t

def Matches : Prop := ∀ b i h, View b i h → ∀ f t,
  (Real b i f t → ∃ u, Keep h f u ∧ SameRoot t u) ∧
  (Keep h f t → Real b i f t)

def Assemble : Prop := ∀ b i t k, Piece b i true t → Built k t → Witness b k
def Orient : Prop := ∀ b k, Witness b k → ∃ i t, Piece b i true t ∧ Built k t

structure Inputs : Prop where
  orient : Orient
  assemble : Assemble
  matchView : Matches

def Claim : Prop := ∀ b roots k, Positive b → Acyclic b → Presents b roots →
    (test roots k = true ↔ Win b (k+1))

theorem main_of_inputs (g : Inputs) : Claim := by
  intro b roots k z a r
  rw [optimize,characterization a z]
  constructor
  · rintro ⟨h,m,t,w,v⟩
    obtain ⟨i,e⟩ := r.2 h m
    obtain ⟨c,l,p⟩ := (g.matchView _ _ _ e _ _).2 w
    exact ⟨c,l,g.assemble c i t k p v⟩
  · rintro ⟨c,l,w⟩
    obtain ⟨i,t,p,v⟩ := g.orient c k w
    have li : c.live i := by
      cases p with
      | tip s => exact (s.1 i).mpr rfl
      | add s _ _ => exact (s.1.cover i).mpr (.inl s.2.1)
    obtain ⟨h,m,e⟩ := r.1 i (l i li).1
    obtain ⟨u,d,q⟩ := (g.matchView _ _ _ e _ _).1 ⟨c,l,p⟩
    exact ⟨h,m,u,d,(q.forget k).mp v⟩

end Forest

import Mathlib

/-!
# Cuts of a graph

The coboundary of a set of vertices, and tight cuts, as in Appendix F of the paper. Then cuts as sets
of edges, with the definitions of M. Hamann, *Generating the cycle space of planar graphs*, Electron.
J. Combin. 22(2) (2015), #P2.34, page 3.
-/

namespace Et0l.Cuts

variable {V : Type*}

/-- The coboundary of a set of vertices: the edges with exactly one end in it. -/
def cob (G : SimpleGraph V) (A : Set V) : Set (Sym2 V) :=
  {e | ∃ u ∈ A, ∃ v ∉ A, G.Adj u v ∧ e = s(u, v)}

/-- A set of vertices is a tight cut if its coboundary is finite and the set and its complement
are nonempty and connected. (`Connected` contains `Nonempty`.) -/
structure Tight (G : SimpleGraph V) (A : Set V) : Prop where
  fin : (cob G A).Finite
  conn : (G.induce A).Connected
  compl : (G.induce Aᶜ).Connected

/-! ## Cuts as sets of edges -/

/-- "A cut `B` is tight if `G - B` consists of two components." -/
def TightCut (G : SimpleGraph V) (B : Set (Sym2 V)) : Prop :=
  (∃ A, B = cob G A) ∧ Nat.card (G.deleteEdges B).ConnectedComponent = 2

/-- Two cuts with the bipartitions `{X₁, Y₁}` and `{X₂, Y₂}` are nested if `X₁ ⊆ X₂`, `X₁ ⊆ Y₂`,
`X₁ ⊇ X₂` or `X₁ ⊇ Y₂`. (Page 3 prints `Y₁` in place of `Y₂`, a misprint: `X₁` and `Y₁` are the two
sides of one cut.) -/
def NestedCuts (G : SimpleGraph V) (B C : Set (Sym2 V)) : Prop :=
  ∃ X₁ X₂, B = cob G X₁ ∧ C = cob G X₂ ∧ (X₁ ⊆ X₂ ∨ X₁ ⊆ X₂ᶜ ∨ X₂ ⊆ X₁ ∨ X₂ᶜ ⊆ X₁)

/-- The sums of finitely many members of `T`. "The sum (over `F₂`) of finitely many cuts in `G` is the
set of those edges that occur in an odd number of these cuts." -/
inductive Sums (T : Set (Set (Sym2 V))) : Set (Sym2 V) → Prop
  | zero : Sums T ∅
  | add {B C} : B ∈ T → Sums T C → Sums T (symmDiff B C)

end Et0l.Cuts

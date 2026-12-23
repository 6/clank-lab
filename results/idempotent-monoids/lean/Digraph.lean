import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Submonoid.Defs
import Mathlib.SetTheory.Cardinal.Finite

/-! Arc-colored digraphs. -/

namespace IdempotentMonoid

/-- A directed graph with vertex set `V` and `K`-colored arcs: one set of arcs
for each color. Loops are allowed. -/
structure ColoredDigraph (V K : Type) where
  arc : K → V → V → Prop

namespace ColoredDigraph
variable {V K : Type} (D : ColoredDigraph V K)

/-- The arcs out of `v`, each given by its color and its head. -/
abbrev Out (v : V) := {p : K × V // D.arc p.1 v p.2}

/-- The arcs into `v`, each given by its color and its tail. -/
abbrev In (v : V) := {p : K × V // D.arc p.1 p.2 v}

/-- The endomorphisms of `D`, the maps `V → V` that send every arc to an arc
of the same color, form a monoid under composition. -/
def End : Submonoid (Function.End V) where
  carrier := {f | ∀ c u v, D.arc c u v → D.arc c (f u) (f v)}
  one_mem' := fun _ _ _ h => h
  mul_mem' := fun hf hg c u v h => hf c _ _ (hg c u v h)

end ColoredDigraph
end IdempotentMonoid

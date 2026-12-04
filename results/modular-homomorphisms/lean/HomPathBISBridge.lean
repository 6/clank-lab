import HomPathQueries
import HomBISBridge

namespace HomHardness.BipartiteInput
open HomTransfer

variable {V : Type} [Fintype V] [DecidableEq V] {H : SimpleGraph V} [DecidableRel H.Adj]

/-- The actual legal path gadget counts designated weighted bipartite independent sets.
Every left and right vertex, including isolated vertices, has a pinned leaf. -/
theorem pathQuery_one_value (p : ℕ) (hH : H.IsAcyclic) {a d : V}
    (h : H.Adj a d) (g : BipartiteInput) :
    Nat.card (PinnedHom
      (simpleGraphRelations (HomPathQueries.gadget g.edgeSet 0))
      (simpleGraphRelations H) (HomPathQueries.pin g.edgeSet 0 a d)) % p =
      weightedBIS p ((H.degree a : ZMod p) - 1) ((H.degree d : ZMod p) - 1) g := by
  rw [← ZMod.val_natCast]
  rw [HomPathQueries.relational_count_one H (ZMod p) hH h g.edgeSet]
  exact weights_eq p _ _ g

/-- The general internal-degree-one path uses the same designated source convention. -/
theorem pathQuery_add_two_value (p : ℕ) (hH : H.IsAcyclic) {a b c d : V}
    (hL : H.Adj a b) (hR : H.Adj c d) (q : H.Walk b c)
    (hp : ((q.cons hL).concat hR).IsPath)
    (hdeg : ∀ z ∈ q.support, (H.degree z : ZMod p) = 1) (g : BipartiteInput) :
    Nat.card (PinnedHom
      (simpleGraphRelations (HomPathQueries.gadget g.edgeSet (q.length + 1)))
      (simpleGraphRelations H) (HomPathQueries.pin g.edgeSet (q.length + 1) a d)) % p =
      weightedBIS p ((H.degree a : ZMod p) - 1) ((H.degree d : ZMod p) - 1) g := by
  rw [← ZMod.val_natCast]
  rw [HomPathQueries.relational_count_add_two H (ZMod p) hH hL hR q hp hdeg g.edgeSet]
  exact weights_eq p _ _ g

end HomHardness.BipartiteInput
#print axioms HomHardness.BipartiteInput.pathQuery_one_value
#print axioms HomHardness.BipartiteInput.pathQuery_add_two_value

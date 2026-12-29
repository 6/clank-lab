import Toronto.Lists
import Toronto.Return
import Toronto.Folding

namespace Toronto
variable {V : Type}

/-- Toronto 2011, Problem 19. One map on nonempty supports works in every
positive arity, for any orientation of a finite tree. -/
theorem main [Finite V] (G : SimpleGraph V) (tree : G.IsTree)
    (arc : V → V → Prop) (orient : ∀ x y, G.Adj x y ↔ arc x y ∨ arc y x)
    (asym : ∀ x y, arc x y → ¬ arc y x)
    (f : V → V → V) (comm : ∀ x y, f x y = f y x) (idem : ∀ x, f x x = x)
    (poly : BinaryPolymorphism arc f) :
    ∃ g : Supports V → V, (∀ x, g ⟨{x},Set.singleton_nonempty x⟩ = x) ∧
      ∀ n : ℕ, ∀ hn : 0 < n, Polymorphism arc (fun x => g (support hn x)) ∧
        IdempotentOp (fun x => g (support hn x)) ∧ TotallySymmetric (fun x => g (support hn x)) := by
  exact main_of_return G tree arc orient asym f comm idem poly
    (fun T => Tree.ret T (Tree.Fold.peel T) (Tree.Fold.extreme T)) Tree.bottom_closed

end Toronto

#print axioms Toronto.main

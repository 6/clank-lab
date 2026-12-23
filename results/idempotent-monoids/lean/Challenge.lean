import Main

/-! The theorem in Mathlib's terms. `G →g G` is Mathlib's type of graph
homomorphisms from `G` to `G`, whose product is composition, and `≃*` is an
isomorphism of monoids. -/

/-- Every finite monoid in which every element is idempotent is the
endomorphism monoid of a finite simple graph of maximum degree 3. -/
theorem idempotent_monoid_degree_three {M : Type*} [Monoid M] [Finite M]
    (idem : ∀ x : M, x * x = x) :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (_ : DecidableRel G.Adj),
      G.maxDegree = 3 ∧ Nonempty (M ≃* (G →g G)) :=
  IdempotentMonoid.exists_graph idem

/-- If such a monoid has more than one element, then no finite simple graph of
maximum degree at most 2 has it as endomorphism monoid. -/
theorem idempotent_monoid_not_degree_two {M : Type*} [Monoid M] [Nontrivial M]
    (idem : ∀ x : M, x * x = x) {W : Type*} [Fintype W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (h : G.maxDegree ≤ 2) : IsEmpty (M ≃* (G →g G)) :=
  IdempotentMonoid.no_graph idem G h

/-- The product in `G →g G` is composition. -/
example {W : Type*} (G : SimpleGraph W) (f g : G →g G) (x : W) : (f * g) x = f (g x) := rfl

/-- info: 'idempotent_monoid_degree_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms idempotent_monoid_degree_three

/-- info: 'idempotent_monoid_not_degree_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms idempotent_monoid_not_degree_two

/-! The lemmas of the paper use the same axioms. -/

/-- info: 'IdempotentMonoid.minimal_congruence_binary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IdempotentMonoid.minimal_congruence_binary

/-- info: 'IdempotentMonoid.exists_layered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IdempotentMonoid.exists_layered

/-- info: 'IdempotentMonoid.ColoredDigraph.exists_twoColor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IdempotentMonoid.ColoredDigraph.exists_twoColor

/-- info: 'IdempotentMonoid.ColoredDigraph.exists_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IdempotentMonoid.ColoredDigraph.exists_graph

/-- info: 'IdempotentMonoid.exists_not_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IdempotentMonoid.exists_not_idempotent

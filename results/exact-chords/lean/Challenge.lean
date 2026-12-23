import Translate

/-! # Cycles with a prescribed number of chords

For every `k ≥ 4` the graphs in which no cycle has exactly `k` chords are `χ`-bounded
(Aboulker and Bousquet, Conjecture 1.2). Everything in the two statements below is Mathlib's:
closed walks, `IsCycle`, `chromaticNumber`, `cliqueNum`, induced subgraphs. A chord of the cycle
`p` is an edge of `G` with both ends on `p` that `p` does not use. -/
namespace ExactChords

universe u

/-- For every `k ≥ 4` there is a function `F` with `χ(G) ≤ F(ω(G))` for every finite graph `G` in
which no cycle has exactly `k` chords. -/
theorem chi_bounded (k : ℕ) (hk : 4 ≤ k) :
    ∃ F : ℕ → ℕ, ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      (∀ (v : V) (p : G.Walk v v), p.IsCycle →
        {e | e ∈ G.edgeSet ∧ (∀ x ∈ e, x ∈ p.support) ∧ e ∉ p.edges}.ncard ≠ k) →
      G.chromaticNumber ≤ F G.cliqueNum := by
  refine ⟨bnd k, fun V _ G h => ?_⟩
  have hno : ¬ HasCyc G k := fun hc => by
    obtain ⟨v, p, hp, hpk⟩ := walk_of_hasCyc hc
    exact h v p hp hpk
  exact (colorable_of_colb
    (colb_bnd hk G.cliqueNum V G cliqueFree_succ_cliqueNum hno)).chromaticNumber_le

/-- The same function bounds every induced subgraph of such a graph. -/
theorem chi_bounded_induced (k : ℕ) (hk : 4 ≤ k) :
    ∃ F : ℕ → ℕ, ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      (∀ (v : V) (p : G.Walk v v), p.IsCycle →
        {e | e ∈ G.edgeSet ∧ (∀ x ∈ e, x ∈ p.support) ∧ e ∉ p.edges}.ncard ≠ k) →
      ∀ S : Set V, (G.induce S).chromaticNumber ≤ F (G.induce S).cliqueNum := by
  refine ⟨bnd k, fun V _ G h S => ?_⟩
  have hno : ¬ HasCyc G k := fun hc => by
    obtain ⟨v, p, hp, hpk⟩ := walk_of_hasCyc hc
    exact h v p hp hpk
  exact (colorable_of_colb (colb_bnd hk (G.induce S).cliqueNum S (G.induce S)
    cliqueFree_succ_cliqueNum fun hc => hno (hasCyc_induce hc))).chromaticNumber_le

/-! Small tests of the definition of a chord: the 4-cycle through all vertices of `K₄` has exactly
two chords, and a triangle has none. -/

def square : (⊤ : SimpleGraph (Fin 4)).Walk 0 0 :=
  .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (v := 3) (by decide)
    (.cons (v := 0) (by decide) .nil)))

example : square.IsCycle ∧ {e | e ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet ∧
    (∀ x ∈ e, x ∈ square.support) ∧ e ∉ square.edges}.ncard = 2 := by
  refine ⟨by rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]; decide, ?_⟩
  have : {e | e ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet ∧ (∀ x ∈ e, x ∈ square.support) ∧
      e ∉ square.edges} = (({s(0, 2), s(1, 3)} : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4))) := by
    ext e
    revert e
    simp only [Set.mem_ofPred_eq, Finset.mem_coe]
    decide
  rw [this, Set.ncard_coe_finset]
  decide

def triangle : (⊤ : SimpleGraph (Fin 3)).Walk 0 0 :=
  .cons (v := 1) (by decide) (.cons (v := 2) (by decide) (.cons (v := 0) (by decide) .nil))

example : triangle.IsCycle ∧ {e | e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet ∧
    (∀ x ∈ e, x ∈ triangle.support) ∧ e ∉ triangle.edges}.ncard = 0 := by
  refine ⟨by rw [SimpleGraph.Walk.isCycle_def, SimpleGraph.Walk.isTrail_def]; decide, ?_⟩
  have : {e | e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet ∧ (∀ x ∈ e, x ∈ triangle.support) ∧
      e ∉ triangle.edges} = ∅ := by
    ext e
    revert e
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false]
    decide
  rw [this, Set.ncard_empty]

/-- info: 'ExactChords.chi_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chi_bounded
/-- info: 'ExactChords.chi_bounded_induced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chi_bounded_induced

end ExactChords

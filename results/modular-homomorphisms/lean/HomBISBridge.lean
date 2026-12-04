import HomHardness
import HomCycle
import HomTree

/-! Identify the two graph counts with the designated bipartition in the published input. -/
namespace HomHardness

open HomTransfer
open scoped BigOperators

namespace BipartiteInput

def edgeSet (g : BipartiteInput) : Finset (Fin g.left × Fin g.right) :=
  Finset.univ.filter (fun e => g.edge e.1 e.2)

def graph (g : BipartiteInput) : SimpleGraph (Fin g.left ⊕ Fin g.right) where
  Adj x y := match x, y with
    | .inl i, .inr j => g.edge i j = true
    | .inr j, .inl i => g.edge i j = true
    | _, _ => False
  symm := by rintro (i|j) (k|s) h <;> exact h
  loopless := by rintro (i|j) h <;> exact h

def side (g : BipartiteInput) : Fin g.left ⊕ Fin g.right → Bool :=
  Sum.elim (fun _ => false) (fun _ => true)

theorem graph_bipartite (g : BipartiteInput) :
    ∀ ⦃x y⦄, g.graph.Adj x y → g.side x ≠ g.side y := by
  rintro (x|x) (y|y) h <;> simp_all [graph,side]

def Allowed (g : BipartiteInput) (s : Finset (Fin g.left)) (t : Finset (Fin g.right)) : Prop :=
  ∀ i ∈ s, ∀ j ∈ t, g.edge i j = false

abbrev Pairs (g : BipartiteInput) :=
  {z : Finset (Fin g.left) × Finset (Fin g.right) // g.Allowed z.1 z.2}

noncomputable def setEquivPairs (g : BipartiteInput) : CycleIndependentSets g.graph ≃ g.Pairs := by
  classical
  let leftSet (s : Set (Fin g.left ⊕ Fin g.right)) :=
    Finset.univ.filter (fun i : Fin g.left => Sum.inl i ∈ s)
  let rightSet (s : Set (Fin g.left ⊕ Fin g.right)) :=
    Finset.univ.filter (fun j : Fin g.right => Sum.inr j ∈ s)
  let joined (s : Finset (Fin g.left)) (t : Finset (Fin g.right)) :
      Set (Fin g.left ⊕ Fin g.right) := fun x => x.elim (· ∈ s) (· ∈ t)
  refine
    { toFun := fun x => ⟨(leftSet x.1, rightSet x.1), ?_⟩
      invFun := fun z => ⟨joined z.1.1 z.1.2, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro i hi j hj
    by_contra hn
    have h : g.graph.Adj (Sum.inl i) (Sum.inr j) := by
      change g.edge i j = true
      simpa using hn
    exact x.2 h ⟨by simpa [leftSet] using hi, by simpa [rightSet] using hj⟩
  · intro x y h hxy
    cases x with
    | inl i =>
      cases y with
      | inl _ => exact h
      | inr j => exact Bool.noConfusion ((z.2 i hxy.1 j hxy.2).symm.trans h)
    | inr j =>
      cases y with
      | inl i => exact Bool.noConfusion ((z.2 i hxy.2 j hxy.1).symm.trans h)
      | inr _ => exact h
  · intro x
    apply Subtype.ext
    ext a
    cases a <;> simp [joined, leftSet, rightSet, Set.mem_def]
  · intro z
    apply Subtype.ext
    apply Prod.ext <;> ext a <;> simp [joined, leftSet, rightSet, Set.mem_def]

theorem independentSets_eq (p : ℕ) (g : BipartiteInput) :
    Nat.card (CycleIndependentSets g.graph) % p = weightedBIS p 1 1 g := by
  classical
  rw [Nat.card_congr (setEquivPairs g)]
  let P (z : Finset (Fin g.left) × Finset (Fin g.right)) := g.Allowed z.1 z.2
  change Nat.card {z // P z} % p = _
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← ZMod.val_natCast]
  unfold weightedBIS
  congr 1
  rw [← Finset.sum_boole]
  rw [Fintype.sum_prod_type]
  simp only [P, Allowed, one_pow, mul_one]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro t _
  split <;> rfl

private noncomputable def selected (α : Type) [Fintype α] [DecidableEq α] :
    (α → Bool) ≃ Finset α where
  toFun s := Finset.univ.filter (fun i => s i = true)
  invFun s i := decide (i ∈ s)
  left_inv s := by funext i; cases h : s i <;> simp [h]
  right_inv s := by ext i; simp

theorem weights_eq (p : ℕ) (l r : ZMod p) (g : BipartiteInput) :
    (HomTree.weightedBIS g.edgeSet l r).val = weightedBIS p l r g := by
  classical
  unfold HomTree.weightedBIS weightedBIS
  congr 1
  rw [← (selected (Fin g.left)).sum_comp]
  apply Finset.sum_congr rfl
  intro a _
  rw [← (selected (Fin g.right)).sum_comp]
  apply Finset.sum_congr rfl
  intro b _
  have hi : (∃ e ∈ g.edgeSet, a e.1 = true ∧ b e.2 = true) ↔
      ¬ g.Allowed ((selected _) a) ((selected _) b) := by
    constructor
    · rintro ⟨⟨i,j⟩, he, ha, hb⟩ ok
      have hz := ok i (by simpa [selected] using ha) j (by simpa [selected] using hb)
      simp [edgeSet,hz] at he
    · intro h
      apply Classical.byContradiction
      intro hf
      apply h
      intro i hi j hj
      by_contra he
      exact hf ⟨(i,j), by simpa [edgeSet] using he,
        by simpa [selected] using hi, by simpa [selected] using hj⟩
  split
  next h =>
    have hn := fun he => (hi.mp he) h
    simp only [HomTree.independentIndicator, if_neg hn, mul_one]
    rfl
  next h =>
    simp only [HomTree.independentIndicator, if_pos (hi.mpr h), mul_zero]

theorem cycleQuery_value (p : ℕ) {V : Type} [Finite V] {H : SimpleGraph V}
    {k : ℕ} [NeZero k] (hk : 3 ≤ k) (hs : SquareFree H) (c : Cycle H k) (g : BipartiteInput) :
    Nat.card (PinnedHom (simpleGraphRelations (cycleGadget g.graph hk))
      (simpleGraphRelations H) (cycleGadgetPin c g.side)) % p = weightedBIS p 1 1 g := by
  rw [cycleGadget_relational_count hs hk c g.graph g.side g.graph_bipartite, g.independentSets_eq]

end BipartiteInput
end HomHardness

#print axioms HomHardness.BipartiteInput.independentSets_eq
#print axioms HomHardness.BipartiteInput.weights_eq
#print axioms HomHardness.BipartiteInput.cycleQuery_value


import HomPruneArbitrary

namespace HomPrune

universe u

def Terminal {V : Type u} (p : ℕ) (G : SimpleGraph V) : Prop :=
  ¬ ∃ (D : Set V) (parent : V), SiblingLeaves G D parent ∧ Nat.card D = p

inductive Pruning (p : ℕ) : {V : Type u} → SimpleGraph V → Type (u+1)
  | done {V : Type u} (G : SimpleGraph V) (ht : Terminal p G) : Pruning p G
  | step {V : Type u} (G : SimpleGraph V) (D : Set V) (parent : V)
      (hs : SiblingLeaves G D parent) (hc : Nat.card D = p)
      (next : Pruning p (G.induce Dᶜ)) : Pruning p G

theorem complement_card_lt {V : Type u} [Finite V] {p : ℕ} (hp : 0 < p)
    {D : Set V} (hc : Nat.card D = p) : Nat.card (Dᶜ : Set V) < Nat.card V := by
  classical
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite D
  letI := Fintype.ofFinite (Dᶜ : Set V)
  have hn : Nonempty D := (Nat.card_pos_iff.mp (hc ▸ hp)).1
  obtain ⟨d⟩ := hn
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype_lt (p := fun x => x ∈ Dᶜ) (x := d.val) (by simp)

theorem pruning_exists {V : Type u} [Finite V] (p : ℕ) (hp : 0 < p)
    (G : SimpleGraph V) : Nonempty (Pruning p G) := by
  classical
  suffices ∀ n, ∀ {V : Type u} [Finite V], Nat.card V = n →
      ∀ G : SimpleGraph V, Nonempty (Pruning p G) from
    this (Nat.card V) rfl G
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ hn G
    by_cases ht : Terminal p G
    · exact ⟨Pruning.done G ht⟩
    · obtain ⟨D, parent, hs, hc⟩ := not_not.mp ht
      have hlt : Nat.card (Dᶜ : Set V) < n := hn ▸ complement_card_lt hp hc
      obtain ⟨next⟩ := ih _ hlt rfl (G.induce Dᶜ)
      exact ⟨Pruning.step G D parent hs hc next⟩

def Pruning.steps {V : Type u} {p : ℕ} {G : SimpleGraph V} :
    Pruning p G → ℕ
  | .done _ _ => 0
  | .step _ _ _ _ _ next => 1 + next.steps

theorem Pruning.steps_le {V : Type u} {p : ℕ} (hp : 0 < p)
    {G : SimpleGraph V} (pr : Pruning p G) : ∀ [Finite V], pr.steps ≤ Nat.card V := by
  induction pr with
  | done G ht =>
    intro _
    simp [steps]
  | @step V G D parent hs hc next ih =>
    intro _
    have hl := complement_card_lt hp hc
    have hi := ih
    simp only [steps]
    omega

def leavesAt {V : Type u} (G : SimpleGraph V) (parent : V) : Set V :=
  {d | ∀ y, G.Adj d y ↔ y = parent}

theorem terminal_leaf_bound {V : Type u} [Finite V] {p : ℕ}
    {G : SimpleGraph V} (ht : Terminal p G) (parent : V) :
    Nat.card (leavesAt G parent) < p := by
  classical
  by_contra hn
  letI := Fintype.ofFinite V
  have hp : p ≤ (leavesAt G parent).toFinset.card := by
    simpa [Nat.card_eq_fintype_card, Set.toFinset_card] using Nat.le_of_not_gt hn
  obtain ⟨d, hd, hc⟩ := Finset.exists_subset_card_eq hp
  apply ht
  refine ⟨(d : Set V), parent, ⟨?_, ?_⟩, ?_⟩
  · intro h
    have hm : parent ∈ leavesAt G parent := Set.mem_toFinset.mp (hd h)
    exact G.loopless parent ((hm parent).mpr rfl)
  · intro x hx y
    exact (Set.mem_toFinset.mp (hd hx)) y
  · simpa using hc

#print axioms terminal_leaf_bound
#print axioms complement_card_lt
#print axioms pruning_exists
#print axioms Pruning.steps_le

end HomPrune

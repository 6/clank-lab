import Room
import Pack

namespace TwoAnchors
open Finset
open scoped Classical

variable {V : Type} {R : Ranks V} {S : Finset V} {c p : ℕ}

abbrev forward {n : ℕ} (h : Numbered R n) (o b : V) : LinearOrder V :=
  LinearOrder.lift' (R.pos n o b) (Ranks.inj_pos h o b)

noncomputable abbrev backward {n : ℕ} (h : Numbered R n) (o b : V) : LinearOrder V :=
  letI := forward h o b
  let rev : LinearOrder V := inferInstanceAs (LinearOrder Vᵒᵈ)
  { rev with
    toDecidableEq := Classical.typeDecidableEq V
    compare_eq_compareOfLessAndEq := by
      rw [Subsingleton.elim (Classical.typeDecidableEq V) rev.toDecidableEq]
      exact rev.compare_eq_compareOfLessAndEq }

noncomputable def others (S : Finset V) (o x : V) := S \ {o,x}

theorem others_mem {o x i : V} : i ∈ others S o x ↔ i ∈ S ∧ o ≠ i ∧ x ≠ i := by
  simp [others, eq_comm, not_or]

/-- At each ordered pair use the reverse order after the second vertex.
    A color encodes a type of chain, and the palettes vary with the pair. -/
def Rich (S : Finset V) (num : Numbered R S.card) (c : ℕ) (K : Paint V)
    (B : V → V → Bool → V → V → Prop) :=
  ∀ o ∈ S, ∀ x ∈ S, o ≠ x → ∀ v, ∀ Y ⊆ K o x v,
    S.card ≤ 2*density*Y.card →
      @HasChain V (backward num o x) Y (B o x v) (spanSize density (2*c))

theorem paint (num : Numbered R S.card)
    (B : V → V → Bool → V → V → Prop)
    (ord : ∀ o ∈ S, ∀ x ∈ S, o ≠ x →
      @Orders V (backward num o x) (others S o x) (B o x) c (c+1))
    (hc : 0 < c) (hp : c ≤ p) (size : limit c p < S.card) :
    ∃ K, Clean S K ∧ Covered S K (2*(S.card/4096)) ∧ Rich S num c K B := by
  obtain ⟨small, residual, _⟩ := room hc hp size
  have hr : 0 < spanSize density (2*c) :=
    Nat.mul_pos (Nat.mul_pos (by decide) (by decide)) (Nat.succ_pos _)
  have ex (o x : V) : ∃ K : Bool → Finset V, o ∈ S → x ∈ S → o ≠ x →
      (∀ v, K v ⊆ others S o x) ∧
      (S \ (K false ∪ K true)).card ≤ 3*(2*(S.card/4096)) ∧
      ∀ v, ∀ Y ⊆ K v, S.card ≤ 2*density*Y.card →
        @HasChain V (backward num o x) Y (B o x v) (spanSize density (2*c)) := by
    by_cases h : o ∈ S ∧ x ∈ S ∧ o ≠ x
    · let _ := backward num o x
      have hs : (others S o x).card ≤ S.card := card_le_card sdiff_subset
      obtain ⟨K, sub, _, cnt, rich⟩ := pack_dense (d := density)
        (ord o h.1 x h.2.1 h.2.2) hs (by omega) hr
      refine ⟨K, fun _ _ _ => ⟨sub, ?_, rich⟩⟩
      have lose : (S \ (K false ∪ K true)).card ≤
          ((others S o x) \ (K false ∪ K true)).card + ({o,x} : Finset V).card := by
        unfold others
        refine (card_le_card_sdiff_add_card (t := ({o,x} : Finset V))).trans (Nat.add_le_add ?_ le_rfl)
        apply card_le_card
        intro i hi
        simp only [mem_sdiff] at hi ⊢
        exact ⟨⟨hi.1.1,hi.2⟩,hi.1.2⟩
      have pair : ({o,x} : Finset V).card ≤ 2 :=
        (card_insert_le _ _).trans (by simp)
      exact lose.trans ((Nat.add_le_add cnt pair).trans residual)
    · exact ⟨fun _ => ∅, fun ho hx ne => (h ⟨ho,hx,ne⟩).elim⟩
  choose K hk using ex
  exact ⟨K, fun o ho x hx ne v _ hy => others_mem.mp ((hk o x ho hx ne).1 v hy),
    fun o ho x hx ne => (hk o x ho hx ne).2.1,
    fun o ho x hx ne => (hk o x ho hx ne).2.2⟩

#print axioms paint
end TwoAnchors

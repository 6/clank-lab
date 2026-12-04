import HomCostTree

open HomTransfer HomRelDigits HomDigits
open scoped BigOperators

namespace HomCost

universe u
variable {σ : Signature.{u}} {A : Type}

noncomputable section
open Classical

/-- Forget the type wrapper at a real unpinned oracle call. -/
def Query.ask (oracle : HomOracle σ) (Q : Query σ) : ℕ :=
  letI := Q.finite
  oracle Q.Vertex Q.rows

/-- Forget the type wrapper at a real partially pinned oracle call. -/
def PinnedQuery.ask (oracle : PinnedOracle σ A) (Q : PinnedQuery σ A) : ℕ :=
  letI := Q.source.finite
  oracle Q.source.Vertex Q.source.rows Q.pin

abbrev AnchorChoices (A : Type) [Fintype A] := ↥((unorderedAnchorPairs A).powerset)

def anchorTree (q : ℕ) (T : Relations σ A) [Finite A] (S : PinnedQuery σ A) :
    Tree (Query σ) :=
  letI := Fintype.ofFinite A
  .node (I := AnchorChoices A)
    (fun F => .query (Query.of (anchorQuotient S.source.rows T S.pin F.val)))
    (fun f => (∑ F : AnchorChoices A, (-1 : ZMod q) ^ F.val.card * (f F : ZMod q)).val)

theorem anchorTree_eval (q : ℕ) (T : Relations σ A) [Finite A] (S : PinnedQuery σ A)
    (oracle : HomOracle σ) :
    (anchorTree q T S).eval (Query.ask oracle) =
      (anchoredOracleSum q oracle S.source.rows T S.pin).val := by
  unfold anchorTree anchoredOracleSum
  simp only [Tree.eval, Query.ask]
  congr 1
  simpa only [Finset.univ_eq_attach, Query.of] using Finset.sum_attach ((@unorderedAnchorPairs A (Fintype.ofFinite A)).powerset)
    (fun F => (-1 : ZMod q) ^ F.card * (oracle _ (anchorQuotient S.source.rows T S.pin F) : ZMod q))

theorem anchorTree_poly [Fintype σ.Symbol] (q : ℕ) (T : Relations σ A) [Finite A] :
    PolyBound PinnedQuery.size Query.size (anchorTree q T) := by
  letI := Fintype.ofFinite A
  refine ⟨Fintype.card (AnchorChoices A), 0, (Query.of T).size + 1, fun S => ⟨?_, ?_⟩⟩
  · simp [anchorTree, Tree.calls]
  · intro F
    apply (anchor_size_le S.source.rows T S.pin F.val).trans
    have hs : S.source.size ≤ S.size := Nat.le_add_right _ _
    calc
      _ ≤ S.size + (Query.of T).size := Nat.add_le_add_right hs _
      _ ≤ (S.size + 1) + (Query.of T).size * (S.size + 1) := by
        have h := Nat.mul_le_mul_left (Query.of T).size (Nat.le_add_left 1 S.size)
        omega
      _ = _ := by rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem label_size [Fintype σ.Symbol] (S : Query σ) {n : ℕ} (e : Fin n ≃ S.Vertex) :
    (Query.of (labelRelations S.rows e)).size = S.size := by
  unfold Query.size
  change Nat.card (Fin n) + totalTuples (labelRelations S.rows e) =
    Nat.card S.Vertex + totalTuples S.rows
  rw [Nat.card_congr e]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  let f : {t // labelRelations S.rows e r t} ≃ {t // S.rows r t} :=
    { toFun := fun t => ⟨e ∘ t.val, t.property⟩
      invFun := fun t => ⟨e.symm ∘ t.val, by simpa [labelRelations, Function.comp_def] using t.property⟩
      left_inv := fun t => Subtype.ext (funext (fun j => e.symm_apply_apply (t.val j)))
      right_inv := fun t => Subtype.ext (funext (fun j => e.apply_symm_apply (t.val j))) }
  exact Nat.card_congr f

variable [Fintype A] [LinearOrder A]

/-- The digit tree uses the actual quotient of copied rows, and calls only consistent pins. -/
def digitTree {n : ℕ} (S : Relations σ (Fin n)) {P : Set (Fin n)} (pin : P → A)
    (p j : ℕ) : Tree (PinnedQuery σ A) :=
  .node (I := Fin (p ^ j - 1) → DifferenceGuess A n)
    (fun guess =>
      if PinConsistent (queryPins pin guess) then
        .query (PinnedQuery.of (queryRelations S guess) (selectPin (queryPins pin guess)))
      else .pure 0)
    (fun f => (∑ guess, f guess % p) % p)

theorem digitTree_calls {n : ℕ} (S : Relations σ (Fin n)) {P : Set (Fin n)} (pin : P → A)
    (p j : ℕ) :
    (digitTree S pin p j).calls ≤ (n * Fintype.card A ^ 2) ^ (p ^ j - 1) := by
  apply (Tree.node_calls_le _ _ 1 ?_).trans
  · rw [Nat.mul_one]
    exact guesses_card_le
  · intro guess
    dsimp only
    split <;> simp [Tree.calls]

theorem digitTree_fits [Fintype σ.Symbol] {n : ℕ} (S : Relations σ (Fin n))
    {P : Set (Fin n)} (pin : P → A) (p j : ℕ) (hp : 0 < p) :
    (digitTree S pin p j).fits PinnedQuery.size (2 * p ^ j * (Query.of S).size) := by
  intro guess
  dsimp only
  split
  · have h : p ^ j - 1 + 1 = p ^ j := Nat.sub_add_cancel (pow_pos hp j)
    simpa only [Tree.fits, h] using digit_pinned_size_le S pin guess
  · trivial

theorem digitTree_eval {n : ℕ} (S : Relations σ (Fin n)) {P : Set (Fin n)} (pin : P → A)
    (p j : ℕ) (oracle : PinnedOracle σ A) :
    (digitTree S pin p j).eval (PinnedQuery.ask oracle) =
      (∑ guess : Fin (p ^ j - 1) → DifferenceGuess A n,
        queryAnswerWith p oracle (queryRelations S guess) (queryPins pin guess)) % p := by
  unfold digitTree
  simp only [Tree.eval]
  congr 1
  apply Finset.sum_congr rfl
  intro guess _
  unfold queryAnswerWith
  split <;> rfl

abbrev Digits (a : ℕ) := ↥(Finset.range a)

/-- The actual forward digit calls for arbitrary finite ordinary input. -/
def liftTree (p a : ℕ) (S : Query σ) : Tree (PinnedQuery σ A) :=
  letI := Fintype.ofFinite S.Vertex
  let e := (Fintype.equivFin S.Vertex).symm
  let pin : (∅ : Set S.Vertex) → A := fun x => False.elim x.property
  .node (I := Digits a) (fun j => digitTree (labelRelations S.rows e) (labelPin e pin) p j.val)
    (fun f => ∑ j : Digits a, p ^ j.val * f j)

theorem liftTree_eval (p a : ℕ) (S : Query σ) (oracle : PinnedOracle σ A) :
    (liftTree p a S).eval (PinnedQuery.ask oracle) =
      reconstructFiniteWith oracle S.rows (fun x : (∅ : Set S.Vertex) => False.elim x.property) p a := by
  letI := Fintype.ofFinite S.Vertex
  unfold liftTree reconstructFiniteWith reconstructWith
  simp only [Tree.eval, digitTree_eval]
  simpa only [Finset.univ_eq_attach] using Finset.sum_attach (Finset.range a) (fun j => p ^ j *
    ((∑ guess : Fin (p ^ j - 1) → DifferenceGuess A (Fintype.card S.Vertex),
      queryAnswerWith p oracle
        (queryRelations (labelRelations S.rows (Fintype.equivFin S.Vertex).symm) guess)
        (queryPins (labelPin (Fintype.equivFin S.Vertex).symm
          (fun x : (∅ : Set S.Vertex) => False.elim x.property)) guess)) % p))

theorem liftTree_poly [Fintype σ.Symbol] (p a : ℕ) (hp : 0 < p) :
    PolyBound (Query.size (σ := σ)) (PinnedQuery.size (σ := σ) (A := A)) (liftTree p a) := by
  let B := p ^ a
  let C := Fintype.card A ^ 2 + 1
  refine ⟨a * C ^ B, B, 2 * B, fun S => ?_⟩
  letI := Fintype.ofFinite S.Vertex
  let e := (Fintype.equivFin S.Vertex).symm
  let pin : (∅ : Set S.Vertex) → A := fun x => False.elim x.property
  have hpow (j : Digits a) : p ^ j.val ≤ B :=
    Nat.pow_le_pow_right hp (Nat.le_of_lt (Finset.mem_range.mp j.property))
  have hn : Fintype.card S.Vertex ≤ S.size := by
    simpa only [Query.size, Nat.card_eq_fintype_card] using
      (Nat.le_add_right (Nat.card S.Vertex) (totalTuples S.rows))
  refine ⟨?_, ?_⟩
  · calc
      (liftTree (A := A) p a S).calls ≤ a * (C ^ B * (S.size + 1) ^ B) := by
        simpa only [Fintype.card_coe, Finset.card_range] using Tree.node_calls_le
          (fun j : Digits a => digitTree (labelRelations S.rows e) (labelPin e pin) p j.val)
          _ (C ^ B * (S.size + 1) ^ B) (fun j => by
            apply (digitTree_calls (labelRelations S.rows e) (labelPin e pin) p j).trans
            rw [← Nat.mul_pow]
            have hb : Fintype.card S.Vertex * Fintype.card A ^ 2 ≤ C * (S.size + 1) := by
              rw [Nat.mul_comm (Fintype.card S.Vertex)]
              exact Nat.mul_le_mul (Nat.le_succ _) (hn.trans (Nat.le_succ _))
            apply (Nat.pow_le_pow_left hb _).trans
            apply Nat.pow_le_pow_right
            · exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
            · exact (Nat.sub_le _ _).trans (hpow j))
      _ = _ := (Nat.mul_assoc _ _ _).symm
  · intro j
    apply Tree.fits_mono _ _ (digitTree_fits (labelRelations S.rows e) (labelPin e pin) p j hp)
    rw [label_size S e]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 (hpow j)) (Nat.le_succ _)

end

end HomCost

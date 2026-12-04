import HomCostRecovery

open HomTransfer HomRelDigits
open scoped BigOperators

namespace HomCost

universe u
variable {σ : Signature.{u}}

noncomputable section

abbrev ForwardQuery (L : List (WeightedHost.{u, 0} σ)) :=
  Σ i : Fin L.length, PinnedQuery σ L[i].Vertex

def forwardSize [Fintype σ.Symbol] {L : List (WeightedHost.{u, 0} σ)} (Q : ForwardQuery L) :
    ℕ := Q.2.size

/-- Weighted evaluation creates one digit-lift branch for each surviving coefficient. -/
def forwardTree (p a : ℕ) (L : List (WeightedHost.{u, 0} σ)) (S : Query σ) :
    Tree (ForwardQuery L) :=
  .node (I := Fin L.length) (fun i => (targetLiftTree p a L[i] S).bind
    (fun Q => .query ⟨i, Q⟩))
    (fun f => (∑ i : Fin L.length, L[i].coefficient * f i) % p ^ a)

theorem forwardTree_poly [Fintype σ.Symbol] (p a : ℕ) (hp : 0 < p)
    (L : List (WeightedHost.{u, 0} σ)) :
    PolyBound Query.size forwardSize (forwardTree p a L) := by
  apply PolyBound.node
  intro i
  apply (targetLiftTree_poly p a hp L[i]).bind
  refine ⟨1, 0, 1, fun Q => ⟨by simp [Tree.calls], ?_⟩⟩
  simp [Tree.fits, forwardSize]

/-- The forward tree's arithmetic is precisely coefficient-weighted digit evaluation. -/
theorem forwardTree_eval {p a : ℕ} (hp : p.Prime)
    (L : List (WeightedHost.{u, 0} σ))
    (oracle : ∀ i : Fin L.length, PrimePinnedOracle σ L[i].Vertex) (S : Query σ) :
    (forwardTree p a L S).eval (fun Q => Q.2.ask (oracle Q.1)) =
      (∑ i : Fin L.length, L[i].coefficient *
        S.ask ((relationalDigitLift (a := a) hp L[i]).compute (oracle i))) % p ^ a := by
  unfold forwardTree
  simp only [Tree.eval, Tree.eval_bind, targetLiftTree_eval hp]

/-- Correct prime pinned oracles evaluate the concrete forward tree to the weighted
homomorphism residue of the represented host. -/
theorem forwardTree_correct {p a : ℕ} (hp : p.Prime)
    (L : List (WeightedHost.{u, 0} σ))
    (oracle : ∀ i : Fin L.length, PrimePinnedOracle σ L[i].Vertex)
    (hcorrect : ∀ i, PrimePinnedCorrect p L[i].relations (oracle i))
    {U : Type} [Finite U] (host : Relations σ U)
    (mixture : ∀ (X : Type) [Finite X] (R : Relations σ X),
      Nat.ModEq (p ^ a) (homCount R host)
        (∑ i : Fin L.length, L[i].coefficient * homCount R L[i].relations))
    (S : Query σ) :
    (forwardTree p a L S).eval (fun Q => Q.2.ask (oracle Q.1)) =
      homCount S.rows host % (p ^ a) := by
  classical
  rw [forwardTree_eval hp]
  apply Nat.ModEq.trans ?_ (mixture S.Vertex S.rows).symm
  have sumCongr (indices : Finset (Fin L.length)) :
      Nat.ModEq (p ^ a)
        (∑ i ∈ indices, L[i].coefficient *
          S.ask ((relationalDigitLift (a := a) hp L[i]).compute (oracle i)))
        (∑ i ∈ indices, L[i].coefficient * homCount S.rows L[i].relations) := by
    induction indices using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact Nat.ModEq.refl _
    | insert i indices hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (((relationalDigitLift (a := a) hp L[i]).correct
        (oracle i) (hcorrect i) S.Vertex S.rows).mul_left _).add ih
  simpa only [Nat.ModEq, Nat.mod_mod] using sumCongr Finset.univ

/-- Correct ordinary prime-power queries evaluate the concrete inverse tree to the
prime pinned residue for the selected survivor. -/
theorem recoverTree_correct [Fintype σ.Symbol] {p a : ℕ} (hp : p.Prime)
    {U : Type} [Finite U] (host : Relations σ U)
    (L : List (WeightedHost.{u, 0} σ))
    (ordered : ∀ (i j : Fin L.length), j < i → HostBefore L[j] L[i])
    (diagonal : ∀ i : Fin L.length, SurvivorDiagonal p a L[i])
    (mixture : ∀ (X : Type) [Finite X] (R : Relations σ X),
      Nat.ModEq (p ^ a) (homCount R host)
        (∑ i : Fin L.length, L[i].coefficient * homCount R L[i].relations))
    (i : Fin L.length) (S : PinnedQuery σ L[i].Vertex) :
    Nat.ModEq p ((recoverTree L diagonal i S).eval (Query.ask fun _ _ R => homCount R host))
      (Nat.card (PinnedHom S.source.rows L[i].relations S.pin)) := by
  rw [recoverTree_eval hp]
  exact recoverFromHost_correct hp host L ordered diagonal mixture i S.source.Vertex S.source.rows S.pin

end

end HomCost

#print axioms HomCost.anchor_size_le
#print axioms HomCost.digit_pinned_size_le
#print axioms HomCost.anchorTree_eval
#print axioms HomCost.liftTree_eval
#print axioms HomCost.recoverTree_poly
#print axioms HomCost.recoverTree_eval
#print axioms HomCost.forwardTree_poly
#print axioms HomCost.forwardTree_eval
#print axioms HomCost.forwardTree_correct
#print axioms HomCost.recoverTree_correct

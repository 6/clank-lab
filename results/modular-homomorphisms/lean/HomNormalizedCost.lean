import HomNormalized
import HomCostForward

open HomTransfer HomRelDigits
open scoped BigOperators

namespace HomCost
universe u
variable {σ : Signature.{u}} [Fintype σ.Symbol]
noncomputable section

/-- The actual finite target determines its ordered normalized positive survivor family.
No ordered table, coefficient system, or congruence is supplied as input. -/
def actualSurvivors {A : Type} [Finite A] (H : Relations σ A) (p a : ℕ) :
    List (WeightedHost.{u, 0} σ) :=
  letI := Fintype.ofFinite A
  survivorList H (p ^ a)

def actualDiagonals {A : Type} [Finite A] (H : Relations σ A) {p a : ℕ} (hp : p.Prime) :
    ∀ i : Fin (actualSurvivors H p a).length,
      SurvivorDiagonal p a (actualSurvivors H p a)[i] :=
  letI := Fintype.ofFinite A
  survivorList_diagonal H hp

theorem actualSurvivors_positive {A : Type} [Finite A] (H : Relations σ A) (p a : ℕ)
    (i : Fin (actualSurvivors H p a).length) : 0 < (actualSurvivors H p a)[i].coefficient := by
  letI := Fintype.ofFinite A
  exact survivorList_positive H _ i

theorem actualSurvivors_normalized {A : Type} [Finite A] (H : Relations σ A)
    {p a : ℕ} (hp : p.Prime) (i : Fin (actualSurvivors H p a).length) :
    (actualSurvivors H p a)[i].coefficient < coefficientPeriod (p ^ a)
      (Nat.card (Iso (actualSurvivors H p a)[i].relations
        (actualSurvivors H p a)[i].relations)) := by
  letI := Fintype.ofFinite A
  exact survivorList_normalized H (pow_pos hp.pos a) i

theorem actualSurvivors_ordered {A : Type} [Finite A] (H : Relations σ A) (p a : ℕ)
    (i j : Fin (actualSurvivors H p a).length) (h : j < i) :
    HostBefore (actualSurvivors H p a)[j] (actualSurvivors H p a)[i] := by
  letI := Fintype.ofFinite A
  exact survivorList_ordered H _ i j h

theorem actualSurvivors_mixture {A : Type} [Finite A] (H : Relations σ A)
    {p a : ℕ} (hp : p.Prime) (X : Type) [Finite X] (R : Relations σ X) :
    Nat.ModEq (p ^ a) (homCount R H)
      (∑ i : Fin (actualSurvivors H p a).length,
        (actualSurvivors H p a)[i].coefficient * homCount R (actualSurvivors H p a)[i].relations) := by
  letI := Fintype.ofFinite A
  exact survivorList_mixture H (pow_pos hp.pos a) X R

/-- Actual finite H, p and a supply every algebraic premise of inverse recovery. -/
theorem actual_recoverTree_correct {A : Type} [Finite A] (H : Relations σ A)
    {p a : ℕ} (hp : p.Prime) (i : Fin (actualSurvivors H p a).length)
    (S : PinnedQuery σ (actualSurvivors H p a)[i].Vertex) :
    Nat.ModEq p
      ((recoverTree (actualSurvivors H p a) (actualDiagonals H hp) i S).eval
        (Query.ask fun _ _ R => homCount R H))
      (Nat.card (PinnedHom S.source.rows (actualSurvivors H p a)[i].relations S.pin)) :=
  recoverTree_correct hp H (actualSurvivors H p a)
    (actualSurvivors_ordered H p a) (actualDiagonals H hp) (actualSurvivors_mixture H hp) i S

theorem actual_recoverTree_poly {A : Type} [Finite A] (H : Relations σ A)
    {p a : ℕ} (hp : p.Prime) (i : Fin (actualSurvivors H p a).length) :
    PolyBound PinnedQuery.size Query.size
      (recoverTree (actualSurvivors H p a) (actualDiagonals H hp) i) :=
  recoverTree_poly hp.pos _ _ i

theorem actual_forwardTree_poly {A : Type} [Finite A] (H : Relations σ A)
    {p a : ℕ} (hp : p.Prime) :
    PolyBound Query.size forwardSize (forwardTree p a (actualSurvivors H p a)) :=
  forwardTree_poly p a hp.pos _

/-- The forward direction also uses the same automatically derived mixture. -/
theorem actual_forwardTree_correct {A : Type} [Finite A] (H : Relations σ A)
    {p a : ℕ} (hp : p.Prime)
    (oracle : ∀ i : Fin (actualSurvivors H p a).length,
      PrimePinnedOracle σ (actualSurvivors H p a)[i].Vertex)
    (hcorrect : ∀ i, PrimePinnedCorrect p (actualSurvivors H p a)[i].relations (oracle i))
    (S : Query σ) :
    (forwardTree p a (actualSurvivors H p a) S).eval (fun Q => Q.2.ask (oracle Q.1)) =
      homCount S.rows H % (p ^ a) :=
  forwardTree_correct hp _ oracle hcorrect H (actualSurvivors_mixture H hp) S

end
end HomCost
#print axioms HomCost.actual_recoverTree_correct
#print axioms HomCost.actual_forwardTree_correct
#print axioms HomCost.actualSurvivors_normalized

#print axioms HomCost.actual_recoverTree_poly
#print axioms HomCost.actual_forwardTree_poly

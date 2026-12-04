import HomNormalizedCost
import HomCostTotal

open HomTransfer

namespace HomCost

universe u
variable {σ : Signature.{u}} [Fintype σ.Symbol]

noncomputable section

/-- The only ordinary oracle answer made available to the inverse is a residue mod q. -/
def hostResidue {A : Type} (H : Relations σ A) (q : ℕ) : HomOracle σ :=
  fun _ _ R => homCount R H % q

/-- The forward direction receives one prime residue on each partially pinned input. -/
def pinResidue {A : Type} (T : Relations σ A) (p : ℕ) : PrimePinnedOracle σ A :=
  fun _ _ R {_} pin => Nat.card (PinnedHom R T pin) % p

theorem inverse_residue {A : Type} [Finite A] (H : Relations σ A) {p a : ℕ}
    (hp : p.Prime) (i : Fin (actualSurvivors H p a).length)
    (S : PinnedQuery σ (actualSurvivors H p a)[i].Vertex) :
    (recoverTree (actualSurvivors H p a) (actualDiagonals H hp) i S).eval
        (Query.ask (hostResidue H (p ^ a))) =
      Nat.card (PinnedHom S.source.rows (actualSurvivors H p a)[i].relations S.pin) % p := by
  let L := actualSurvivors H p a
  let oracle := hostResidue H (p ^ a)
  have hh (W : Type) [Finite W] (R : Relations σ W) :
      Nat.ModEq (p ^ a) (oracle W R)
        (∑ j : Fin L.length, L[j].coefficient * homCount R L[j].relations) := by
    simpa only [oracle, hostResidue, Nat.ModEq, Nat.mod_mod] using
      actualSurvivors_mixture H hp W R
  have hc := recoverRelationalSurvivors_correct hp L (actualSurvivors_ordered H p a)
    (actualDiagonals H hp) oracle hh i S.source.Vertex S.source.rows S.pin
  letI : NeZero p := ⟨hp.ne_zero⟩
  have hlt : (recoverTree L (actualDiagonals H hp) i S).eval (Query.ask oracle) < p := by
    rw [recoverTree]
    exact ZMod.val_lt _
  change (recoverTree L (actualDiagonals H hp) i S).eval (Query.ask oracle) =
    Nat.card (PinnedHom S.source.rows L[i].relations S.pin) % p
  rw [← Nat.mod_eq_of_lt hlt, recoverTree_eval hp]
  exact hc

/-- Correct values in both directions and polynomial bounds on all nodes of exactly
these trees. The host, modulus and signature are fixed independently of the input. -/
theorem finite_host_residue_transfer {A : Type} [Finite A] (H : Relations σ A) {p a : ℕ}
    (hp : p.Prime) :
    let L := actualSurvivors H p a
    (∀ S : Query σ, (forwardTree p a L S).eval
        (fun Q => Q.2.ask (pinResidue L[Q.1].relations p)) = homCount S.rows H % p^a) ∧
    TotalPolyBound Query.size forwardSize (forwardTree p a L) ∧
    (∀ (i : Fin L.length) (S : PinnedQuery σ L[i].Vertex),
      (recoverTree L (actualDiagonals H hp) i S).eval (Query.ask (hostResidue H (p^a))) =
        Nat.card (PinnedHom S.source.rows L[i].relations S.pin) % p) ∧
    ∀ i : Fin L.length, TotalPolyBound PinnedQuery.size Query.size
      (recoverTree L (actualDiagonals H hp) i) := by
  dsimp only
  refine ⟨?_, forwardTree_total p a hp.pos _, inverse_residue H hp,
    recoverTree_total hp.pos _ _⟩
  let L := actualSurvivors H p a
  have good (i : Fin L.length) : PrimePinnedCorrect p L[i].relations (pinResidue L[i].relations p) := by
    intro Y _ R P pin
    exact Nat.mod_mod _ _
  exact actual_forwardTree_correct H hp (fun i => pinResidue L[i].relations p) good

end
end HomCost

#print axioms HomCost.inverse_residue
#print axioms HomCost.finite_host_residue_transfer

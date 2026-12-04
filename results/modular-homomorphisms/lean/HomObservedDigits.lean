import HomObserved
import HomRelDigits

namespace HomTransfer

universe u
variable {σ : Signature.{u}} {Y B : Type}

/-- The empty set of pins expresses an ordinary query in the pinned query interface. -/
def emptyPin (Y B : Type) : (∅ : Set Y) → B := fun x => False.elim x.property

def emptyPinEquiv (R : Relations σ Y) (U : Relations σ B) :
    PinnedHom R U (emptyPin Y B) ≃ {f // Preserves R U f} where
  toFun f := ⟨f.1, f.2.1⟩
  invFun f := ⟨f.1, f.2, fun x => False.elim x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The actual higher-digit query expression with empty input pins implements the lift
used in descending recovery. -/
noncomputable def relationalDigitLift {p a : ℕ} (prime : p.Prime)
    (host : WeightedHost.{u, 0} σ) : HigherDigitLift p a host := by
  letI := Fintype.ofFinite host.Vertex
  let enumeration := Fintype.equivFin host.Vertex
  letI := LinearOrder.lift' enumeration enumeration.injective
  let compute (oracle : PrimePinnedOracle σ host.Vertex) : HomOracle σ :=
    fun Y _ R =>
      HomRelDigits.reconstructFiniteWith oracle R (emptyPin _ _) p a
  refine ⟨compute, ?_⟩
  intro oracle hcorrect Y _ R
  have h : HomRelDigits.OracleCorrect host.relations p oracle :=
    fun W _ Q _ pin => hcorrect W Q pin
  have lifted := HomRelDigits.reconstructFiniteWith_eq_of_primeOracle oracle R host.relations
    (emptyPin _ _) p a prime h
  change (compute oracle Y R) % p ^ a = (homCount R host.relations) % p ^ a
  dsimp only [compute]
  rw [lifted, Nat.card_congr (emptyPinEquiv _ _), Nat.mod_mod]
  rfl

/-- Full relational oracle recovery. Correct prime-power residues for ordinary inputs
and the survivor certificates suffice to recover the prime pinned counts for every survivor. -/
theorem recoverRelationalSurvivors_correct [Fintype σ.Symbol] {p a : ℕ} (prime : p.Prime)
    (targets : List (WeightedHost.{u, 0} σ))
    (ordered : ∀ (i j : Fin targets.length), j < i → HostBefore targets[j] targets[i])
    (diagonals : ∀ i : Fin targets.length, SurvivorDiagonal p a targets[i])
    (oracle : HomOracle σ)
    (horacle : ∀ (W : Type) [Finite W] (R : Relations σ W),
      Nat.ModEq (p ^ a) (oracle W R) (∑ j : Fin targets.length, targets[j].coefficient *
        homCount R targets[j].relations)) (i : Fin targets.length) :
    PrimePinnedCorrect p targets[i].relations
      (recoverSurvivors targets diagonals (fun j => relationalDigitLift prime targets[j]) oracle i) :=
  recoverSurvivors_correct prime targets ordered diagonals _ oracle horacle i

/-- Specialization to ordinary homomorphism queries into a single host. The mixture
congruence is the input from coefficient normalization. -/
theorem recoverFromHost_correct [Fintype σ.Symbol] {p a : ℕ} (prime : p.Prime)
    {H : Type} [Finite H] (U : Relations σ H) (targets : List (WeightedHost.{u, 0} σ))
    (ordered : ∀ (i j : Fin targets.length), j < i → HostBefore targets[j] targets[i])
    (diagonals : ∀ i : Fin targets.length, SurvivorDiagonal p a targets[i])
    (mixture : ∀ (W : Type) [Finite W] (R : Relations σ W),
      Nat.ModEq (p ^ a) (homCount R U) (∑ j : Fin targets.length, targets[j].coefficient *
        homCount R targets[j].relations)) (i : Fin targets.length) :
    PrimePinnedCorrect p targets[i].relations
      (recoverSurvivors targets diagonals (fun j => relationalDigitLift prime targets[j])
        (fun _ _ R => homCount R U) i) :=
  recoverRelationalSurvivors_correct prime targets ordered diagonals _ mixture i

end HomTransfer

#print axioms HomTransfer.relationalDigitLift
#print axioms HomTransfer.recoverRelationalSurvivors_correct
#print axioms HomTransfer.recoverFromHost_correct

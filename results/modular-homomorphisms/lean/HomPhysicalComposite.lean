import HomPhysicalThreshold
import HomTaggedCRT

/-! Composite moduli retain every prime coordinate and its full family of pinned survivors. -/
namespace HomPhysicalTransfer
open HomTransfer HomHardness HomHardness.CommonInput HomRelCode HomExplicitSAT
open HomCost HomCRT
noncomputable section
variable {sig : Signature.{0}} [Fintype sig.Symbol] {h : ℕ}

/-- Combine componentwise reductions into one word machine even if the tag type is empty. -/
theorem lift_family {k b : ℕ} (A B : Fin k → CountingProblem)
    (inj : ∀ i,Function.Injective (B i).encode)
    (bound : ∀ x,(taggedFamily B).value x ≤ b)
    (each : ∀ i,PolyTuringLe (A i) (B i)) :
    PolyTuringLe (taggedFamily A) (taggedFamily B) := by
  apply polyTuringLe_taggedFamily_of_injective _ _ (taggedFamily_encode_injective _ inj)
  intro i
  exact (each i).trans_bounded _ _ _ (polyTuringLe_projection B inj i) b b
    (fun x => bound ⟨i,x⟩) bound

def primeSurvivors (symbols : List sig.Symbol) (bad : ∀ r,List (Row sig r h)) (m : ℕ)
    (i : Fin m.primeFactors.card) : CountingProblem :=
  let p := (primeIndex m i).val
  taggedFamily (pinnedFamily symbols (actualSurvivors (target bad) p (m.factorization p)) p)

/-- CRT followed by the actual reductions at each prime power. Every coordinate uses
the prime modulus on its own pinned templates. The tuple at modulus one is empty. -/
theorem composite_of_primePowers (symbols : List sig.Symbol) (hs : ∀ r,r∈symbols)
    (bad : ∀ r,List (Row sig r h)) (m : ℕ) (hm : 0<m)
    (each : ∀ i : Fin m.primeFactors.card,
      PolyTuringLe (plainProblem symbols bad (factor m i)) (primeSurvivors symbols bad m i) ∧
      PolyTuringLe (primeSurvivors symbols bad m i) (plainProblem symbols bad (factor m i))) :
    PolyTuringLe (plainProblem symbols bad m) (taggedFamily (primeSurvivors symbols bad m)) ∧
    PolyTuringLe (taggedFamily (primeSurvivors symbols bad m)) (plainProblem symbols bad m) := by
  let A (i : Fin m.primeFactors.card) := plainProblem symbols bad (factor m i)
  let B := primeSurvivors symbols bad m
  have hA (i) : Function.Injective (A i).encode := prefix_injective (input_prefix symbols hs)
  have hB (i) : Function.Injective (B i).encode :=
    taggedFamily_encode_injective _ (fun _ => prefix_injective (pins_prefix symbols hs))
  have ba : ∀ x,(taggedFamily A).value x ≤ m := by
    rintro ⟨i,x⟩
    exact (Nat.mod_lt _ (factor_pos m i)).le.trans (factor_le m hm i)
  have bb : ∀ x,(taggedFamily B).value x ≤ m := by
    rintro ⟨i,j,x⟩
    have hi := (primeIndex m i).property
    exact (Nat.mod_lt _ (Nat.prime_of_mem_primeFactors hi).pos).le.trans
      (Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors hi))
  have hc := plain_mod_primePowers_iff symbols hs bad m hm
  exact ⟨hc.1.trans_bounded _ _ _ (lift_family A B hB bb (fun i => (each i).1)) m m ba bb,
    (lift_family B A hA ba (fun i => (each i).2)).trans_bounded _ _ _ hc.2 m m ba
      (fun _ => (Nat.mod_lt _ hm).le)⟩

end
end HomPhysicalTransfer
#print axioms HomPhysicalTransfer.lift_family
#print axioms HomPhysicalTransfer.composite_of_primePowers

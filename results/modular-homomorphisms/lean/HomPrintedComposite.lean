import HomPrintedPrimePower

/-! The Chinese-remainder coordinates use the explicit list printed at each prime power. -/
namespace HomPinIsoTransfer
open HomTransfer HomHardness HomHardness.CommonInput HomRelCode HomExplicitSAT
open HomPhysicalTransfer HomCRT HomTransfer.EffectiveIso
noncomputable section
variable {σ : Signature.{0}} [Fintype σ.Symbol] {n : ℕ}

def printedCoordinates (H : Rows (σ:=σ) n) (symbols : List σ.Symbol) (m : ℕ)
    (i : Fin m.primeFactors.card) : CountingProblem :=
  let p := (primeIndex m i).val
  taggedFamily (printedFamily H symbols p (m.factorization p))

theorem fixed_modulus_printed (H : Rows (σ:=σ) n) (symbols : List σ.Symbol)
    (hs : ∀ r, r ∈ symbols) (m : ℕ) (hm : 0 < m) :
    PolyTuringLe (plainProblem symbols (originalBad H) m) (taggedFamily (printedCoordinates H symbols m)) ∧
    PolyTuringLe (taggedFamily (printedCoordinates H symbols m)) (plainProblem symbols (originalBad H) m) := by
  let A (i : Fin m.primeFactors.card) := plainProblem symbols (originalBad H) (factor m i)
  let B := printedCoordinates H symbols m
  have ha (i) : Function.Injective (A i).encode := prefix_injective (input_prefix symbols hs)
  have hb (i) : Function.Injective (B i).encode :=
    taggedFamily_encode_injective _ (fun _ => prefix_injective (pins_prefix symbols hs))
  have ba : ∀ x,(taggedFamily A).value x ≤ m := by
    rintro ⟨i,x⟩
    exact (Nat.mod_lt _ (factor_pos m i)).le.trans (factor_le m hm i)
  have bb : ∀ x,(taggedFamily B).value x ≤ m := by
    rintro ⟨i,j,x⟩
    have hmem := (primeIndex m i).property
    exact (Nat.mod_lt _ (Nat.prime_of_mem_primeFactors hmem).pos).le.trans
      (Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors hmem))
  have each (i : Fin m.primeFactors.card) : PolyTuringLe (A i) (B i) ∧ PolyTuringLe (B i) (A i) :=
    prime_power_printed H symbols hs (Nat.prime_of_mem_primeFactors (primeIndex m i).property)
  have hc := plain_mod_primePowers_iff symbols hs (originalBad H) m hm
  exact ⟨hc.1.trans_bounded _ _ _ (lift_family A B hb bb (fun i => (each i).1)) m m ba bb,
    (lift_family B A ha ba (fun i => (each i).2)).trans_bounded _ _ _ hc.2 m m ba
      (fun _ => (Nat.mod_lt _ hm).le)⟩

end
end HomPinIsoTransfer
#print axioms HomPinIsoTransfer.fixed_modulus_printed

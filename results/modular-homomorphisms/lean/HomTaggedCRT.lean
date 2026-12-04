import HomTaggedPost
import HomMachineCRT

open HomHardness HomHardness.CommonInput

namespace HomCRT
noncomputable section

/-- The entire tagged coordinate family reduces to one ordinary modulus-m
oracle, on literal encoded words; modulus one is included. -/
theorem tagged_primePowers_to_mod (A : CountingProblem)
    (hA : Function.Injective A.encode) (m : ℕ) (hm : 0<m) :
    PolyTuringLe (taggedFamily (coordinateFamily A m)) (modProblem A m) := by
  let v : ∀ i : Fin m.primeFactors.card, (coordinateFamily A m i).Input → Fin (m+1) :=
    fun _ x => ⟨A.value x % m,Nat.lt_succ_of_le (Nat.mod_lt _ hm).le⟩
  exact polyTuringLe_taggedPost _ _ hA (fun _ x => x) (fun _ _ => rfl)
    v (fun _ _ => rfl) (fun i x => coords m hm x.val i)
    (fun i x => project_mod m _ (A.value x) hm.ne' (primeIndex m i).property)

/-- Both directions use actual fixed finite-control oracle word machines. -/
theorem mod_primePowers_iff (A : CountingProblem)
    (hA : Function.Injective A.encode) (m : ℕ) (hm : 0<m) :
    PolyTuringLe (modProblem A m) (taggedFamily (coordinateFamily A m)) ∧
    PolyTuringLe (taggedFamily (coordinateFamily A m)) (modProblem A m) :=
  ⟨mod_to_primePowers A hA m hm,tagged_primePowers_to_mod A hA m hm⟩

/-- The family is actually empty at modulus one; both reductions still hold. -/
theorem modulus_one (A : CountingProblem) (hA : Function.Injective A.encode) :
    PolyTuringLe (modProblem A 1) (taggedFamily (coordinateFamily A 1)) ∧
    PolyTuringLe (taggedFamily (coordinateFamily A 1)) (modProblem A 1) :=
  mod_primePowers_iff A hA 1 (by omega)

end
end HomCRT

namespace HomRelCode
open HomTransfer HomExplicitSAT
variable {σ : Signature.{0}} {h : ℕ}

/-- Physical ordinary relational-homomorphism count at fixed target:
the tagged family of prime-power residue problems uses one untagged
ordinary composite-modulus query on precisely the original encoded source. -/
theorem plain_tagged_primePowers_to_mod (symbols : List σ.Symbol)
    (hs : ∀ r,r∈symbols) (bad : ∀ r,List (Row σ r h)) (m : ℕ) (hm : 0<m) :
    PolyTuringLe
      (taggedFamily (fun i => plainProblem symbols bad (HomCRT.factor m i)))
      (plainProblem symbols bad m) :=
  HomCRT.tagged_primePowers_to_mod (plainCount symbols bad)
    (prefix_injective (input_prefix symbols hs)) m hm

theorem plain_mod_primePowers_iff (symbols : List σ.Symbol)
    (hs : ∀ r,r∈symbols) (bad : ∀ r,List (Row σ r h)) (m : ℕ) (hm : 0<m) :
    PolyTuringLe (plainProblem symbols bad m)
      (taggedFamily (fun i => plainProblem symbols bad (HomCRT.factor m i))) ∧
    PolyTuringLe
      (taggedFamily (fun i => plainProblem symbols bad (HomCRT.factor m i)))
      (plainProblem symbols bad m) :=
  ⟨plain_mod_to_primePowers symbols hs bad m hm,
    plain_tagged_primePowers_to_mod symbols hs bad m hm⟩

end HomRelCode

#print axioms HomCRT.tagged_primePowers_to_mod
#print axioms HomCRT.mod_primePowers_iff
#print axioms HomCRT.modulus_one
#print axioms HomRelCode.plain_tagged_primePowers_to_mod
#print axioms HomRelCode.plain_mod_primePowers_iff

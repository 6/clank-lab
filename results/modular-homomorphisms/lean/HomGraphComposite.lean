import HomCompositeClosure

open HomTransfer HomHardness HomHardness.CommonInput HomExplicitSAT HomRelCode
namespace HomGraphComposite
noncomputable section
variable {σ : Signature.{0}} {h : ℕ} [Fintype σ.Symbol]
variable (symbols : List σ.Symbol) (hs : ∀ r, r ∈ symbols)
variable (bad : ∀ r, List (Row σ r h))

def survivorFamily (p a : ℕ)
    (i : Fin (HomCost.actualSurvivors (target bad) p a).length) : CountingProblem :=
  pinnedProblem symbols (survivorBad (HomCost.actualSurvivors (target bad) p a)[i]) p

theorem survivorFamily_bound {p a : ℕ} (hp : 0 < p) :
    ∀ x, (taggedFamily (survivorFamily symbols bad p a)).value x ≤ p := by
  rintro ⟨i,x⟩
  exact pinned_bound _ _ hp x

/- Unconditional modular-SAT membership after the physical prime-power transfer.
The sole premise is the checked forward transfer being integrated by the lead. -/
include hs in
theorem primePower_upper {p a : ℕ} (hp : 0 < p)
    (forward : PolyTuringLe (plainProblem symbols bad (p^a))
      (taggedFamily (survivorFamily symbols bad p a))) :
    PolyTuringLe (plainProblem symbols bad (p^a)) (satProblem p) := by
  have hu : PolyTuringLe (taggedFamily (survivorFamily symbols bad p a)) (satProblem p) :=
    polyTuringLe_taggedFamily _ _ (satOracle_correct p)
      (fun i => pinned_upper symbols hs _ p)
  exact PolyTuringLe.trans_bounded _ _ _ forward hu p p
    (survivorFamily_bound symbols bad hp) (sat_bound hp)

theorem primePower_easy {p a : ℕ} (hp : 0 < p)
    (forward : PolyTuringLe (plainProblem symbols bad (p^a))
      (taggedFamily (survivorFamily symbols bad p a)))
    (easy : ∀ i, InFP (survivorFamily symbols bad p a i)) :
    InFP (plainProblem symbols bad (p^a)) :=
  inFP_of_reduction _ _ forward (inFP_tagged _ easy) p
    (survivorFamily_bound symbols bad hp)

/- A hard survivor remains hard at the original prime-power problem. -/
include hs in
theorem primePower_hard {p a : ℕ} (hp : 0 < p)
    (backward : PolyTuringLe (taggedFamily (survivorFamily symbols bad p a))
      (plainProblem symbols bad (p^a)))
    (i : Fin (HomCost.actualSurvivors (target bad) p a).length)
    (hard : PolyTuringLe (satProblem p) (survivorFamily symbols bad p a i)) :
    PolyTuringLe (satProblem p) (plainProblem symbols bad (p^a)) := by
  have hi : PolyTuringLe (survivorFamily symbols bad p a i)
      (taggedFamily (survivorFamily symbols bad p a)) :=
    polyTuringLe_projection _ (fun _ => prefix_injective (pins_prefix symbols hs)) i
  have hback := PolyTuringLe.trans_bounded _ _ _ hi backward p (p^a)
    (survivorFamily_bound symbols bad hp) (plain_bound symbols bad (pow_pos hp a))
  exact PolyTuringLe.trans_bounded _ _ _ hard hback p (p^a)
    (pinned_bound symbols _ hp) (plain_bound symbols bad (pow_pos hp a))

omit [Fintype σ.Symbol] in
include hs in
theorem composite_easy (m : ℕ) (hm : 0 < m)
    (easy : ∀ i : Fin m.primeFactors.card,
      InFP (plainProblem symbols bad (HomCRT.factor m i))) :
    InFP (plainProblem symbols bad m) := by
  apply inFP_of_reduction _ _ (plain_mod_to_primePowers symbols hs bad m hm)
    (inFP_tagged _ easy) m
  rintro ⟨i,x⟩
  exact (plain_bound symbols bad (HomCRT.factor_pos m i) x).trans
    (HomCRT.factor_le m hm i)

omit [Fintype σ.Symbol] in
include hs in
theorem composite_hard (m : ℕ) (hm : 0 < m)
    (i : Fin m.primeFactors.card) (p : ℕ)
    (hard : PolyTuringLe (satProblem p)
      (plainProblem symbols bad (HomCRT.factor m i))) :
    PolyTuringLe (satProblem p) (plainProblem symbols bad m) :=
  PolyTuringLe.trans_bounded _ _ _ hard
    (plain_primePower_to_mod symbols hs bad m hm i) (HomCRT.factor m i) m
    (plain_bound symbols bad (HomCRT.factor_pos m i)) (plain_bound symbols bad hm)

/- The upper class for a composite modulus has one modular-SAT coordinate
for each distinct prime factor; every machine here acts on literal words. -/
omit [Fintype σ.Symbol] in
include hs in
theorem composite_upper (m : ℕ) (hm : 0 < m)
    (upper : ∀ i : Fin m.primeFactors.card,
      PolyTuringLe (plainProblem symbols bad (HomCRT.factor m i))
        (satProblem (HomCRT.primeIndex m i).val)) :
    PolyTuringLe (plainProblem symbols bad m)
      (taggedFamily (fun i : Fin m.primeFactors.card =>
        satProblem (HomCRT.primeIndex m i).val)) := by
  let B : Fin m.primeFactors.card → CountingProblem :=
    fun i => satProblem (HomCRT.primeIndex m i).val
  have hB : ∀ x, (taggedFamily B).value x ≤ m := by
    rintro ⟨i,x⟩
    have hpi := Nat.prime_of_mem_primeFactors (HomCRT.primeIndex m i).property
    exact (sat_bound hpi.pos x).trans
      (Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors (HomCRT.primeIndex m i).property))
  have each (i : Fin m.primeFactors.card) :
      PolyTuringLe (plainProblem symbols bad (HomCRT.factor m i)) (taggedFamily B) := by
    have hj : PolyTuringLe (B i) (taggedFamily B) :=
      polyTuringLe_projection B (fun _ => cnf_encode_injective) i
    exact PolyTuringLe.trans_bounded _ _ _ (upper i) hj
      (HomCRT.primeIndex m i).val m
      (sat_bound (Nat.prime_of_mem_primeFactors (HomCRT.primeIndex m i).property).pos) hB
  have htag : PolyTuringLe
      (taggedFamily (fun i => plainProblem symbols bad (HomCRT.factor m i)))
      (taggedFamily B) :=
    polyTuringLe_taggedFamily _ _
      (givesAnswers_of_injective _ (taggedFamily_encode_injective B (fun _ => cnf_encode_injective))) each
  apply PolyTuringLe.trans_bounded _ _ _
    (plain_mod_to_primePowers symbols hs bad m hm) htag m m _ hB
  rintro ⟨i,x⟩
  exact (plain_bound symbols bad (HomCRT.factor_pos m i) x).trans
    (HomCRT.factor_le m hm i)

end
end HomGraphComposite

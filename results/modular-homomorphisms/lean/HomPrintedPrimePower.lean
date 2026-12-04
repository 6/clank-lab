import HomPositivePrintedTransfer
import HomRelationalTransfer

namespace HomPinIsoTransfer
open HomTransfer HomTransfer.EffectiveIso HomRelCode HomExplicitSAT HomHardness HomHardness.CommonInput HomCost
noncomputable section
variable {σ : Signature.{0}} [Fintype σ.Symbol] {n : ℕ}

def originalBad (H : Rows (σ:=σ) n) : ∀ r,List (Row σ r n) :=
  forbiddenRows (relations H) (Equiv.refl (Fin n))

omit [Fintype σ.Symbol] in
theorem originalBad_target (H : Rows (σ:=σ) n) : target (originalBad H) = relations H := by
  rw [originalBad,target_forbiddenRows]
  rfl

/-- The oracle family is exactly the deterministic positive-index printout of the
executable normalizer; no semantic survivor numbering occurs in the conclusion. -/
theorem prime_power_printed (H : Rows (σ:=σ) n) (symbols : List σ.Symbol)
    (hs : ∀ r,r∈symbols) {p a : ℕ} (hp : p.Prime) :
    PolyTuringLe (plainProblem symbols (originalBad H) (p^a))
      (taggedFamily (printedFamily H symbols p a)) ∧
    PolyTuringLe (taggedFamily (printedFamily H symbols p a))
      (plainProblem symbols (originalBad H) (p^a)) := by
  have hab := HomPhysicalTransfer.prime_power symbols hs (originalBad H) (a:=a) hp
  dsimp only at hab
  rw [originalBad_target] at hab
  have hbc := printed_actual H symbols hs (a:=a) hp.pos
  have ba : ∀ x,(plainProblem symbols (originalBad H) (p^a)).value x ≤ p^a :=
    fun _ => (Nat.mod_lt _ (pow_pos hp.pos a)).le
  have bb : ∀ x,(taggedFamily (HomPhysicalTransfer.pinnedFamily symbols
      (actualSurvivors (relations H) p a) p)).value x ≤ p := by
    rintro ⟨i,x⟩
    exact (Nat.mod_lt _ hp.pos).le
  have bc : ∀ x,(taggedFamily (printedFamily H symbols p a)).value x ≤ p := by
    rintro ⟨i,x⟩
    exact (Nat.mod_lt _ hp.pos).le
  exact ⟨hab.1.trans_bounded _ _ _ hbc.2 p p bb bc,
    hbc.1.trans_bounded _ _ _ hab.2 p (p^a) bb ba⟩

/-- The old threshold endpoint keeps the original host pin labels. -/
theorem above_threshold_original (H : Rows (σ:=σ) n) (symbols : List σ.Symbol)
    (hs : ∀ r,r∈symbols) {p a : ℕ} (hp : p.Prime)
    (ha : padicValNat p (Nat.card (Iso (relations H) (relations H))) < a) :
    PolyTuringLe (plainProblem symbols (originalBad H) (p^a))
      (pinnedProblem symbols (originalBad H) p) ∧
    PolyTuringLe (pinnedProblem symbols (originalBad H) p)
      (plainProblem symbols (originalBad H) (p^a)) := by
  apply HomPhysicalTransfer.above_threshold symbols hs (originalBad H) hp
  simpa only [originalBad_target] using ha

end
end HomPinIsoTransfer
#print axioms HomPinIsoTransfer.prime_power_printed
#print axioms HomPinIsoTransfer.above_threshold_original

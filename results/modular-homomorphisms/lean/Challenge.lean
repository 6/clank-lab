import HomFidelityControls

section
open HomPinIsoTransfer
open HomTransfer HomTransfer.EffectiveIso HomRelCode HomExplicitSAT HomHardness HomHardness.CommonInput HomCost
variable {σ : Signature.{0}} [Fintype σ.Symbol] {n : ℕ}

example (H : Rows (σ:=σ) n) (symbols : List σ.Symbol)
    (hs : ∀ r,r∈symbols) {p a : ℕ} (hp : p.Prime) :
    PolyTuringLe (plainProblem symbols (originalBad H) (p^a))
      (taggedFamily (printedFamily H symbols p a)) ∧
    PolyTuringLe (taggedFamily (printedFamily H symbols p a))
      (plainProblem symbols (originalBad H) (p^a)) :=
  HomPinIsoTransfer.prime_power_printed H symbols hs hp

example (H : Rows (σ:=σ) n) (symbols : List σ.Symbol)
    (hs : ∀ r,r∈symbols) {p a : ℕ} (hp : p.Prime)
    (ha : padicValNat p (Nat.card (Iso (relations H) (relations H))) < a) :
    PolyTuringLe (plainProblem symbols (originalBad H) (p^a))
      (pinnedProblem symbols (originalBad H) p) ∧
    PolyTuringLe (pinnedProblem symbols (originalBad H) p)
      (plainProblem symbols (originalBad H) (p^a)) :=
  HomPinIsoTransfer.above_threshold_original H symbols hs hp ha
end

section
open HomPinIsoTransfer
open HomTransfer HomTransfer.EffectiveIso HomRelCode HomExplicitSAT HomHardness HomHardness.CommonInput HomCost
variable {σ : Signature.{0}} [Fintype σ.Symbol] {n : ℕ}

example (H : Rows (σ:=σ) n) {p a : ℕ} (hp : p.Prime)
    (ha : padicValNat p (Nat.card (Iso (relations H) (relations H))) < a) :
    spectrum H (p^a) = [(Finset.univ, (1:ℤ))] :=
  HomPinIsoTransfer.spectrum_above H hp ha
end

section
open HomPinIsoTransfer
open HomTransfer HomHardness HomHardness.CommonInput HomRelCode HomExplicitSAT
open HomPhysicalTransfer HomCRT HomTransfer.EffectiveIso
variable {σ : Signature.{0}} [Fintype σ.Symbol] {n : ℕ}

example (H : Rows (σ:=σ) n) (symbols : List σ.Symbol)
    (hs : ∀ r, r ∈ symbols) (m : ℕ) (hm : 0 < m) :
    PolyTuringLe (plainProblem symbols (originalBad H) m) (taggedFamily (printedCoordinates H symbols m)) ∧
    PolyTuringLe (taggedFamily (printedCoordinates H symbols m)) (plainProblem symbols (originalBad H) m) :=
  HomPinIsoTransfer.fixed_modulus_printed H symbols hs m hm
end

section
open HomGraphConclusion
open HomTransfer HomTransfer.EffectiveIso HomHardness HomGraphComposite
variable {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]

example {p a : ℕ} (hp : p.Prime) (e : primeDecision H p a = true) :
    InFP (HomSimpleInputs.problem H (p^a)) :=
  HomGraphConclusion.prime_power_easy H hp e

example (m : ℕ) (hm : 0 < m) (e : compositeDecision H m = true) :
    InFP (HomSimpleInputs.problem H m) :=
  HomGraphConclusion.composite_all_easy H m hm e

example (hsq : SquareFree H) {p a : ℕ} (hp : p.Prime) :
    (primeDecision H p a = true → InFP (HomSimpleInputs.problem H (p^a))) ∧
    (primeDecision H p a = false →
      PolyTuringLe (satProblem p) (HomSimpleInputs.problem H (p^a)) ∧
      PolyTuringLe (HomSimpleInputs.problem H (p^a)) (satProblem p)) :=
  HomGraphConclusion.prime_power_dichotomy H hsq hp

example (hsq : SquareFree H) (m : ℕ) (hm : 0 < m) :
    (compositeDecision H m = true → InFP (HomSimpleInputs.problem H m)) ∧
    PolyTuringLe (HomSimpleInputs.problem H m) (hardSATFamily m (coordinateDecision H m)) ∧
    PolyTuringLe (hardSATFamily m (coordinateDecision H m)) (HomSimpleInputs.problem H m) :=
  HomGraphConclusion.fixed_modulus_dichotomy H hsq m hm
end

/-- info: 'HomPinIsoTransfer.prime_power_printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HomPinIsoTransfer.prime_power_printed

/-- info: 'HomPinIsoTransfer.above_threshold_original' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HomPinIsoTransfer.above_threshold_original

/-- info: 'HomPinIsoTransfer.spectrum_above' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HomPinIsoTransfer.spectrum_above

/-- info: 'HomPinIsoTransfer.fixed_modulus_printed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HomPinIsoTransfer.fixed_modulus_printed

/-- info: 'HomGraphConclusion.prime_power_easy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HomGraphConclusion.prime_power_easy

/-- info: 'HomGraphConclusion.composite_all_easy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms HomGraphConclusion.composite_all_easy

/-- info: 'HomGraphConclusion.prime_power_dichotomy' depends on axioms: [propext,
 Classical.choice,
 HomHardness.gls_theorem_1_5,
 Quot.sound] -/
#guard_msgs in #print axioms HomGraphConclusion.prime_power_dichotomy

/-- info: 'HomGraphConclusion.fixed_modulus_dichotomy' depends on axioms: [propext,
 Classical.choice,
 HomHardness.gls_theorem_1_5,
 Quot.sound] -/
#guard_msgs in #print axioms HomGraphConclusion.fixed_modulus_dichotomy

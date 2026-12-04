import HomPrintedPrimePower

namespace HomPinIsoTransfer
open HomTransfer HomTransfer.EffectiveIso HomRelCode HomExplicitSAT HomHardness HomHardness.CommonInput HomCost
noncomputable section
variable {σ : Signature.{0}} [Fintype σ.Symbol] {n : ℕ}

/-- Above the exact automorphism threshold there is exactly one printed row. -/
theorem positiveIndices_length_above (H : Rows (σ:=σ) n) {p a : ℕ} (hp : p.Prime)
    (ha : padicValNat p (Nat.card (Iso (relations H) (relations H))) < a) :
    (positiveIndices H p a).length = 1 := by
  have hc := Fintype.card_congr ((printedLabels H p a).trans
    (executableActualEquiv H (pow_pos hp.pos a)))
  simp only [Fintype.card_fin] at hc
  exact hc.trans (actualSurvivors_length_above (relations H) hp ha)

/-- The sole surviving printed subset is literally all vertices, with integer coefficient one. -/
theorem printed_above (H : Rows (σ:=σ) n) {p a : ℕ} (hp : p.Prime)
    (ha : padicValNat p (Nat.card (Iso (relations H) (relations H))) < a)
    (i : Fin (positiveIndices H p a).length) :
    printedRow H p a i = Finset.univ ∧
      normalCoefficients H (p^a) (positiveIndices H p a)[i] = 1 := by
  let j := executableActualEquiv H (pow_pos hp.pos a) (printedLabels H p a i)
  have hm := matched_actual H (pow_pos hp.pos a) (printedLabels H p a i)
  have ha' := actualSurvivors_above (relations H) hp ha j
  obtain ⟨e⟩ := hm.2
  obtain ⟨e'⟩ := ha'.2
  have hc := Nat.card_congr (e.trans e'.symm).1
  have hcx : Nat.card (printedRow H p a i) = Nat.card (Fin n) := hc
  have hcard : (printedRow H p a i).card = n := by
    rw [natCard_finset] at hcx
    simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using hcx
  constructor
  · exact Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by simpa using hcard.ge)
  · have hnat := hm.1
    have hone : (actualSurvivors (relations H) p a)[j].coefficient = 1 := ha'.1
    have hpos := (printedLabels H p a i).property
    change 0 < normalCoefficients H (p^a) (positiveIndices H p a)[i] at hpos
    change (actualSurvivors (relations H) p a)[j].coefficient =
      (normalCoefficients H (p^a) (positiveIndices H p a)[i]).toNat at hnat
    omega

/-- The complete deterministic positive-spectrum printout is the full host with coefficient one. -/
theorem spectrum_above (H : Rows (σ:=σ) n) {p a : ℕ} (hp : p.Prime)
    (ha : padicValNat p (Nat.card (Iso (relations H) (relations H))) < a) :
    spectrum H (p^a) = [(Finset.univ, (1:ℤ))] := by
  obtain ⟨j,hj⟩ := List.length_eq_one_iff.mp (positiveIndices_length_above H hp ha)
  have h0 := printed_above H hp ha ⟨0,by simp [hj]⟩
  simp only [printedRow,hj,List.getElem_cons_zero] at h0
  change indexed H j = Finset.univ ∧ normalCoefficients H (p^a) j = 1 at h0
  rw [spectrum_printout,hj,List.map_singleton,h0.1,h0.2]

/-- In particular this includes the empty host, for every positive exponent. -/
theorem printed_empty (H : Rows (σ:=σ) 0) {p a : ℕ} (hp : p.Prime) (ha : 1 ≤ a) :
    (positiveIndices H p a).length = 1 ∧
      spectrum H (p^a) = [(Finset.univ, (1:ℤ))] := by
  have ht : padicValNat p (Nat.card (Iso (relations H) (relations H))) < a := by
    rw [auto_card_empty (relations H)]
    simpa using ha
  exact ⟨positiveIndices_length_above H hp ht,spectrum_above H hp ht⟩

end
end HomPinIsoTransfer
#print axioms HomPinIsoTransfer.positiveIndices_length_above
#print axioms HomPinIsoTransfer.printed_above

#print axioms HomPinIsoTransfer.spectrum_above
#print axioms HomPinIsoTransfer.printed_empty

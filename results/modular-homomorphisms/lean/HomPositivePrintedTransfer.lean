import HomExecutablePinTransfer

namespace HomPinIsoTransfer
open HomTransfer HomTransfer.EffectiveIso HomRelCode HomExplicitSAT HomHardness HomHardness.CommonInput HomCost
noncomputable section
variable {σ : Signature.{0}} [Fintype σ.Symbol] {n : ℕ}

def positiveIndices (H : Rows (σ:=σ) n) (p a : ℕ) : List (Fin (representatives H).length) :=
  (List.finRange (representatives H).length).filter
    (fun i => decide (0 < normalCoefficients H (p^a) i))

def printedLabels (H : Rows (σ:=σ) n) (p a : ℕ) :
    Fin (positiveIndices H p a).length ≃ Positive H p a :=
  Equiv.ofBijective (fun i => ⟨(positiveIndices H p a)[i],by
    have hm := List.getElem_mem (l:=positiveIndices H p a) i.isLt
    exact of_decide_eq_true (List.mem_filter.mp hm).2⟩) (by
    constructor
    · intro i j hij
      apply Fin.ext
      exact (List.Nodup.getElem_inj_iff ((List.nodup_finRange _).filter _)).mp
        (congrArg Subtype.val hij)
    · intro j
      have hm : j.val ∈ positiveIndices H p a := by simp [positiveIndices,j.property]
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp hm
      exact ⟨⟨i,hi⟩,Subtype.ext he⟩)

def printedRow (H : Rows (σ:=σ) n) (p a : ℕ)
    (i : Fin (positiveIndices H p a).length) : Finset (Fin n) :=
  indexed H (positiveIndices H p a)[i]

def printedFamily (H : Rows (σ:=σ) n) (symbols : List σ.Symbol) (p a : ℕ) :
    Fin (positiveIndices H p a).length → CountingProblem :=
  fun i => pinnedProblem symbols
    (forbiddenRows ((table H).template (positiveIndices H p a)[i]).relations
      (vertexLabels ((table H).template (positiveIndices H p a)[i]).Vertex)) p

theorem printed_actual (H : Rows (σ:=σ) n) (symbols : List σ.Symbol) (hs : ∀ r,r∈symbols)
    {p a : ℕ} (hp : 0<p) :
    PolyTuringLe (taggedFamily (printedFamily H symbols p a))
      (taggedFamily (HomPhysicalTransfer.pinnedFamily symbols
        (actualSurvivors (relations H) p a) p)) ∧
    PolyTuringLe (taggedFamily (HomPhysicalTransfer.pinnedFamily symbols
        (actualSurvivors (relations H) p a) p))
      (taggedFamily (printedFamily H symbols p a)) := by
  let idx := (printedLabels H p a).trans (executableActualEquiv H (pow_pos hp a))
  let sizesA := fun i : Fin (positiveIndices H p a).length =>
    Nat.card ((table H).template (positiveIndices H p a)[i]).Vertex
  let sizesB := fun j : Fin (actualSurvivors (relations H) p a).length =>
    Nat.card (actualSurvivors (relations H) p a)[j].Vertex
  let badA := fun i : Fin (positiveIndices H p a).length => forbiddenRows
    ((table H).template (positiveIndices H p a)[i]).relations
    (vertexLabels ((table H).template (positiveIndices H p a)[i]).Vertex)
  let badB := fun j : Fin (actualSurvivors (relations H) p a).length =>
    survivorBad (actualSurvivors (relations H) p a)[j]
  apply tagged_equiv symbols hs sizesA sizesB badA badB hp idx
  intro i
  exact numberedIso ((matched_actual H (pow_pos hp a) (printedLabels H p a i)).2.some)


/-- The exact effective-normalizer printout, in its deterministic representative order. -/
theorem spectrum_printout (H : Rows (σ:=σ) n) (p a : ℕ) :
    spectrum H (p^a) = (positiveIndices H p a).map
      (fun i => (indexed H i,normalCoefficients H (p^a) i)) := rfl

theorem printed_coefficient_match (H : Rows (σ:=σ) n) {p a : ℕ} (hq : 0<p^a)
    (i : Fin (positiveIndices H p a).length) :
    (actualSurvivors (relations H) p a)[executableActualEquiv H hq
      (printedLabels H p a i)].coefficient =
      (normalCoefficients H (p^a) (positiveIndices H p a)[i]).toNat :=
  (matched_actual H hq (printedLabels H p a i)).1

/-- A printed target is literally the host induced on its printed subset. -/
theorem printed_target_induced (H : Rows (σ:=σ) n) (p a : ℕ)
    (i : Fin (positiveIndices H p a).length) :
    ((table H).template (positiveIndices H p a)[i]).relations =
      induced (relations H) (printedRow H p a i) := rfl

end
end HomPinIsoTransfer
#print axioms HomPinIsoTransfer.printed_actual

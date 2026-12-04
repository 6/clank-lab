import HomPinIsoTransfer
import HomPhysicalForward

namespace HomPinIsoTransfer
open HomTransfer HomExplicitSAT HomRelCode HomHardness HomHardness.CommonInput HomCost
noncomputable section
variable {σ : Signature.{0}} [Fintype σ.Symbol]

def numberedIso {A B : Type} [Finite A] [Finite B]
    {T : Relations σ A} {U : Relations σ B} (e : Iso T U) :
    Iso (target (forbiddenRows T (vertexLabels A)))
      (target (forbiddenRows U (vertexLabels B))) := by
  rw [target_forbiddenRows,target_forbiddenRows]
  refine ⟨((vertexLabels A).trans e.1).trans (vertexLabels B).symm,?_⟩
  intro r t
  change U r (vertexLabels B ∘ ((vertexLabels B).symm ∘ e.1 ∘ vertexLabels A) ∘ t) ↔
    T r (vertexLabels A ∘ t)
  simpa only [Function.comp_def,Equiv.apply_symm_apply] using
    e.2 r (vertexLabels A ∘ t)

open HomTransfer.EffectiveIso
variable {n : ℕ} (H : HomTransfer.EffectiveIso.Rows (σ:=σ) n)

abbrev Positive (p a : ℕ) :=
  {i : Fin (representatives H).length // 0 < normalCoefficients H (p^a) i}

def positiveLabels (p a : ℕ) : Fin (Nat.card (Positive H p a)) ≃ Positive H p a :=
  vertexLabels (Positive H p a)

def executableFamily (symbols : List σ.Symbol) (p a : ℕ) :
    Fin (Nat.card (Positive H p a)) → CountingProblem :=
  fun i => pinnedProblem symbols
    (forbiddenRows ((table H).template (positiveLabels H p a i).val).relations
      (vertexLabels ((table H).template (positiveLabels H p a i).val).Vertex)) p

def executableIndex {p a : ℕ} (hq : 0<p^a) :
    Fin (Nat.card (Positive H p a)) ≃ Fin (actualSurvivors (relations H) p a).length :=
  (positiveLabels H p a).trans (executableActualEquiv H hq)

theorem executable_actual (symbols : List σ.Symbol) (hs : ∀ r,r∈symbols)
    {p a : ℕ} (hp : 0<p) :
    PolyTuringLe (taggedFamily (executableFamily H symbols p a))
      (taggedFamily (HomPhysicalTransfer.pinnedFamily symbols
        (actualSurvivors (relations H) p a) p)) ∧
    PolyTuringLe (taggedFamily (HomPhysicalTransfer.pinnedFamily symbols
        (actualSurvivors (relations H) p a) p))
      (taggedFamily (executableFamily H symbols p a)) := by
  let idx := executableIndex H (pow_pos hp a)
  let sizesA := fun i : Fin (Nat.card (Positive H p a)) =>
    Nat.card ((table H).template (positiveLabels H p a i).val).Vertex
  let sizesB := fun j : Fin (actualSurvivors (relations H) p a).length =>
    Nat.card (actualSurvivors (relations H) p a)[j].Vertex
  let badA := fun i => forbiddenRows
    ((table H).template (positiveLabels H p a i).val).relations
    (vertexLabels ((table H).template (positiveLabels H p a i).val).Vertex)
  let badB := fun j : Fin (actualSurvivors (relations H) p a).length => survivorBad (actualSurvivors (relations H) p a)[j]
  apply tagged_equiv symbols hs sizesA sizesB badA badB hp idx
  intro i
  exact numberedIso ((matched_actual H (pow_pos hp a) (positiveLabels H p a i)).2.some)

end
end HomPinIsoTransfer
#print axioms HomPinIsoTransfer.numberedIso
#print axioms HomPinIsoTransfer.executable_actual

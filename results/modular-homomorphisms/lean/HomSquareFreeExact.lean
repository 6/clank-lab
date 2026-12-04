import HomHardCoordinates

open HomTransfer HomHardness HomHardness.CommonInput HomExplicitSAT HomRelCode
open HomTransfer.EffectiveIso
namespace HomGraphComposite
noncomputable section
local instance : Fintype simpleGraphSignature.Symbol := inferInstanceAs (Fintype Unit)
variable {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]

def coordinateDecision (m : ℕ) (i : Fin m.primeFactors.card) : Bool :=
  hostDecision (graphRows H) (coordinatePrime m i) (coordinateExponent m i)
    (graphGood H (coordinatePrime m i))

theorem no_hard_coordinates_iff (m : ℕ) :
    Fintype.card {i : Fin m.primeFactors.card // coordinateDecision H m i = false} = 0 ↔
      compositeDecision H m = true := by
  rw [hardIndex_empty_iff]
  simp only [compositeDecision, decide_eq_true_eq]
  rfl

variable (bad : ∀ r, List (Row simpleGraphSignature r h))
variable (hbad : target bad = simpleGraphRelations H)

include hbad in
theorem coordinateDecision_correct (m : ℕ) (i : Fin m.primeFactors.card) :
    coordinateDecision H m i = true ↔
      ∀ j : Fin (HomCost.actualSurvivors (target bad)
        (coordinatePrime m i) (coordinateExponent m i)).length,
      GraphEasy (coordinatePrime m i)
        (HomCost.actualSurvivors (target bad)
          (coordinatePrime m i) (coordinateExponent m i))[j].relations := by
  rw [hbad]
  exact hostDecision_graph_actual_iff H (coordinatePrime_prime m i).pos
    (pow_pos (coordinatePrime_prime m i).pos _)

include hbad in
theorem squareFree_composite_exact
    (hH : SquareFree H) (m : ℕ) (hm : 0 < m)
    (forward : ∀ p a : ℕ, p.Prime →
      PolyTuringLe (plainProblem (σ := simpleGraphSignature) [()] bad (p^a))
        (taggedFamily (survivorFamily (σ := simpleGraphSignature) [()] bad p a)))
    (backward : ∀ p a : ℕ, p.Prime →
      PolyTuringLe (taggedFamily (survivorFamily (σ := simpleGraphSignature) [()] bad p a))
        (plainProblem (σ := simpleGraphSignature) [()] bad (p^a)))
    (easy : ∀ (p a : ℕ) (_ : p.Prime)
      (j : Fin (HomCost.actualSurvivors (target bad) p a).length),
      GraphEasy p (HomCost.actualSurvivors (target bad) p a)[j].relations →
        InFP (survivorFamily (σ := simpleGraphSignature) [()] bad p a j))
    (hard : SquareFree H → ∀ (p a : ℕ) (_ : p.Prime)
      (j : Fin (HomCost.actualSurvivors (target bad) p a).length),
      ¬GraphEasy p (HomCost.actualSurvivors (target bad) p a)[j].relations →
        PolyTuringLe (satProblem p) (survivorFamily (σ := simpleGraphSignature) [()] bad p a j)) :
    PolyTuringLe (plainProblem (σ := simpleGraphSignature) [()] bad m)
      (hardSATFamily m (coordinateDecision H m)) ∧
    PolyTuringLe (hardSATFamily m (coordinateDecision H m))
      (plainProblem (σ := simpleGraphSignature) [()] bad m) := by
  classical
  have hs : ∀ r : simpleGraphSignature.Symbol, r ∈ ([()] : List simpleGraphSignature.Symbol) := by
    intro r; cases r; simp
  have hfactor (i : Fin m.primeFactors.card) :
      HomCRT.factor m i = coordinatePrime m i ^ coordinateExponent m i := rfl
  apply composite_hard_coordinates (σ := simpleGraphSignature) [()] hs bad m hm
    (coordinateDecision H m)
  · intro i hi
    have he := (coordinateDecision_correct H bad hbad m i).mp hi
    rw [hfactor]
    exact primePower_easy (σ := simpleGraphSignature) [()] bad (coordinatePrime_prime m i).pos
      (forward _ _ (coordinatePrime_prime m i))
      (fun j => easy _ _ (coordinatePrime_prime m i) j (he j))
  · intro i _
    rw [hfactor]
    exact primePower_upper (σ := simpleGraphSignature) [()] hs bad (coordinatePrime_prime m i).pos
      (forward _ _ (coordinatePrime_prime m i))
  · intro i hi
    have hn : ¬(∀ j : Fin (HomCost.actualSurvivors (target bad)
        (coordinatePrime m i) (coordinateExponent m i)).length,
        GraphEasy (coordinatePrime m i)
          (HomCost.actualSurvivors (target bad)
            (coordinatePrime m i) (coordinateExponent m i))[j].relations) := by
      intro he
      have ht := (coordinateDecision_correct H bad hbad m i).mpr he
      rw [hi] at ht
      cases ht
    obtain ⟨j,hj⟩ := by simpa only [not_forall] using hn
    rw [hfactor]
    exact primePower_hard (σ := simpleGraphSignature) [()] hs bad (coordinatePrime_prime m i).pos
      (backward _ _ (coordinatePrime_prime m i)) j
      (hard hH _ _ (coordinatePrime_prime m i) j hj)

end
end HomGraphComposite

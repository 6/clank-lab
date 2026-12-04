import HomGraphComposite

open HomTransfer HomHardness HomHardness.CommonInput HomExplicitSAT HomRelCode
open HomTransfer.EffectiveIso
namespace HomGraphComposite
noncomputable section
local instance : Fintype simpleGraphSignature.Symbol := inferInstanceAs (Fintype Unit)
variable {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]

def compositeDecision (m : ℕ) : Bool := decide
  (∀ i : Fin m.primeFactors.card,
    hostDecision (graphRows H) (HomCRT.primeIndex m i).val
      (m.factorization (HomCRT.primeIndex m i).val)
      (graphGood H (HomCRT.primeIndex m i).val) = true)

variable (bad : ∀ r, List (Row simpleGraphSignature r h))
variable (hbad : target bad = simpleGraphRelations H)

def coordinatePrime (m : ℕ) (i : Fin m.primeFactors.card) := (HomCRT.primeIndex m i).val
def coordinateExponent (m : ℕ) (i : Fin m.primeFactors.card) :=
  m.factorization (coordinatePrime m i)

theorem coordinatePrime_prime (m : ℕ) (i : Fin m.primeFactors.card) :
    (coordinatePrime m i).Prime :=
  Nat.prime_of_mem_primeFactors (HomCRT.primeIndex m i).property

include hbad in
theorem compositeDecision_correct (m : ℕ) :
    compositeDecision H m = true ↔
      ∀ i : Fin m.primeFactors.card,
      ∀ j : Fin (HomCost.actualSurvivors (target bad)
        (coordinatePrime m i) (coordinateExponent m i)).length,
      GraphEasy (coordinatePrime m i)
        (HomCost.actualSurvivors (target bad)
          (coordinatePrime m i) (coordinateExponent m i))[j].relations := by
  rw [compositeDecision, decide_eq_true_eq]
  apply forall_congr'
  intro i
  rw [hbad]
  exact hostDecision_graph_actual_iff H (coordinatePrime_prime m i).pos
    (pow_pos (coordinatePrime_prime m i).pos _)

/- Exact assembly at the ordinary, unpinned, literal row-list problem.
Temporary inputs are the prime-power machines and the two prime graph laws.
No complexity separation is presumed, so the two conclusions are implications. -/
include hbad in
theorem squareFree_composite_dichotomy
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
    (compositeDecision H m = true → InFP (plainProblem (σ := simpleGraphSignature) [()] bad m)) ∧
    (compositeDecision H m = false →
      ∃ i : Fin m.primeFactors.card,
        PolyTuringLe (satProblem (coordinatePrime m i)) (plainProblem (σ := simpleGraphSignature) [()] bad m)) ∧
    PolyTuringLe (plainProblem (σ := simpleGraphSignature) [()] bad m)
      (taggedFamily (fun i : Fin m.primeFactors.card => satProblem (coordinatePrime m i))) := by
  classical
  have hs : ∀ r : simpleGraphSignature.Symbol, r ∈ ([()] : List simpleGraphSignature.Symbol) := by
    intro r; cases r; simp
  have hfactor (i : Fin m.primeFactors.card) :
      HomCRT.factor m i = coordinatePrime m i ^ coordinateExponent m i := rfl
  constructor
  · intro hd
    have he := (compositeDecision_correct H bad hbad m).mp hd
    apply composite_easy (σ := simpleGraphSignature) [()] hs bad m hm
    intro i
    rw [hfactor]
    exact primePower_easy (σ := simpleGraphSignature) [()] bad (coordinatePrime_prime m i).pos
      (forward _ _ (coordinatePrime_prime m i))
      (fun j => easy _ _ (coordinatePrime_prime m i) j (he i j))
  constructor
  · intro hd
    have hn : ¬(∀ i : Fin m.primeFactors.card,
        ∀ j : Fin (HomCost.actualSurvivors (target bad)
          (coordinatePrime m i) (coordinateExponent m i)).length,
        GraphEasy (coordinatePrime m i)
          (HomCost.actualSurvivors (target bad)
            (coordinatePrime m i) (coordinateExponent m i))[j].relations) := by
      intro he
      have ht := (compositeDecision_correct H bad hbad m).mpr he
      rw [hd] at ht
      cases ht
    obtain ⟨i,j,hj⟩ := by simpa only [not_forall] using hn
    refine ⟨i, composite_hard (σ := simpleGraphSignature) [()] hs bad m hm i (coordinatePrime m i) ?_⟩
    rw [hfactor]
    exact primePower_hard (σ := simpleGraphSignature) [()] hs bad (coordinatePrime_prime m i).pos
      (backward _ _ (coordinatePrime_prime m i)) j
      (hard hH _ _ (coordinatePrime_prime m i) j hj)
  · apply composite_upper (σ := simpleGraphSignature) [()] hs bad m hm
    intro i
    rw [hfactor]
    exact primePower_upper (σ := simpleGraphSignature) [()] hs bad (coordinatePrime_prime m i).pos
      (forward _ _ (coordinatePrime_prime m i))

end
end HomGraphComposite

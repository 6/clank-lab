import HomRelationalTransfer
import HomSimpleGraphOracle
import HomGraphActualHardness

/-! The original simple-graph presentations, for individual prime powers and for CRT. -/
namespace HomGraphConclusion
open HomTransfer HomTransfer.EffectiveIso HomHardness HomHardness.CommonInput HomExplicitSAT HomRelCode
open HomGraphComposite HomPhysicalTransfer
noncomputable section
local instance : Fintype simpleGraphSignature.Symbol := inferInstanceAs (Fintype Unit)

variable {h : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj]

def forbidden (r : simpleGraphSignature.Symbol) : List (Row simpleGraphSignature r h) :=
  forbiddenRows (simpleGraphRelations H) (Equiv.refl _) r

omit [DecidableRel H.Adj] in
theorem forbidden_correct : target (forbidden H)=simpleGraphRelations H := by
  change target (forbiddenRows (simpleGraphRelations H) (Equiv.refl _)) = _
  rw [target_forbiddenRows]
  rfl

def primeDecision (p a : ℕ) : Bool := hostDecision (graphRows H) p a (graphGood H p)

def easyCoordinate (p a : ℕ) : Prop :=
  ∀ j : Fin (HomCost.actualSurvivors (target (forbidden H)) p a).length,
    GraphEasy p (HomCost.actualSurvivors (target (forbidden H)) p a)[j].relations →
      InFP (survivorFamily (σ:=simpleGraphSignature) [()] (forbidden H) p a j)

private theorem symbols_complete (r : simpleGraphSignature.Symbol) :
    r∈([()] : List simpleGraphSignature.Symbol) := by cases r; simp

omit [DecidableRel H.Adj] in
private theorem prime_transfer {p a : ℕ} (hp : p.Prime) :
    PolyTuringLe (plainProblem (σ:=simpleGraphSignature) [()] (forbidden H) (p^a))
        (taggedFamily (survivorFamily (σ:=simpleGraphSignature) [()] (forbidden H) p a)) ∧
    PolyTuringLe (taggedFamily (survivorFamily (σ:=simpleGraphSignature) [()] (forbidden H) p a))
        (plainProblem (σ:=simpleGraphSignature) [()] (forbidden H) (p^a)) :=
  by
    have ht := prime_power (sig:=simpleGraphSignature) (p:=p) (a:=a)
      [()] symbols_complete (forbidden H) hp
    dsimp only at ht
    simpa only [survivorFamily, pinnedFamily] using ht

private theorem easy_branch {p a : ℕ} (hp : p.Prime) (easy : easyCoordinate H p a)
    (e : primeDecision H p a = true) :
    InFP (plainProblem (σ:=simpleGraphSignature) [()] (forbidden H) (p^a)) := by
  apply primePower_easy (σ:=simpleGraphSignature) (h:=h) (p:=p) (a:=a) [()] (forbidden H) hp.pos (prime_transfer (h:=h) H (a:=a) (p:=p) hp).1
  intro j
  apply easy j
  have hh : primeDecision H p a=true ↔ ∀ k : Fin (HomCost.actualSurvivors
      (target (forbidden H)) p a).length, GraphEasy p
      (HomCost.actualSurvivors (target (forbidden H)) p a)[k].relations := by
    rw [forbidden_correct H]
    exact hostDecision_graph_actual_iff H hp.pos (pow_pos hp.pos a)
  exact hh.mp e j

private theorem hard_branch (hsq : SquareFree H) {p a : ℕ} (hp : p.Prime)
    (e : primeDecision H p a = false) :
    PolyTuringLe (satProblem p) (plainProblem (σ:=simpleGraphSignature) [()] (forbidden H) (p^a)) := by
  have hh : primeDecision H p a=false ↔ ∃ k : Fin (HomCost.actualSurvivors
      (target (forbidden H)) p a).length, ¬GraphEasy p
      (HomCost.actualSurvivors (target (forbidden H)) p a)[k].relations := by
    rw [forbidden_correct H]
    exact hostDecision_graph_actual_false_iff H hp.pos (pow_pos hp.pos a)
  obtain ⟨j,hj⟩ := hh.mp e
  exact primePower_hard (σ:=simpleGraphSignature) (h:=h) (p:=p) (a:=a) [()] symbols_complete (forbidden H) hp.pos
    (prime_transfer (h:=h) H (a:=a) (p:=p) hp).2 j (survivor_hard_law H (forbidden H) (forbidden_correct H) hsq p a hp j hj)

/-- This algorithm on ordinary graphs uses only the constructive easy-survivor counting laws. -/
theorem prime_easy_of_coordinate {p a : ℕ} (hp : p.Prime) (easy : easyCoordinate H p a)
    (e : primeDecision H p a=true) : InFP (HomSimpleInputs.problem H (p^a)) := by
  have hq := pow_pos hp.pos a
  have hs := HomSimpleInputs.standard_equivalence H (forbidden H) (forbidden_correct H) hq
  exact inFP_of_reduction _ _ hs.2 (easy_branch H (a:=a) hp easy e) (p^a)
    (plain_bound (σ:=simpleGraphSignature) (h:=h) [()] (forbidden H) hq)

theorem composite_easy_of_coordinates (m : ℕ) (hm : 0 < m)
    (easy : ∀ p a : ℕ,p.Prime → easyCoordinate H p a)
    (e : compositeDecision H m=true) : InFP (HomSimpleInputs.problem H m) := by
  have hi : ∀ i : Fin m.primeFactors.card, coordinateDecision H m i = true :=
    of_decide_eq_true e
  have hr : InFP (plainProblem (σ:=simpleGraphSignature) [()] (forbidden H) m) := by
    apply composite_easy (σ:=simpleGraphSignature) (h:=h) [()] symbols_complete (forbidden H) m hm
    intro i
    have hp := coordinatePrime_prime m i
    exact easy_branch H (p:=coordinatePrime m i) (a:=coordinateExponent m i) hp
      (easy _ _ hp) (hi i)
  have hs := HomSimpleInputs.standard_equivalence H (forbidden H) (forbidden_correct H) hm
  exact inFP_of_reduction _ _ hs.2 hr m (plain_bound [()] (forbidden H) hm)

theorem prime_of_easy_coordinate (hsq : SquareFree H) {p a : ℕ} (hp : p.Prime)
    (easy : easyCoordinate H p a) :
    (primeDecision H p a=true → InFP (HomSimpleInputs.problem H (p^a))) ∧
    (primeDecision H p a=false →
      PolyTuringLe (satProblem p) (HomSimpleInputs.problem H (p^a)) ∧
      PolyTuringLe (HomSimpleInputs.problem H (p^a)) (satProblem p)) := by
  let A := HomSimpleInputs.problem H (p^a)
  let B := plainProblem (σ:=simpleGraphSignature) [()] (forbidden H) (p^a)
  have hq := pow_pos hp.pos a
  have hs : PolyTuringLe B A ∧ PolyTuringLe A B :=
    HomSimpleInputs.standard_equivalence H (forbidden H) (forbidden_correct H) hq
  have hb : ∀ x, B.value x ≤ p^a := plain_bound (σ:=simpleGraphSignature) (h:=h) [()] (forbidden H) hq
  have ha : ∀ x, A.value x ≤ p^a := fun _ => (Nat.mod_lt _ hq).le
  constructor
  · exact prime_easy_of_coordinate H hp easy
  · intro e
    have hu : PolyTuringLe B (satProblem p) :=
      primePower_upper (σ:=simpleGraphSignature) (h:=h) (p:=p) (a:=a) [()] symbols_complete (forbidden H) hp.pos (prime_transfer (h:=h) H (a:=a) (p:=p) hp).1
    exact ⟨PolyTuringLe.trans_bounded (satProblem p) B A (hard_branch H hsq (a:=a) hp e)
      hs.1 (p^a) (p^a) hb ha,
      PolyTuringLe.trans_bounded A B (satProblem p) hs.2 hu (p^a) p hb (sat_bound hp.pos)⟩

theorem composite_of_easy_coordinates (hsq : SquareFree H) (m : ℕ) (hm : 0<m)
    (easy : ∀ p a : ℕ,p.Prime → easyCoordinate H p a) :
    (compositeDecision H m=true → InFP (HomSimpleInputs.problem H m)) ∧
    PolyTuringLe (HomSimpleInputs.problem H m) (hardSATFamily m (coordinateDecision H m)) ∧
    PolyTuringLe (hardSATFamily m (coordinateDecision H m)) (HomSimpleInputs.problem H m) := by
  let bad := forbidden H
  have hb : target bad=simpleGraphRelations H := forbidden_correct H
  have hs := HomSimpleInputs.standard_equivalence H bad hb hm
  have both (p a : ℕ) (hp : p.Prime) := prime_power (a:=a) [()] symbols_complete bad hp
  have parts := squareFree_composite_exact_hard_closed H bad hb hsq m hm
    (fun p a hp => (both p a hp).1) (fun p a hp => (both p a hp).2) easy
  have br := plain_bound [()] bad hm
  have bs : ∀ x,(HomSimpleInputs.problem H m).value x≤m := fun _ => (Nat.mod_lt _ hm).le
  have bh : ∀ x,(hardSATFamily m (coordinateDecision H m)).value x≤m := by
    rintro ⟨j,x⟩
    have hi := (HomCRT.primeIndex m (hardIndex (coordinateDecision H m) j).val).property
    exact (sat_bound (Nat.prime_of_mem_primeFactors hi).pos x).trans
      (Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors hi))
  exact ⟨composite_easy_of_coordinates H m hm easy,
    hs.2.trans_bounded _ _ _ parts.1 m m br bh,parts.2.trans_bounded _ _ _ hs.1 m m br bs⟩

end
end HomGraphConclusion
#print axioms HomGraphConclusion.prime_of_easy_coordinate
#print axioms HomGraphConclusion.composite_of_easy_coordinates
#print axioms HomGraphConclusion.prime_easy_of_coordinate
#print axioms HomGraphConclusion.composite_easy_of_coordinates

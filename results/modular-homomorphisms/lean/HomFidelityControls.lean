import HomGraphDecisionControls
import HomPrintedComposite
import HomJointTheorem

namespace HomFidelityControls
open HomTransfer HomTransfer.EffectiveIso
local instance : Fintype simpleGraphSignature.Symbol := inferInstanceAs (Fintype Unit)

def graph (n : ℕ) (edges : List (ℕ × ℕ)) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ((x.val, y.val) ∈ edges ∨ (y.val, x.val) ∈ edges)
  symm _ _ h := ⟨h.1.symm, h.2.symm⟩
  loopless _ h := h.1 rfl

instance (n : ℕ) (edges : List (ℕ × ℕ)) : DecidableRel (graph n edges).Adj :=
  fun x y => inferInstanceAs (Decidable (x ≠ y ∧
    ((x.val, y.val) ∈ edges ∨ (y.val, x.val) ∈ edges)))

def printed {σ : Signature} [Fintype σ.Symbol] {n : ℕ} (H : Rows (σ := σ) n) (q : ℕ) :
    List (List ℕ × ℤ) :=
  (spectrum H q).map fun ⟨s, c⟩ =>
    (((List.finRange n).filter fun x => x ∈ s).map Fin.val, c)

def primeFlag {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p a : ℕ) : Bool :=
  HomGraphConclusion.primeDecision G p a

def allEasy {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (m : ℕ) : Bool :=
  HomGraphComposite.compositeDecision G m

abbrev triangle := HomGraphDecisionControls.complete 3
abbrev path4 := graph 4 [(0,1),(1,2),(2,3)]
abbrev star := graph 3 [(0,1),(0,2)]
abbrev empty := graph 0 []

def autCount {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] : ℕ := by
  let H := graphRows G
  letI (r : simpleGraphSignature.Symbol) (v : Fin (simpleGraphSignature.arity r) → Fin n) :
      Decidable (relations H r v) := inferInstanceAs (Decidable (H r v = true))
  exact Fintype.card (Iso (relations H) (relations H))

theorem autCount_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    autCount G = Nat.card (Iso (relations (graphRows G)) (relations (graphRows G))) := by
  let H := graphRows G
  letI (r : simpleGraphSignature.Symbol) (v : Fin (simpleGraphSignature.arity r) → Fin n) :
      Decidable (relations H r v) := inferInstanceAs (Decidable (H r v = true))
  exact (Nat.card_eq_fintype_card (α := Iso (relations H) (relations H))).symm

theorem flag_from_spectrum {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (p a : ℕ) : primeFlag G p a =
      (spectrum (graphRows G) (p^a)).all (fun x => graphGood G p x.1) := by
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true]
  change hostDecision _ _ _ _ = true ↔ _
  rw [hostDecision_iff]
  constructor
  · intro h x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    exact h i (of_decide_eq_true (List.mem_filter.mp hi).2)
  · intro h i hi
    apply h (indexed (graphRows G) i, normalCoefficients (graphRows G) (p^a) i)
    exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_finRange i, decide_eq_true hi⟩, rfl⟩

def threshold {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p a : ℕ) : Bool :=
  decide (padicValNat p (autCount G) < a)

def printChecked {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p a : ℕ) :
    List (Finset (Fin n) × ℤ) :=
  if threshold G p a then [(Finset.univ, 1)] else spectrum (graphRows G) (p^a)

theorem printChecked_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {p : ℕ} (hp : p.Prime) (a : ℕ) : printChecked G p a = spectrum (graphRows G) (p^a) := by
  unfold printChecked threshold
  split_ifs with h
  · apply (HomPinIsoTransfer.spectrum_above _ hp _).symm
    simpa only [decide_eq_true_eq, autCount_eq] using h
  · rfl

def flagChecked {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (p a : ℕ) : Bool :=
  (printChecked G p a).all fun x => graphGood G p x.1

theorem flagChecked_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {p : ℕ} (hp : p.Prime) (a : ℕ) : flagChecked G p a = primeFlag G p a := by
  rw [flagChecked, printChecked_eq _ hp, flag_from_spectrum]

abbrev doubleStar := graph 6 [(0,1),(0,2),(0,3),(1,4),(1,5)]

theorem spectrum_one {σ : Signature} [Fintype σ.Symbol] {n : ℕ}
    (H : Rows (σ := σ) n) : spectrum H 1 = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  have positive := of_decide_eq_true (List.mem_filter.mp hi).2
  have bounded := ((normalCoefficients_normal_form H (by decide : 0 < 1) (relations H)).2 i).2
  simp [RepresentativeTable.period, coefficientPeriod] at bounded
  omega

#guard primeFlag triangle 3 1
#guard !primeFlag triangle 3 2
#guard primeFlag star 2 1
#guard allEasy empty 1
#guard allEasy star 1
#guard printed (graphRows triangle) 3 == [([], 1)]
#guard printed (graphRows triangle) 9 == [([0, 1, 2], 1)]
#guard printed (graphRows empty) 1 == []
#guard printed (graphRows empty) 9 == [([], 1)]
#guard autCount path4 == 2
#guard autCount doubleStar == 8
#guard !flagChecked path4 2 2
#guard flagChecked doubleStar 2 4
#guard !flagChecked doubleStar 3 1
#guard HomGraphClassify.goodBit 2 doubleStar
#guard !HomGraphClassify.goodBit 3 doubleStar

end HomFidelityControls
#print axioms HomFidelityControls.spectrum_one
#print axioms HomFidelityControls.printChecked_eq
#print axioms HomFidelityControls.flagChecked_eq

#guard HomFidelityControls.allEasy HomFidelityControls.triangle 6
#guard !(HomFidelityControls.allEasy HomFidelityControls.triangle 18)

#print axioms HomGraphConclusion.all_easy_survivors
#print axioms HomPruneWord.stepMachine
#print axioms HomStarJoin.labelledStarMachine

import HomConcreteAnchor
import HomScalarTables
import HomCostStages

/-! A signed finite family of physically produced anchor queries computes the injective anchor count. -/
namespace HomConcreteAnchor
open HomTransfer HomHardness HomHardness.ScalarTables HomRelCode HomExplicitSAT HomQueryTables
open scoped BigOperators
noncomputable section
variable {sig : Signature.{0}} {h m q : ℕ} [NeZero q]

abbrev Choices (h : ℕ) := HomCost.AnchorChoices (Fin h)
def inputVals (symbols : List sig.Symbol) (T : Rows sig h) (bad : ∀ r,List (Row sig r m))
    (g : HomRelCode.Pins sig h) (F : Choices h) : Fin (q+1) :=
  ⟨(leaf symbols T F.val bad q).value g,
    Nat.lt_succ_of_le (Nat.mod_lt _ (NeZero.pos q)).le⟩
def alternating (v : Choices h → Fin (q+1)) : Fin (q+1) :=
  let z : ZMod q := ∑ F : Choices h, (-1 : ZMod q)^F.val.card * ((v F).val : ZMod q)
  ⟨z.val,Nat.lt_succ_of_le (ZMod.val_lt z).le⟩

theorem alternating_eq (symbols : List sig.Symbol) (T : Rows sig h) (bad : ∀ r,List (Row sig r m))
    (g : HomRelCode.Pins sig h) :
    (alternating (q := q) (inputVals symbols T bad g)).val =
    Nat.card (AnchorPair (source g.query.rows) (tableRelations T) (target bad) (pinValue g.fixAt)) % q := by
  classical
  let S := source g.query.rows
  let U := target bad
  let pin := pinValue g.fixAt
  let v (F : Finset (Finset (Fin h))) := homCount (anchorQuotient S (tableRelations T) pin F) U
  have hZ : (∑ F ∈ (unorderedAnchorPairs (Fin h)).powerset, (-1 : ZMod q)^F.card*(v F : ZMod q)) =
      (Nat.card (AnchorPair S (tableRelations T) U pin) : ZMod q) := by
    have hh := congrArg (Int.castRingHom (ZMod q)) (anchorPair_card_eq_quotient_sum S (tableRelations T) U pin)
    simpa [v,homCount] using hh.symm
  have ha := Finset.sum_attach (unorderedAnchorPairs (Fin h)).powerset
    (fun F => (-1 : ZMod q)^F.card * (v F : ZMod q))
  change (∑ F : Choices h, (-1 : ZMod q)^F.val.card * ((v F.val % q : ℕ) : ZMod q)).val=_
  simp only [ZMod.natCast_mod,Finset.univ_eq_attach]
  rw [ha,hZ,ZMod.val_natCast]

def pairProblem (symbols : List sig.Symbol) (T : Rows sig h) (bad : ∀ r,List (Row sig r m))
    (modulus : ℕ) : CountingProblem :=
  scalar (HomRelCode.Pins.encode (m := h) symbols) (fun g =>
    Nat.card (AnchorPair (source g.query.rows) (tableRelations T) (target bad) (pinValue g.fixAt)) % modulus)

theorem pair_reduce [Fintype sig.Symbol] (symbols : List sig.Symbol) (hs : ∀ r,r ∈ symbols)
    (T : Rows sig h) (bad : ∀ r,List (Row sig r m)) :
    PolyTuringLe (pairProblem symbols T bad q) (plainProblem symbols bad q) := by
  let B := plainProblem symbols bad q
  have h := table_reduce (b' := q) (HomRelCode.Pins.encode (m := h) symbols)
    (prefix_injective (pins_prefix symbols hs)) B (prefix_injective (input_prefix symbols hs))
    (fun _ => (Nat.mod_lt _ (NeZero.pos q)).le) (inputVals (q := q) symbols T bad)
    alternating (fun F => leaf_reduce symbols hs T F.val bad q)
  have he := funext (alternating_eq (q := q) symbols T bad)
  rw [he] at h
  exact h

end
end HomConcreteAnchor
#print axioms HomConcreteAnchor.alternating_eq
#print axioms HomConcreteAnchor.pair_reduce

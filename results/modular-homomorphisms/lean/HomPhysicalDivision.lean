import HomAnchorHostEquiv
import HomCostRecovery

namespace HomConcreteAnchor
open HomTransfer HomHardness HomHardness.ScalarTables HomRelCode HomExplicitSAT HomCost HomQueryTables HomRelDigits
open scoped BigOperators
noncomputable section
variable {sig : Signature.{0}} [Fintype sig.Symbol] {m p a q : ℕ}

/-- Anchor values on physical pinned inputs, with the target vertices in their original types. -/
def anchorCount (T : WeightedHost sig) {B : Type} (U : Relations sig B)
    (g : HomRelCode.Pins sig (Nat.card T.Vertex)) : ℕ :=
  Nat.card (AnchorPair (source g.query.rows) T.relations U (vertexLabels T.Vertex ∘ pinValue g.fixAt))

theorem count_reduce [NeZero q] (symbols : List sig.Symbol) (hs : ∀ r,r ∈ symbols)
    (T : WeightedHost sig) {B : Type} (U : Relations sig B)
    (f : Fin m ≃ B) (bad : ∀ r,List (Row sig r m)) (hb : target bad=labelRelations U f) :
    PolyTuringLe (scalar (HomRelCode.Pins.encode (m := Nat.card T.Vertex) symbols)
      (fun g => anchorCount T U g % q)) (plainProblem symbols bad q) := by
  let e := vertexLabels T.Vertex
  let R := hostRows (labelRelations T.relations e)
  have hh := pair_reduce (q := q) symbols hs R bad
  have he (g : HomRelCode.Pins sig (Nat.card T.Vertex)) :
      Nat.card (AnchorPair (source g.query.rows) (tableRelations R) (target bad) (pinValue g.fixAt)) =
      anchorCount T U g := by
    rw [show tableRelations R=labelRelations T.relations e from hostRows_rel _,hb]
    exact Nat.card_congr (anchorEquiv _ _ _ e f _)
  change PolyTuringLe (scalar _ _) _ at hh
  simpa only [he] using hh

def anchorVals [NeZero q] {A : Type} (H : Relations sig A) (L : List (WeightedHost sig))
    (i : Fin L.length) (g : HomRelCode.Pins sig (Nat.card L[i].Vertex)) :
    Option (Later L i) → Fin (q+1)
  | none => ⟨anchorCount L[i] H g % q, Nat.lt_succ_of_le (Nat.mod_lt _ (NeZero.pos q)).le⟩
  | some j => ⟨anchorCount L[i] L[j.val].relations g % q, Nat.lt_succ_of_le (Nat.mod_lt _ (NeZero.pos q)).le⟩

def divide [NeZero p] (L : List (WeightedHost sig)) (i : Fin L.length) (D : SurvivorDiagonal p a L[i])
    (v : Option (Later L i) → Fin (p^a+1)) : Fin (p+1) :=
  let larger : ZMod (p^a) := ∑ j : Later L i, (L[j.val].coefficient : ZMod (p^a))*(v (some j)).val
  let r := correctedResidue (p^a) (v none).val larger.val
  let z : ZMod p := ((r / p ^ D.valuation : ℕ) : ZMod p) * (D.unit : ZMod p)⁻¹
  ⟨z.val,Nat.lt_succ_of_le (ZMod.val_lt z).le⟩

theorem divide_eq [NeZero p] [NeZero (p^a)] {A : Type} [Finite A] (H : Relations sig A)
    (hp : p.Prime) (i : Fin (actualSurvivors H p a).length)
    (g : HomRelCode.Pins sig (Nat.card (actualSurvivors H p a)[i].Vertex)) :
    (divide (actualSurvivors H p a) i (actualDiagonals H hp i)
      (anchorVals (q := p^a) H (actualSurvivors H p a) i g)).val =
    Nat.card (PinnedHom (source g.query.rows) (target (survivorBad (actualSurvivors H p a)[i]))
      (pinValue g.fixAt)) % p := by
  classical
  let L := actualSurvivors H p a
  let S := source g.query.rows
  let f := vertexLabels L[i].Vertex ∘ pinValue g.fixAt
  let known (j : Fin L.length) (_ : i<j) : HomOracle sig := fun _ _ R => homCount R L[j].relations
  have hk : ∀ (j : Fin L.length) (hj : i<j) (Y : Type) [Finite Y] (R : Relations sig Y),
      Nat.ModEq (p^a) (known j hj Y R) (homCount R L[j].relations) := by intros; rfl
  have he := congrArg ZMod.val (recoverStep_correct hp L i (actualSurvivors_ordered H p a i)
    (actualDiagonals H hp i) (fun _ _ R => homCount R H) known (actualSurvivors_mixture H hp) hk S f)
  rw [ZMod.val_natCast] at he
  rw [pinned_card]
  unfold recoverStep at he
  rw [anchoredOracleSum_exact,laterOracleSum_exact _ _ _ _ hk, ZMod.val_natCast] at he
  have ha := Finset.sum_attach (laterIndices L.length i)
    (fun j => (L[j].coefficient : ZMod (p^a))*(anchorCount L[i] L[j].relations g : ZMod (p^a)))
  change (divide L i (actualDiagonals H hp i) (anchorVals H L i g)).val =
    Nat.card (PinnedHom S L[i].relations f) % p
  simp only [divide,anchorVals,ZMod.natCast_mod,Finset.univ_eq_attach]
  rw [ha]
  exact he

end
end HomConcreteAnchor
#print axioms HomConcreteAnchor.count_reduce
#print axioms HomConcreteAnchor.divide_eq

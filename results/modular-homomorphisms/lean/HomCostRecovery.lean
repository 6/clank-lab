import HomCostStages
import HomObservedDigits

open HomTransfer HomRelDigits
open scoped BigOperators

namespace HomCost

universe u
variable {σ : Signature.{u}}

noncomputable section
open Classical

abbrev Later (L : List (WeightedHost.{u, 0} σ)) (i : Fin L.length) :=
  ↥(laterIndices L.length i)

theorem later_index {L : List (WeightedHost.{u, 0} σ)} {i : Fin L.length}
    (j : Later L i) : i < j.val := (Finset.mem_filter.mp j.property).2

private theorem remaining {n : ℕ} {i j : Fin n} (h : i < j) :
    n - j.val < n - i.val := by
  have hlt : i.val < j.val := h
  have := j.isLt
  omega

/-- Use the same target ordering to choose a finite enumeration for the digit input. -/
def targetLiftTree (p a : ℕ) (host : WeightedHost.{u, 0} σ) (S : Query σ) :
    Tree (PinnedQuery σ host.Vertex) :=
  letI := Fintype.ofFinite host.Vertex
  let enumeration := Fintype.equivFin host.Vertex
  letI := LinearOrder.lift' enumeration enumeration.injective
  liftTree p a S

theorem targetLiftTree_poly [Fintype σ.Symbol] (p a : ℕ) (hp : 0 < p)
    (host : WeightedHost.{u, 0} σ) :
    PolyBound Query.size PinnedQuery.size (targetLiftTree p a host) := by
  letI := Fintype.ofFinite host.Vertex
  let enumeration := Fintype.equivFin host.Vertex
  letI := LinearOrder.lift' enumeration enumeration.injective
  exact liftTree_poly p a hp

/-- One observed anchor sum and the corrected sums for every later host. -/
def recoverTree {p a : ℕ} (L : List (WeightedHost.{u, 0} σ))
    (diagonal : ∀ i : Fin L.length, SurvivorDiagonal p a L[i]) (i : Fin L.length)
    (S : PinnedQuery σ L[i].Vertex) : Tree (Query σ) :=
  .node (I := Option (Later L i))
    (fun
      | none => anchorTree (p ^ a) L[i].relations S
      | some j =>
        (anchorTree (p ^ a) L[i].relations S).bind (fun Q =>
          (targetLiftTree p a L[j.val] Q).bind (recoverTree L diagonal j.val)))
    (fun f =>
      let larger := ∑ j : Later L i, (L[j.val].coefficient : ZMod (p ^ a)) * f (some j)
      let residue := correctedResidue (p ^ a) (f none) larger.val
      (((residue / p ^ (diagonal i).valuation : ℕ) : ZMod p) * ((diagonal i).unit : ZMod p)⁻¹).val)
termination_by L.length - i.val
decreasing_by exact remaining (later_index j)

/-- The literal expanded descending computation has polynomially many ordinary leaves,
each of linear size, with constants depending only on the finite target list and modulus. -/
theorem recoverTree_poly [Fintype σ.Symbol] {p a : ℕ} (hp : 0 < p)
    (L : List (WeightedHost.{u, 0} σ))
    (diagonal : ∀ i : Fin L.length, SurvivorDiagonal p a L[i]) (i : Fin L.length) :
    PolyBound PinnedQuery.size Query.size (recoverTree L diagonal i) := by
  have h : ∀ j : Later L i, PolyBound PinnedQuery.size Query.size (recoverTree L diagonal j.val) :=
    fun j => recoverTree_poly hp L diagonal j.val
  have hanchor := anchorTree_poly (p ^ a) L[i].relations
  let child (o : Option (Later L i)) : PinnedQuery σ L[i].Vertex → Tree (Query σ) :=
    fun S => match o with
      | none => anchorTree (p ^ a) L[i].relations S
      | some j => (anchorTree (p ^ a) L[i].relations S).bind (fun Q =>
        (targetLiftTree p a L[j.val] Q).bind (recoverTree L diagonal j.val))
  have hb (o : Option (Later L i)) : PolyBound PinnedQuery.size Query.size (child o) := by
    cases o with
    | none => exact hanchor
    | some j => exact hanchor.bind ((targetLiftTree_poly p a hp L[j.val]).bind (h j))
  have heq : recoverTree L diagonal i = fun S => .node (fun o => child o S) (fun f =>
      let larger := ∑ j : Later L i, (L[j.val].coefficient : ZMod (p ^ a)) * f (some j)
      let residue := correctedResidue (p ^ a) (f none) larger.val
      (((residue / p ^ (diagonal i).valuation : ℕ) : ZMod p) * ((diagonal i).unit : ZMod p)⁻¹).val) := by
    funext S
    rw [recoverTree]
  rw [heq]
  exact PolyBound.node _ _ child _ hb
termination_by L.length - i.val
decreasing_by exact remaining (later_index j)


theorem targetLiftTree_eval {p a : ℕ} (hp : p.Prime) (host : WeightedHost.{u, 0} σ)
    (S : Query σ) (oracle : PrimePinnedOracle σ host.Vertex) :
    (targetLiftTree p a host S).eval (PinnedQuery.ask oracle) =
      S.ask ((relationalDigitLift (a := a) hp host).compute oracle) := by
  letI := Fintype.ofFinite host.Vertex
  let enumeration := Fintype.equivFin host.Vertex
  letI := LinearOrder.lift' enumeration enumeration.injective
  exact liftTree_eval p a S oracle

/-- Evaluation of the cost tree is the exact descending recovery on any ordinary oracle. -/
theorem recoverTree_eval {p a : ℕ} (hp : p.Prime)
    (L : List (WeightedHost.{u, 0} σ))
    (diagonal : ∀ i : Fin L.length, SurvivorDiagonal p a L[i])
    (oracle : HomOracle σ) (i : Fin L.length) (S : PinnedQuery σ L[i].Vertex) :
    (recoverTree L diagonal i S).eval (Query.ask oracle) =
      S.ask (recoverSurvivors L diagonal (fun j => relationalDigitLift hp L[j]) oracle i) := by
  have all (n : ℕ) : ∀ k : Fin L.length, L.length - k.val = n →
      ∀ W : PinnedQuery σ L[k].Vertex,
        (recoverTree L diagonal k W).eval (Query.ask oracle) =
          W.ask (recoverSurvivors L diagonal (fun j => relationalDigitLift hp L[j]) oracle k) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hi S
      letI : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
      let lifted (j : Later L i) : HomOracle σ :=
        ((relationalDigitLift (a := a) hp L[j.val]).compute
          (recoverSurvivors L diagonal (fun k => relationalDigitLift hp L[k]) oracle j.val))
      have hchild (j : Later L i) (Q : Query σ) :
          ((targetLiftTree p a L[j.val] Q).bind (recoverTree L diagonal j.val)).eval (Query.ask oracle) =
            Q.ask (lifted j) := by
        rw [Tree.eval_bind]
        have hrec : (fun W => (recoverTree L diagonal j.val W).eval (Query.ask oracle)) =
            PinnedQuery.ask (recoverSurvivors L diagonal (fun k => relationalDigitLift hp L[k]) oracle j.val) :=
          funext (fun W => ih _ (hi ▸ remaining (later_index j)) j.val rfl W)
        rw [hrec]
        exact targetLiftTree_eval hp L[j.val] Q _
      have hbranch (j : Later L i) :
          ((anchorTree (p ^ a) L[i].relations S).bind (fun Q =>
            (targetLiftTree p a L[j.val] Q).bind (recoverTree L diagonal j.val))).eval
                (Query.ask oracle) =
            (anchoredOracleSum (p ^ a) (lifted j) S.source.rows L[i].relations S.pin).val := by
        rw [Tree.eval_bind, funext (hchild j)]
        exact anchorTree_eval _ _ _ _
      rw [recoverTree]
      unfold PinnedQuery.ask
      rw [recoverSurvivors]
      unfold recoverStep
      simp only [Tree.eval, hbranch, anchorTree_eval, ZMod.natCast_zmod_val]
      unfold laterOracleSum
      rw [Finset.univ_eq_attach]
  exact all _ i rfl S

end

end HomCost

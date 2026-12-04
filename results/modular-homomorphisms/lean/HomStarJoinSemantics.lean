import HomFiniteStarModel
import HomStarProductControl
import HomLeastRootMeaning
open scoped BigOperators
namespace HomStarJoin
open HomTransfer HomRelCode HomExplicitSAT HomHardness
open HomPhysicalParity HomStarPinsSemantics HomPhysicalFold HomPhysicalSweep
noncomputable section

def boolFlip : Bool ≃ Bool := ⟨Bool.not, Bool.not, Bool.not_not, Bool.not_not⟩

/-- Flipping both parity sheets preserves the cover of arbitrary actual rows,
including row loops. -/
def coverFlip (rs : List (Fin 2 → Fin n)) :
    Undirected.graph (coverRows rs) ≃g Undirected.graph (coverRows rs) where
  toEquiv := (liftPair n).symm.trans
    (((Equiv.refl (Fin n)).prodCongr (boolFlip)).trans (liftPair n))
  map_rel_iff' := by
    intro x y
    obtain ⟨⟨u,b⟩,rfl⟩ := (liftPair n).surjective x
    obtain ⟨⟨v,c⟩,rfl⟩ := (liftPair n).surjective y
    simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
    change (Undirected.graph (coverRows rs)).Adj (liftVertex u (!b)) (liftVertex v (!c)) ↔
      (Undirected.graph (coverRows rs)).Adj (liftVertex u b) (liftVertex v c)
    rw [cover_adj_iff,cover_adj_iff]
    simp [boolFlip]

@[simp] theorem coverFlip_lift (rs : List (Fin 2 → Fin n)) (v : Fin n) (b : Bool) :
    coverFlip rs (liftVertex v b) = liftVertex v (!b) := by
  change (liftPair n) ((Equiv.refl (Fin n)).prodCongr boolFlip ((liftPair n).symm ((liftPair n) (v,b)))) = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- Conflict detected at any vertex of a root's cover is exactly odd self-reach. -/
theorem item_conflict_iff (g : Pins simpleGraphSignature h) (r : Fin g.query.vertices) :
    (HomPhysicalFold.items g r).any (fun x => x.1.1 && x.1.2) = true ↔
      physicalBit (g.query.rows ()) r r true = true := by
  have hany : (HomPhysicalFold.items g r).any (fun x => x.1.1 && x.1.2) =
      (HomStarPinsSemantics.items g r).any (fun x => x.1 && x.2.1) := by
    rw [items_eq_map,List.any_map]
    rfl
  rw [hany]
  have hsome : (HomStarPinsSemantics.items g r).any (fun x => x.1 && x.2.1) = true ↔
      ∃ v, physicalBit (g.query.rows ()) r v false = true ∧
        physicalBit (g.query.rows ()) r v true = true := by
    simp [HomStarPinsSemantics.items,List.any_eq_true]
  rw [hsome]
  simp only [physicalBit,decide_eq_true_eq]
  simp only [result_reach]
  constructor
  · rintro ⟨v,hev,hov⟩
    have hf : (Undirected.graph (coverRows (g.query.rows ()))).Reachable
        (liftVertex r true) (liftVertex v true) := by
      simpa only [coverFlip_lift,Bool.not_false] using
        (SimpleGraph.Iso.reachable_iff (φ := coverFlip (g.query.rows ()))).mpr hev
    exact hov.trans hf.symm
  · intro ho
    exact ⟨r,SimpleGraph.Reachable.refl _,ho⟩


theorem odd_propagates (rs : List (Fin 2 → Fin n)) (r v : Fin n)
    (ho : physicalBit rs r r true = true) (hr : physicalReach rs r v = true) :
    physicalBit rs v v true = true := by
  simp only [physicalBit,decide_eq_true_eq,result_reach] at ho ⊢
  have one (b : Bool)
      (he : (Undirected.graph (coverRows rs)).Reachable (liftVertex r false) (liftVertex v b)) :
      (Undirected.graph (coverRows rs)).Reachable (liftVertex v false) (liftVertex v true) := by
    have hf : (Undirected.graph (coverRows rs)).Reachable
        (liftVertex r true) (liftVertex v (!b)) := by
      simpa only [coverFlip_lift,Bool.not_false] using
        (SimpleGraph.Iso.reachable_iff (φ := coverFlip rs)).mpr he
    have hh := he.symm.trans (ho.trans hf)
    cases b
    · exact hh
    · exact hh.symm
  simp only [physicalReach,Bool.or_eq_true,physicalBit,decide_eq_true_eq,result_reach] at hr
  exact hr.elim (one false) (one true)

/-- A least odd vertex is a selected root of an odd component. This argument
uses actual parity-cover reach, so row loops do not need to be erased. -/
theorem exists_least_odd (rs : List (Fin 2 → Fin n))
    (ho : (List.finRange n).any (fun r => physicalBit rs r r true) = true) :
    ∃ r : Fin n, physicalRoot rs r = true ∧ physicalBit rs r r true = true := by
  classical
  obtain ⟨u,hu,hod⟩ := List.any_eq_true.mp ho
  let S : Finset (Fin n) := Finset.univ.filter (fun r => physicalBit rs r r true = true)
  have hne : S.Nonempty := ⟨u,by simp [S,hod]⟩
  let r := S.min' hne
  have hr : physicalBit rs r r true = true := (Finset.mem_filter.mp (S.min'_mem hne)).2
  refine ⟨r,?_,hr⟩
  apply List.all_eq_true.mpr
  intro v hv
  by_cases hrv : physicalReach rs r v = true
  · have hvo := odd_propagates rs r v hr hrv
    have hvs : v ∈ S := by simp [S,hvo]
    have hle : r ≤ v := S.min'_le v hvs
    simp [hrv,hle]
  · have hfalse : physicalReach rs r v = false := Bool.eq_false_iff.mpr hrv
    simp [hfalse]

/-- Literal least-root selection agrees with the physical prefix scan predicate. -/
theorem physicalRoot_iff (rs : List (Fin 2 → Fin n)) (r : Fin n) :
    physicalRoot rs r = true ↔ HomPhysicalRoot.IsLeast rs r := by
  simp only [physicalRoot,List.all_eq_true]
  constructor
  · intro h v b hr
    have hb : physicalReach rs r v = true := by
      simp only [physicalReach,Bool.or_eq_true,physicalBit,decide_eq_true_eq,result_reach]
      cases b
      · exact Or.inl hr
      · exact Or.inr hr
    have hh := h v (List.mem_finRange _)
    simpa [hb] using hh
  · intro h v hv
    by_cases hb : physicalReach rs r v = true
    · have hn : r.val ≤ v.val := by
        simp only [physicalReach,Bool.or_eq_true,physicalBit,decide_eq_true_eq,result_reach] at hb
        exact hb.elim (h v false) (h v true)
      have hl : r ≤ v := hn
      simp [hb,hl]
    · have hf : physicalReach rs r v = false := Bool.eq_false_iff.mpr hb
      simp [hf]


theorem selected_product (q : ℕ) (g : Pins simpleGraphSignature h)
    (leaf : Fin k → ℕ) (allow : Fin g.query.vertices → HomEasyEvaluate.Host leaf → Bool) :
    (∏ r : Fin g.query.vertices, if physicalRoot (g.query.rows ()) r then
      (if (HomPhysicalFold.items g r).any (fun x => x.1.1 && x.1.2) then 0 else
        physicalComponent leaf allow (g.query.rows ()) r % q) else 1) % q =
      physicalValue leaf allow (g.query.rows ()) % q := by
  classical
  have hc (r : Fin g.query.vertices) :
      (HomPhysicalFold.items g r).any (fun x => x.1.1 && x.1.2) =
        physicalBit (g.query.rows ()) r r true := by
    apply Bool.eq_iff_iff.mpr
    exact item_conflict_iff g r
  simp_rw [hc]
  by_cases ho : (List.finRange g.query.vertices).any
      (fun r => physicalBit (g.query.rows ()) r r true) = true
  · obtain ⟨r,hr,hod⟩ := exists_least_odd (g.query.rows ()) ho
    have hz : (∏ r : Fin g.query.vertices, if physicalRoot (g.query.rows ()) r then
        (if physicalBit (g.query.rows ()) r r true then 0 else
          physicalComponent leaf allow (g.query.rows ()) r % q) else 1) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ r)
      simp [hr,hod]
    simp [physicalValue,ho,hz]
  · have hn (r : Fin g.query.vertices) : physicalBit (g.query.rows ()) r r true = false := by
      apply Bool.eq_false_iff.mpr
      intro hr
      exact ho (List.any_eq_true.mpr ⟨r,List.mem_finRange r,hr⟩)
    simp_rw [hn]
    simp only [Bool.false_eq_true,↓reduceIte,physicalValue,ho]
    conv_lhs => rw [Finset.prod_nat_mod]
    conv_rhs => rw [Finset.prod_nat_mod]
    congr 1
    apply Finset.prod_congr rfl
    intro r hr
    split <;> simp

end
end HomStarJoin

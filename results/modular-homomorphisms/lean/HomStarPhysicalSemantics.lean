import HomStarPinsSemantics
open scoped BigOperators
namespace HomStarPinsSemantics
open HomPhysicalSweep HomPhysicalParity

theorem rowAdj_iff (rs : List (Fin 2 → Fin n)) (hl : LoopFreeRows rs) (u v : Fin n) :
    rowAdj rs u v ↔ (Undirected.graph rs).Adj u v := by
  constructor
  · intro h
    refine ⟨?_,h⟩
    obtain ⟨r,hr,hh|hh⟩ := h
    · obtain ⟨rfl,rfl⟩ := hh
      exact hl r hr
    · obtain ⟨rfl,rfl⟩ := hh
      exact (hl r hr).symm
  · exact And.right

noncomputable def liftPair (n : ℕ) : (Fin n × Bool) ≃ Fin (2*n) :=
  Equiv.ofBijective (fun x => liftVertex x.1 x.2) (by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    constructor
    · intro ⟨u,b⟩ ⟨v,c⟩ he
      obtain ⟨rfl,rfl⟩ := (liftVertex_eq_iff u v b c).mp he
      rfl
    · simp [Nat.mul_comm])

noncomputable def parityIso (rs : List (Fin 2 → Fin n)) (hl : LoopFreeRows rs) :
    HomParityTable.cover (Undirected.graph rs) ≃g Undirected.graph (coverRows rs) where
  toEquiv := liftPair n
  map_rel_iff' := by
    rintro ⟨u,b⟩ ⟨v,c⟩
    change (Undirected.graph (coverRows rs)).Adj (liftVertex u b) (liftVertex v c) ↔ _
    rw [cover_adj_iff,rowAdj_iff rs hl]
    exact and_comm

theorem physical_reach_iff (rs : List (Fin 2 → Fin n)) (hl : LoopFreeRows rs)
    (r v : Fin n) (b : Bool) :
    (result rs r)[(liftVertex v b).val]? = some true ↔
      (HomParityTable.cover (Undirected.graph rs)).Reachable (r,false) (v,b) := by
  rw [result_reach]
  exact (SimpleGraph.Iso.reachable_iff (φ := parityIso rs hl) (u := (r,false)) (v := (v,b)))

theorem physical_parity_iff (rs : List (Fin 2 → Fin n)) (hl : LoopFreeRows rs)
    (r v : Fin n) (b : Bool) :
    (result rs r)[(liftVertex v b).val]? = some true ↔
      HomReachTable.get (HomParityTable.parityTable (rowBits rs))
        ((HomParityTable.enumeration n).symm (r,false))
        ((HomParityTable.enumeration n).symm (v,b)) = true := by
  rw [physical_reach_iff rs hl]
  exact (HomParityTable.parityTable_correct (Undirected.graph rs) (rowBits rs)
    (by
      intro i j
      classical
      simp [rowBits]) r v false b).symm

def physicalBit (rs : List (Fin 2 → Fin n)) (r v : Fin n) (b : Bool) : Bool :=
  decide ((result rs r)[(liftVertex v b).val]? = some true)

def physicalReach (rs : List (Fin 2 → Fin n)) (r v : Fin n) : Bool :=
  physicalBit rs r v false || physicalBit rs r v true

theorem physical_bit_eq (rs : List (Fin 2 → Fin n)) (hl : LoopFreeRows rs)
    (r v : Fin n) (b : Bool) :
    physicalBit rs r v b = HomReachTable.get (HomParityTable.parityTable (rowBits rs))
      ((HomParityTable.enumeration n).symm (r,false))
      ((HomParityTable.enumeration n).symm (v,b)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [physicalBit,decide_eq_true_eq]
  exact physical_parity_iff rs hl r v b

theorem physical_reach_eq (rs : List (Fin 2 → Fin n)) (hl : LoopFreeRows rs)
    (r v : Fin n) :
    physicalReach rs r v = HomReachTable.get (HomReachTable.output (rowBits rs)) r v := by
  apply Bool.eq_iff_iff.mpr
  rw [HomReachTable.output_correct (Undirected.graph rs) (rowBits rs)
    (by
      intro i j
      classical
      simp [rowBits])]
  simp only [physicalReach,Bool.or_eq_true,physicalBit,decide_eq_true_eq,
    physical_reach_iff rs hl]
  rw [HomParityTable.reachable_iff (Undirected.graph rs) r v false]
  simp only [Bool.exists_bool]

def physicalRoot (rs : List (Fin 2 → Fin n)) (r : Fin n) : Bool :=
  (List.finRange n).all fun v => !(physicalReach rs r v) || decide (r ≤ v)

def physicalComponent (leaf : Fin k → ℕ)
    (allow : Fin n → HomEasyEvaluate.Host leaf → Bool)
    (rs : List (Fin 2 → Fin n)) (r : Fin n) : ℕ :=
  ∑ i : Fin k,
    ((∏ v : Fin n, if physicalReach rs r v then
      HomEasyEvaluate.factor leaf allow i (physicalBit rs r v true) v else 1) +
     (∏ v : Fin n, if physicalReach rs r v then
      HomEasyEvaluate.factor leaf allow i (!(physicalBit rs r v true)) v else 1))

/-- Formula using only the actual parity scan words, no separate loop erasure.
An input row loop forces an odd bit at its endpoint and hence the zero branch. -/
def physicalValue (leaf : Fin k → ℕ)
    (allow : Fin n → HomEasyEvaluate.Host leaf → Bool)
    (rs : List (Fin 2 → Fin n)) : ℕ :=
  if (List.finRange n).any (fun r => physicalBit rs r r true) then 0 else
    ∏ r : Fin n, if physicalRoot rs r then physicalComponent leaf allow rs r else 1

theorem physicalValue_loopless (leaf : Fin k → ℕ)
    (allow : Fin n → HomEasyEvaluate.Host leaf → Bool)
    (rs : List (Fin 2 → Fin n)) (hl : LoopFreeRows rs) :
    physicalValue leaf allow rs = HomEasyEvaluate.evaluate leaf (rowBits rs) allow := by
  unfold physicalValue HomEasyEvaluate.evaluate physicalRoot physicalComponent
  simp_rw [physical_bit_eq rs hl,physical_reach_eq rs hl]
  rfl

theorem physicalValue_loop (leaf : Fin k → ℕ)
    (allow : Fin n → HomEasyEvaluate.Host leaf → Bool)
    (rs : List (Fin 2 → Fin n)) (hl : ¬ LoopFreeRows rs) :
    physicalValue leaf allow rs = 0 := by
  classical
  obtain ⟨r,hr,he⟩ : ∃ r ∈ rs, r 0 = r 1 := by simpa [LoopFreeRows] using hl
  have hb : physicalBit rs (r 0) (r 0) true = true := by
    simp only [physicalBit,decide_eq_true_eq]
    exact loop_both rs (r 0) r hr rfl he.symm
  have ha : (List.finRange n).any (fun v => physicalBit rs v v true) = true :=
    List.any_eq_true.mpr ⟨r 0,List.mem_finRange _,hb⟩
  simp [physicalValue,ha]

theorem physical_count (g : HomRelCode.Pins HomTransfer.simpleGraphSignature h)
    (H : SimpleGraph (Fin h)) (leaf : Fin k → ℕ)
    (e : H ≃g HomStarForest.graph (fun i => Fin (leaf i))) :
    physicalValue leaf (HomEasyEvaluate.pinAllow leaf (transportedPins g leaf e))
      (g.query.rows ()) =
    Nat.card (HomTransfer.PinnedHom (HomExplicitSAT.source g.query.rows)
      (HomTransfer.simpleGraphRelations H) (HomExplicitSAT.pinValue g.fixAt)) := by
  classical
  rw [← value_correct g H leaf e]
  by_cases hl : LoopFreeRows (g.query.rows ())
  · rw [physicalValue_loopless _ _ _ hl]
    simp [value,hl]
  · rw [physicalValue_loop _ _ _ hl]
    simp [value,hl]

end HomStarPinsSemantics

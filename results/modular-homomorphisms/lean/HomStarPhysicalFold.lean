import HomStarOrientationFold
import HomParityFoldBound
namespace HomStarPinsSemantics
open HomTransfer HomRelCode HomPhysicalParity HomPhysicalSweep HomHardness

def associateItem (x : HomPhysicalFold.Item h) : Item h := (x.1.1,x.1.2,x.2)

theorem physicalBit_sweep (rs : List (Fin 2 → Fin n)) (r v : Fin n) (b : Bool) :
    physicalBit rs r v b =
      ((Undirected.sweep (coverRows rs))^[2*n]
        (rootBits (liftVertex r false))) (liftVertex v b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [physicalBit,decide_eq_true_eq]
  have hb : (result rs r)[(liftVertex v b).val]? =
      some (((Undirected.sweep (coverRows rs))^[2*n]
        (rootBits (liftVertex r false))) (liftVertex v b)) := by
    simp [result,bits]
    exact ⟨(liftVertex v b).isLt,rfl⟩
  rw [hb]
  simp

theorem items_eq_map (g : Pins simpleGraphSignature h) (r : Fin g.query.vertices) :
    items g r = (HomPhysicalFold.items g r).map associateItem := by
  simp only [items,HomPhysicalFold.items,List.map_ofFn,Function.comp_def,associateItem]
  apply congrArg List.ofFn
  funext v
  simp only [physicalBit_sweep]

theorem physical_fold_eq (q : ℕ) (hq : 0 < q) (leaf : Fin k → ℕ)
    (e : Fin h → HomEasyEvaluate.Host leaf) (i : Fin k) (flip : Bool)
    (g : Pins simpleGraphSignature h) (r : Fin g.query.vertices) (s : Fin q) :
    (HomPhysicalFold.items g r).foldl
      (HomPhysicalFold.advance (orientationStep q hq leaf e i flip)) s =
      (items g r).foldl (advance q hq leaf e i flip) s := by
  rw [items_eq_map,List.foldl_map]
  rfl

theorem physical_orientation_value (q : ℕ) (hq : 0 < q) (g : Pins simpleGraphSignature h)
    (H : SimpleGraph (Fin h)) (leaf : Fin k → ℕ)
    (e : H ≃g HomStarForest.graph (fun i => Fin (leaf i)))
    (i : Fin k) (flip : Bool) (r : Fin g.query.vertices) :
    ((HomPhysicalFold.items g r).foldl
      (HomPhysicalFold.advance (orientationStep q hq leaf e i flip))
        ⟨1 % q,Nat.mod_lt _ hq⟩).val =
    (∏ v : Fin g.query.vertices, if physicalReach (g.query.rows ()) r v then
      HomEasyEvaluate.factor leaf (HomEasyEvaluate.pinAllow leaf (transportedPins g leaf e)) i
        (if flip then !(physicalBit (g.query.rows ()) r v true)
          else physicalBit (g.query.rows ()) r v true) v else 1) % q := by
  rw [physical_fold_eq]
  exact orientation_value q hq g H leaf e i flip r

theorem physical_orientation_machine (q : ℕ) (hq : 0 < q)
    (o : Word → Option ℕ) (g : Pins simpleGraphSignature h)
    (H : SimpleGraph (Fin h)) (leaf : Fin k → ℕ)
    (e : H ≃g HomStarForest.graph (fun i => Fin (leaf i)))
    (i : Fin k) (flip : Bool) (r : Fin g.query.vertices) :
    (HomPhysicalFold.parityFoldMachine (orientationStep q hq leaf e i flip)
      ⟨1 % q,Nat.mod_lt _ hq⟩).execute o
      ((3*q+h+1100)*(1+(g.encode [()]).length)^3)
      (unary (2*r.val) ++ g.encode [()]) =
    some (unary ((∏ v : Fin g.query.vertices,
      if physicalReach (g.query.rows ()) r v then
        HomEasyEvaluate.factor leaf
          (HomEasyEvaluate.pinAllow leaf (transportedPins g leaf e)) i
          (if flip then !(physicalBit (g.query.rows ()) r v true)
            else physicalBit (g.query.rows ()) r v true) v else 1) % q)) := by
  have hh := HomPhysicalFold.parityFoldMachine_cubic o
    (orientationStep q hq leaf e i flip) g r ⟨1 % q,Nat.mod_lt _ hq⟩
  rw [physical_orientation_value q hq g H leaf e i flip r] at hh
  exact hh

end HomStarPinsSemantics

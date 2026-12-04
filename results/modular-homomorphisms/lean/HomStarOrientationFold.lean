import HomStarPhysicalSemantics
open scoped BigOperators
namespace HomStarPinsSemantics
open HomTransfer HomRelCode HomExplicitSAT HomPhysicalParity

/-- Fixed-host lookup: both Booleans are read from the actual parity word;
the optional color is read from the actual standard pin suffix. -/
def localFactor (leaf : Fin k → ℕ) (e : Fin h → HomEasyEvaluate.Host leaf)
    (i : Fin k) (flip : Bool) (even odd : Bool) (pin : Option (Fin h)) : ℕ :=
  if even || odd then
    ((Finset.univ : Finset (Option (Fin (leaf i)))).filter fun a =>
      HomEasyEvaluate.centerBit a = (if flip then !odd else odd) ∧
        ∀ w, pin = some w → (⟨i,a⟩ : HomEasyEvaluate.Host leaf) = e w).card
  else 1

def orientationStep (q : ℕ) (hq : 0 < q) (leaf : Fin k → ℕ)
    (e : Fin h → HomEasyEvaluate.Host leaf) (i : Fin k) (flip : Bool)
    (even odd : Bool) (pin : Option (Fin h)) (r : Fin q) : Fin q :=
  ⟨(r.val * localFactor leaf e i flip even odd pin) % q,Nat.mod_lt _ hq⟩

abbrev Item (h : ℕ) := Bool × Bool × Option (Fin h)
def itemFactor (leaf : Fin k → ℕ) (e : Fin h → HomEasyEvaluate.Host leaf)
    (i : Fin k) (flip : Bool) (x : Item h) : ℕ :=
  localFactor leaf e i flip x.1 x.2.1 x.2.2

def advance (q : ℕ) (hq : 0 < q) (leaf : Fin k → ℕ)
    (e : Fin h → HomEasyEvaluate.Host leaf) (i : Fin k) (flip : Bool)
    (r : Fin q) (x : Item h) : Fin q :=
  orientationStep q hq leaf e i flip x.1 x.2.1 x.2.2 r

theorem fold_value (q : ℕ) (hq : 0 < q) (leaf : Fin k → ℕ)
    (e : Fin h → HomEasyEvaluate.Host leaf) (i : Fin k) (flip : Bool)
    (xs : List (Item h)) (r : Fin q) :
    (xs.foldl (advance q hq leaf e i flip) r).val =
      (r.val * (xs.map (itemFactor leaf e i flip)).prod) % q := by
  induction xs generalizing r with
  | nil => simp [Nat.mod_eq_of_lt r.isLt]
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    simp only [advance,orientationStep,List.map_cons,List.prod_cons,itemFactor]
    simp [Nat.mul_assoc]

def items (g : Pins simpleGraphSignature h) (r : Fin g.query.vertices) : List (Item h) :=
  List.ofFn fun v => (physicalBit (g.query.rows ()) r v false,
    physicalBit (g.query.rows ()) r v true,g.fixAt v)

theorem localFactor_value (g : Pins simpleGraphSignature h) (H : SimpleGraph (Fin h))
    (leaf : Fin k → ℕ) (e : H ≃g HomStarForest.graph (fun i => Fin (leaf i)))
    (i : Fin k) (flip : Bool) (r v : Fin g.query.vertices) :
    itemFactor leaf e i flip
      (physicalBit (g.query.rows ()) r v false,physicalBit (g.query.rows ()) r v true,g.fixAt v) =
    if physicalReach (g.query.rows ()) r v then
      HomEasyEvaluate.factor leaf (HomEasyEvaluate.pinAllow leaf (transportedPins g leaf e)) i
        (if flip then !(physicalBit (g.query.rows ()) r v true)
          else physicalBit (g.query.rows ()) r v true) v else 1 := by
  have hp : ∀ a : Option (Fin (leaf i)),
      (∀ w, g.fixAt v = some w → (⟨i,a⟩ : HomEasyEvaluate.Host leaf) = e w) ↔
        HomEasyEvaluate.pinAllow leaf (transportedPins g leaf e) v ⟨i,a⟩ = true := by
    intro a
    rw [HomEasyEvaluate.pinAllow_correct]
    cases hz : g.fixAt v with
    | none => simp [transportedPins,hz]
    | some z => simp [transportedPins,hz]
  simp only [itemFactor,localFactor,physicalReach,HomEasyEvaluate.factor]
  simp_rw [hp]

theorem orientation_value (q : ℕ) (hq : 0 < q) (g : Pins simpleGraphSignature h)
    (H : SimpleGraph (Fin h)) (leaf : Fin k → ℕ)
    (e : H ≃g HomStarForest.graph (fun i => Fin (leaf i)))
    (i : Fin k) (flip : Bool) (r : Fin g.query.vertices) :
    ((items g r).foldl (advance q hq leaf e i flip) ⟨1 % q,Nat.mod_lt _ hq⟩).val =
    (∏ v : Fin g.query.vertices, if physicalReach (g.query.rows ()) r v then
      HomEasyEvaluate.factor leaf (HomEasyEvaluate.pinAllow leaf (transportedPins g leaf e)) i
        (if flip then !(physicalBit (g.query.rows ()) r v true)
          else physicalBit (g.query.rows ()) r v true) v else 1) % q := by
  rw [fold_value]
  simp only [items,List.map_ofFn,Function.comp_def]
  simp_rw [localFactor_value g H leaf e i flip]
  rw [List.prod_ofFn]
  simp

/-- `2*k` fixed orientation passes, each with q finite states; the final
addition is a fixed finite residue lookup, not a runtime arithmetic oracle. -/
def foldedComponent (q : ℕ) (hq : 0 < q) (g : Pins simpleGraphSignature h)
    (leaf : Fin k → ℕ) (e : Fin h → HomEasyEvaluate.Host leaf)
    (r : Fin g.query.vertices) : ℕ :=
  (∑ i : Fin k,
    (((items g r).foldl (advance q hq leaf e i false) ⟨1 % q,Nat.mod_lt _ hq⟩).val +
     ((items g r).foldl (advance q hq leaf e i true) ⟨1 % q,Nat.mod_lt _ hq⟩).val)) % q

theorem foldedComponent_value (q : ℕ) (hq : 0 < q) (g : Pins simpleGraphSignature h)
    (H : SimpleGraph (Fin h)) (leaf : Fin k → ℕ)
    (e : H ≃g HomStarForest.graph (fun i => Fin (leaf i))) (r : Fin g.query.vertices) :
    foldedComponent q hq g leaf e r =
      physicalComponent leaf (HomEasyEvaluate.pinAllow leaf (transportedPins g leaf e))
        (g.query.rows ()) r % q := by
  unfold foldedComponent
  have hz :
      ((∑ i : Fin k,
        (((items g r).foldl (advance q hq leaf e i false) ⟨1 % q,Nat.mod_lt _ hq⟩).val +
         ((items g r).foldl (advance q hq leaf e i true) ⟨1 % q,Nat.mod_lt _ hq⟩).val)) : ZMod q) =
      (physicalComponent leaf (HomEasyEvaluate.pinAllow leaf (transportedPins g leaf e))
        (g.query.rows ()) r : ZMod q) := by
    simp only [Nat.cast_sum,Nat.cast_add,physicalComponent]
    apply Finset.sum_congr rfl
    intro i hi
    rw [orientation_value q hq g H leaf e i false r,
      orientation_value q hq g H leaf e i true r]
    simp
  simp only [← Nat.cast_add,← Nat.cast_sum] at hz
  simpa only [ZMod.val_natCast] using congrArg ZMod.val hz

end HomStarPinsSemantics

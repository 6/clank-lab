import HomStarPhysicalFold
import HomRootFoldMachine
import Mathlib.Data.Fintype.EquivFin
open scoped BigOperators
namespace HomStarProductControl
open HomTransfer HomRelCode HomExplicitSAT HomHardness HomStarPinsSemantics
variable {q k h : ℕ}
abbrev State (q k : ℕ) := Bool × (Fin k→Bool→Fin q)
abbrev count (q k : ℕ) := Fintype.card (State q k)
noncomputable def number : State q k ≃ Fin (count q k) := Fintype.equivFin _
def stateStep (hq : 0<q) (leaf : Fin k→ℕ)
    (e : Fin h→HomEasyEvaluate.Host leaf) (ev od : Bool) (pin : Option (Fin h))
    (s : State q k) : State q k :=
  (s.1 || (ev && od),fun i flip=>orientationStep q hq leaf e i flip ev od pin (s.2 i flip))
noncomputable def transition (hq : 0<q) (leaf : Fin k→ℕ)
    (e : Fin h→HomEasyEvaluate.Host leaf) : HomPhysicalFold.Transition (count q k) h :=
  fun ev od pin s=>number (stateStep hq leaf e ev od pin (number.symm s))
noncomputable def initial (hq : 0<q) : Fin (count q k) :=
  number (false,fun _ _=>⟨1%q,Nat.mod_lt _ hq⟩)
noncomputable def component (hq : 0<q) (s : Fin (count q k)) : Fin q :=
  ⟨if (number.symm s).1 then 0 else
    (∑ i:Fin k, (((number.symm s).2 i false).val+((number.symm s).2 i true).val))%q,
    by split <;> (first | exact hq | exact Nat.mod_lt _ hq)⟩

def stateAdvance (hq : 0<q) (leaf : Fin k→ℕ)
    (e : Fin h→HomEasyEvaluate.Host leaf) (s : State q k) (x : HomPhysicalFold.Item h) :=
  stateStep hq leaf e x.1.1 x.1.2 x.2 s

theorem decode_fold (hq : 0<q) (leaf : Fin k→ℕ)
    (e : Fin h→HomEasyEvaluate.Host leaf) (xs : List (HomPhysicalFold.Item h)) (s : State q k) :
    number.symm (xs.foldl (HomPhysicalFold.advance (transition hq leaf e)) (number s))=
      xs.foldl (stateAdvance hq leaf e) s := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    simpa [HomPhysicalFold.advance,transition,stateAdvance] using ih (stateAdvance hq leaf e s x)

theorem orientation_fold (hq : 0<q) (leaf : Fin k→ℕ)
    (e : Fin h→HomEasyEvaluate.Host leaf) (xs : List (HomPhysicalFold.Item h))
    (s : State q k) (i : Fin k) (flip : Bool) :
    (xs.foldl (stateAdvance hq leaf e) s).2 i flip =
      xs.foldl (HomPhysicalFold.advance (orientationStep q hq leaf e i flip)) (s.2 i flip) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simpa [List.foldl_cons,stateAdvance,stateStep,HomPhysicalFold.advance] using
      (ih (stateAdvance hq leaf e s x))

theorem odd_fold (hq : 0<q) (leaf : Fin k→ℕ)
    (e : Fin h→HomEasyEvaluate.Host leaf) (xs : List (HomPhysicalFold.Item h)) (s : State q k) :
    (xs.foldl (stateAdvance hq leaf e) s).1 =
      (s.1 || xs.any (fun x=>x.1.1 && x.1.2)) := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    simpa [List.foldl_cons,stateAdvance,stateStep,Bool.or_assoc] using ih (stateAdvance hq leaf e s x)

theorem actual_odd (hq : 0<q) (leaf : Fin k→ℕ)
    (e : Fin h→HomEasyEvaluate.Host leaf) (g : Pins simpleGraphSignature h)
    (r : Fin g.query.vertices) :
    (number.symm ((HomPhysicalFold.items g r).foldl
      (HomPhysicalFold.advance (transition hq leaf e)) (initial (k:=k) hq))).1 =
      (HomPhysicalFold.items g r).any (fun x=>x.1.1 && x.1.2) := by
  rw [initial,decode_fold,odd_fold]
  rfl

theorem actual_component (hq : 0<q) (leaf : Fin k→ℕ)
    (g : Pins simpleGraphSignature h) (H : SimpleGraph (Fin h))
    (e : H ≃g HomStarForest.graph (fun i=>Fin (leaf i))) (r : Fin g.query.vertices) :
    (component hq ((HomPhysicalFold.items g r).foldl
      (HomPhysicalFold.advance (transition hq leaf e)) (initial (k:=k) hq))).val =
    if (HomPhysicalFold.items g r).any (fun x=>x.1.1 && x.1.2) then 0 else
      physicalComponent leaf (HomEasyEvaluate.pinAllow leaf (transportedPins g leaf e))
        (g.query.rows ()) r % q := by
  simp only [component,actual_odd]
  split
  · rfl
  · have hs : ∀ i flip,
        (number.symm ((HomPhysicalFold.items g r).foldl
          (HomPhysicalFold.advance (transition hq leaf e)) (initial (k:=k) hq))).2 i flip =
        ((HomPhysicalFold.items g r).foldl
          (HomPhysicalFold.advance (orientationStep q hq leaf e i flip))
          ⟨1%q,Nat.mod_lt _ hq⟩) := by
      intro i flip
      rw [initial,decode_fold,orientation_fold]
    simp_rw [hs]
    simp_rw [physical_fold_eq]
    change foldedComponent q hq g leaf e r=_
    exact foldedComponent_value q hq g H leaf e r

theorem count_value (q k : ℕ) : count q k=2*q^(2*k) := by
  simp only [count,State,Fintype.card_prod,Fintype.card_bool,Fintype.card_fun,Fintype.card_fin]
  rw [←pow_mul]

/-- The two orientations partition all allowed colors on an isolated source
vertex, including singleton target stars with zero leaves. -/
theorem isolate_local (leaf : Fin k→ℕ) (e : Fin h→HomEasyEvaluate.Host leaf)
    (i : Fin k) (pin : Option (Fin h)) :
    localFactor leaf e i false true false pin+localFactor leaf e i true true false pin =
      ((Finset.univ : Finset (Option (Fin (leaf i)))).filter fun a=>
        ∀ w,pin=some w→(⟨i,a⟩ : HomEasyEvaluate.Host leaf)=e w).card := by
  classical
  change ((Finset.univ : Finset (Option (Fin (leaf i)))).filter fun a=>
    HomEasyEvaluate.centerBit a=false ∧
      ∀ w,pin=some w→(⟨i,a⟩ : HomEasyEvaluate.Host leaf)=e w).card+
    ((Finset.univ : Finset (Option (Fin (leaf i)))).filter fun a=>
    HomEasyEvaluate.centerBit a=true ∧
      ∀ w,pin=some w→(⟨i,a⟩ : HomEasyEvaluate.Host leaf)=e w).card=_
  simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  cases HomEasyEvaluate.centerBit a <;> simp

theorem isolate_unpinned (leaf : Fin k→ℕ) (e : Fin h→HomEasyEvaluate.Host leaf) (i : Fin k) :
    localFactor leaf e i false true false none+localFactor leaf e i true true false none =
      leaf i+1 := by
  rw [isolate_local]
  simp

noncomputable def rootFactor (hq : 0<q) (least : Bool) (s : Fin (count q k)) : ℕ :=
  if least then (component hq s).val else 1

noncomputable def combine (hq : 0<q) (least : Bool) (a : Fin q)
    (s : Fin (count q k)) : Fin q :=
  ⟨(a.val*rootFactor hq least s)%q,Nat.mod_lt _ hq⟩

theorem rootFactor_value (hq : 0<q) (leaf : Fin k→ℕ)
    (g : Pins simpleGraphSignature h) (H : SimpleGraph (Fin h))
    (e : H ≃g HomStarForest.graph (fun i=>Fin (leaf i)))
    (r : Fin g.query.vertices) (least : Bool) :
    rootFactor hq least ((HomPhysicalFold.items g r).foldl
      (HomPhysicalFold.advance (transition hq leaf e)) (initial (k:=k) hq)) =
      if least then
        (if (HomPhysicalFold.items g r).any (fun x=>x.1.1 && x.1.2) then 0 else
          physicalComponent leaf (HomEasyEvaluate.pinAllow leaf (transportedPins g leaf e))
            (g.query.rows ()) r % q)
      else 1 := by
  simp only [rootFactor,actual_component]

/-- Exactly one modular multiplication for each scanned root. Nonleast roots
contribute the literal neutral factor; no modular division or inverse of two. -/
theorem combine_fold (hq : 0<q) (xs : List (Bool × Fin (count q k))) (a : Fin q) :
    (xs.foldl (fun a x=>combine hq x.1 a x.2) a).val =
      (a.val*(xs.map fun x=>rootFactor hq x.1 x.2).prod)%q := by
  induction xs generalizing a with
  | nil => simp [Nat.mod_eq_of_lt a.isLt]
  | cons x xs ih =>
    rw [List.foldl_cons,ih]
    simp only [combine,List.map_cons,List.prod_cons]
    simp [Nat.mul_assoc]

theorem scan_roots (hq : 0<q) (leaf : Fin k→ℕ)
    (g : Pins simpleGraphSignature h) (H : SimpleGraph (Fin h))
    (e : H ≃g HomStarForest.graph (fun i=>Fin (leaf i)))
    (least : Fin g.query.vertices→Bool) :
    ((List.ofFn fun r : Fin g.query.vertices=>
      (least r,(HomPhysicalFold.items g r).foldl
        (HomPhysicalFold.advance (transition hq leaf e)) (initial (k:=k) hq))).foldl
      (fun a x=>combine hq x.1 a x.2) ⟨1%q,Nat.mod_lt _ hq⟩).val =
      (∏ r : Fin g.query.vertices,if least r then
        (if (HomPhysicalFold.items g r).any (fun x=>x.1.1 && x.1.2) then 0 else
          physicalComponent leaf (HomEasyEvaluate.pinAllow leaf (transportedPins g leaf e))
            (g.query.rows ()) r % q)
      else 1)%q := by
  rw [combine_fold]
  simp only [List.map_ofFn,Function.comp_def]
  simp_rw [rootFactor_value hq leaf g H e]
  rw [List.prod_ofFn]
  simp
end HomStarProductControl

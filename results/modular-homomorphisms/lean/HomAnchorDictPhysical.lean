import HomAnchorDictionary
import HomAnchorDense

/-! The tape dictionary agrees, position by position, with the physical anchor quotient.
The host rank function is fixed finite control. The unpinned ranks are computed from
the source pin suffix, in its original vertex order. -/
namespace HomAnchorMachine
open HomTransfer HomRelDigits HomDigits HomQueryTables HomDenseNumbering HomAnchorDense
open HomHardness HomHardness.Blocks HomRelCode
variable {n h : ℕ}

def before (xs : List (Fin n)) (v : Fin n → Option ℕ) (i : Fin n) :=
  (xs.filter (fun j => decide (j < i) && (v j).isNone)).length

def atRank (r s : ℕ) (f : ℕ → ℕ) : Option ℕ → ℕ
  | none => r+s
  | some j => f j

theorem labels_sorted (xs : List (Fin n)) (hs : xs.Pairwise (·<·))
    (v : Fin n → Option ℕ) (f : ℕ → ℕ) (r : ℕ) :
    labels f r (xs.map v)=xs.map (fun i => atRank r (before xs v i) f (v i)) := by
  induction xs generalizing r with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨hx,ht⟩ := List.pairwise_cons.mp hs
    have he : xs.filter (fun j => decide (j<x) && (v j).isNone)=[] := by
      apply List.filter_eq_nil_iff.mpr
      intro j hj
      simp [not_lt_of_gt (hx j hj)]
    have hf : before (x::xs) v x=0 := by simp [before,he]
    cases hv : v x with
    | none =>
      simp only [List.map_cons,hv,labels,atRank,hf,Nat.add_zero,List.cons.injEq,true_and]
      rw [ih ht (r+1)]
      apply List.map_congr_left
      intro i hi
      have hb : before (x::xs) v i=before xs v i+1 := by simp [before,hx i hi,hv]
      cases v i <;> simp [atRank,hb,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
    | some a =>
      simp only [List.map_cons,hv,labels,atRank,List.cons.injEq,true_and]
      rw [ih ht r]
      apply List.map_congr_left
      intro i hi
      have hb : before (x::xs) v i=before xs v i := by simp [before,hv]
      rw [hb]
      rfl

noncomputable def fixedRank (F : Finset (Finset (Fin h))) (j : ℕ) : ℕ :=
  if hj : j<h then (number (hostEdges F) ⟨j,hj⟩).val else 0

def pinListNat (pins : HomQueryTables.Pins n (Fin h)) : List (Option ℕ) :=
  (List.ofFn id).map (fun i => (lookupPin i pins).map Fin.val)

theorem options_encode (pins : HomQueryTables.Pins n (Fin h)) :
    (pinListNat pins).flatMap opt =
      (List.ofFn (fun i => lookupPin i pins)).flatMap optCode := by
  have ho (a : Option (Fin h)) : opt (a.map Fin.val)=optCode a := by cases a <;> rfl
  simp only [pinListNat,List.flatMap_map,Function.comp_def,ho,List.ofFn_eq_map,List.map_id]

theorem all_host_ranks (pins : HomQueryTables.Pins n (Fin h)) (j : ℕ)
    (hj : some j ∈ pinListNat pins) : j<h := by
  obtain ⟨i,_,hi⟩ := List.mem_map.mp hj
  cases e : lookupPin i pins with
  | none => simp [e] at hi
  | some a =>
    simp [e] at hi
    exact hi ▸ a.isLt

theorem freeCount_map (v : Fin n → Option (Fin h)) (xs : List (Fin n)) :
    freeCount (xs.map (fun i => (v i).map Fin.val))=(xs.filter fun i => (v i).isNone).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases e : v x <;> simp_all [freeCount,e]

theorem physical_labels (pins : HomQueryTables.Pins n (Fin h)) (F : Finset (Finset (Fin h))) :
    labels (fixedRank F) (representatives (hostEdges F)).length (pinListNat pins)=
      List.ofFn (fun i => (label pins F (.inr i)).val) := by
  let v : Fin n → Option ℕ := fun i => (lookupPin i pins).map Fin.val
  let xs : List (Fin n) := List.ofFn id
  have hs : xs.Pairwise (·<·) := List.pairwise_ofFn.mpr fun _ _ hij => hij
  change labels _ _ (xs.map v)=_
  rw [labels_sorted xs hs v]
  have hm : xs.map (fun i => (label pins F (.inr i)).val) =
      List.ofFn (fun i => (label pins F (.inr i)).val) := List.map_ofFn id _
  rw [← hm]
  apply List.map_congr_left
  intro i _
  cases hi : lookupPin i pins with
  | some a => simp [v,hi,atRank,fixedRank,label_pinned_value pins F i a hi]
  | none =>
    have hb : before xs v i=((freeVertices pins).filter (fun j => j < i)).length := by
      simp only [before,xs,v,freeVertices,List.filter_filter]
      congr 2
      funext j
      cases lookupPin j pins <;> rfl
    simp [v,hi,atRank,hb,label_free_value pins F i hi]

theorem physical_dictionary {o : Word → Option ℕ}
    (pins : HomQueryTables.Pins n (Fin h)) (F : Finset (Finset (Fin h))) (w : Word) :
    Executes o (dictionary h (fixedRank F))
      (state ((List.ofFn (fun i => lookupPin i pins)).flatMap optCode)
        (representatives (hostEdges F)).length w)
      (cost (fixedRank F) (representatives (hostEdges F)).length (pinListNat pins))
      (state [] ((representatives (hostEdges F)).length+(freeVertices pins).length)
        (((List.ofFn (fun i => (label pins F (.inr i)).val)).flatMap unary).reverse ++ w)) := by
  have he := dict_exec (o := o) h (fixedRank F) (pinListNat pins) (all_host_ranks pins)
    (representatives (hostEdges F)).length w
  rw [options_encode,physical_labels] at he
  simpa only [pinListNat,freeCount_map,freeVertices] using he

theorem physical_dictionary_cost (pins : HomQueryTables.Pins n (Fin h))
    (F : Finset (Finset (Fin h))) :
    cost (fixedRank F) (representatives (hostEdges F)).length (pinListNat pins)
      ≤ n*(5*(h+n)+2*h+6)+1 := by
  have hr := representatives_length (hostEdges F)
  have hl : (pinListNat pins).length=n := by simp [pinListNat]
  have hf (j : ℕ) (hj : j<h) : fixedRank F j≤h := by
    have hh := (number (hostEdges F) ⟨j,hj⟩).isLt
    simp only [fixedRank,dif_pos hj]
    omega
  have z := cost_le (fixedRank F) h h hf (pinListNat pins) (all_host_ranks pins)
    (representatives (hostEdges F)).length (h+n) (by omega)
  simpa only [hl,two_mul,Nat.add_assoc] using z

end HomAnchorMachine

#print axioms HomAnchorMachine.physical_dictionary
#print axioms HomAnchorMachine.physical_dictionary_cost

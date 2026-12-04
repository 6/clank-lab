import HomLeastRootMachine
set_option maxRecDepth 8192
namespace HomPhysicalRoot
open HomPhysicalParity HomPhysicalSweep HomHardness HomHardness.Blocks Function

theorem lift_surjective (j:Fin (2*n)):∃v:Fin n,∃b:Bool,liftVertex v b=j:=by
  let v:Fin n:=⟨j.val/2,by have hj:=j.isLt; omega⟩
  by_cases h:j.val%2=1
  · refine ⟨v,true,?_⟩
    apply Fin.ext
    simp only[liftVertex_val]
    dsimp[v]
    omega
  · refine ⟨v,false,?_⟩
    apply Fin.ext
    simp only[liftVertex_val]
    dsimp[v]
    omega

theorem result_length (rs:List (Fin 2→Fin n)) (a:Fin n):
    (result rs a).length=2*n:=by simp[result,bits]

def IsLeast (rs:List (Fin 2→Fin n)) (a:Fin n):Prop:=
  ∀v:Fin n,∀b:Bool,
    (Undirected.graph (coverRows rs)).Reachable (liftVertex a false) (liftVertex v b)→a.val≤v.val

theorem prefix_bad_iff (rs:List (Fin 2→Fin n)) (a:Fin n):
    ((result rs a).take (2*a.val)).contains true=true ↔
      ∃v:Fin n,∃b:Bool,v.val<a.val ∧
        (Undirected.graph (coverRows rs)).Reachable (liftVertex a false) (liftVertex v b):=by
  rw[List.contains_iff,List.mem_take_iff_getElem]
  constructor
  · rintro ⟨j,hj,hbit⟩
    have jn:j<2*n:=by simpa[result_length] using lt_of_lt_of_le hj (Nat.min_le_right _ _)
    obtain ⟨v,b,hv⟩:=lift_surjective (⟨j,jn⟩:Fin (2*n))
    have he:(liftVertex v b).val=j:=congrArg Fin.val hv
    have hh:(result rs a)[(liftVertex v b).val]?=some true:=by
      rw[he,List.getElem?_eq_getElem]
      simpa using congrArg some hbit
    refine ⟨v,b,?_,(result_reach rs a v b).mp hh⟩
    have hjk:j<2*a.val:=lt_of_lt_of_le hj (Nat.min_le_left _ _)
    cases b <;> simp[liftVertex] at he <;> omega
  · rintro ⟨v,b,hv,hr⟩
    have hh:=(result_reach rs a v b).mpr hr
    have hj:(liftVertex v b).val<min (2*a.val) (result rs a).length:=by
      have hn:=(liftVertex v b).isLt
      rw[result_length]
      cases b <;> simp[liftVertex] at * <;> omega
    refine ⟨(liftVertex v b).val,hj,?_⟩
    have hn:(liftVertex v b).val<(result rs a).length:=lt_of_lt_of_le hj (Nat.min_le_right _ _)
    rw[List.getElem?_eq_getElem hn] at hh
    exact Option.some.inj hh

theorem prefix_root_iff (rs:List (Fin 2→Fin n)) (a:Fin n):
    flagWord (((result rs a).take (2*a.val)).contains true)=[] ↔ IsLeast rs a:=by
  have hp:=prefix_bad_iff rs a
  simp only[flagWord]
  constructor
  · intro hf v b hr
    by_contra ha
    have hb:((result rs a).take (2*a.val)).contains true=true:=
      hp.mpr ⟨v,b,by omega,hr⟩
    rw[hb] at hf
    cases hf
  · intro hl
    have hb:((result rs a).take (2*a.val)).contains true=false:=by
      cases h:((result rs a).take (2*a.val)).contains true with
      | false=>rfl
      | true=>
        obtain ⟨v,b,hv,hr⟩:=hp.mp h
        have hh:=hl v b hr
        omega
    rw[hb]
    rfl

/-- This is a physical prefix scan, not an invocation of a noncomputable
connected-component decision procedure. -/
theorem rootCheck_result (o:Word→Option ℕ) (rs:List (Fin 2→Fin n)) (a:Fin n)
    (s:Store (Fin 6)) (hs:s 0=result rs a)
    (hc:s 1=List.replicate (2*a.val) true) (hf:s 2=[]) (h4:s 4=[]) (h5:s 5=[]) :
    ∃time≤22*n+3,∃t,Executes o rootCheck s time t ∧
      t 0=result rs a ∧ (t 2=[] ↔ IsLeast rs a):=by
  let left:=(result rs a).take (2*a.val)
  let tail:=(result rs a).drop (2*a.val)
  have ha:2*a.val≤(result rs a).length:=by rw[result_length]; have hh:=a.isLt; omega
  have hlen:left.length=2*a.val:=by simp[left,List.length_take,Nat.min_eq_left ha]
  have hh:=rootCheck_exec o left tail s
    (by simpa[left,tail] using hs) (by simpa[hlen] using hc) hf h4 h5
  obtain ⟨time,ht,he⟩:=hh
  refine ⟨time,?_,_,he,?_,?_⟩
  · have hj:=a.isLt
    have hw:(left++tail).length=2*n:=by simp[left,tail,result_length]
    rw[hw,hlen] at ht
    omega
  · simp[hs]
  · simpa[left] using prefix_root_iff rs a
end HomPhysicalRoot
#print axioms HomPhysicalRoot.rootCheck_result

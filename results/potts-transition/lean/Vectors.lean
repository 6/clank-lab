import Flip

namespace Potts

private theorem vectorsNodup {α : Type} {xs : List α} (hxs : xs.Nodup) (d : Nat) :
    (vectors xs d).Nodup := by
  induction d with
  | zero => simp [vectors]
  | succ d ih =>
    change (_ : List (Fin (d + 1) → α)).Pairwise (· ≠ ·)
    rw [vectors, List.pairwise_flatMap]
    refine ⟨?_, ?_⟩
    · intro a _
      rw [List.pairwise_map]
      apply ih.imp
      intro f g hfg heq
      apply hfg
      funext j
      simpa only [Fin.cases_succ] using congrFun heq j.succ
    · apply hxs.imp
      intro a b hab f hf g hg heq
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp hf
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hg
      apply hab
      simpa only [Fin.cases_zero] using congrFun heq 0

theorem cubeNodup (d N : Nat) : (cube d N).Nodup := by
  unfold cube
  apply vectorsNodup
  change (List.map (fun i : Nat => (i : Int) - (N : Int)) (List.range (2 * N + 1))).Pairwise (· ≠ ·)
  rw [List.pairwise_map]
  apply List.nodup_range.imp
  intro a b hab heq
  exact hab (by omega)

private theorem vectorsCoordinateMem {α : Type} {xs : List α} {d : Nat}
    {x : Fin d → α} (hx : x ∈ vectors xs d) (i : Fin d) : x i ∈ xs := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    rw [vectors] at hx
    obtain ⟨a, ha, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.cases_zero] using ha
    · simpa only [Fin.cases_succ] using ih hf j

theorem wrapCube {d N : Nat} {x : V d} (hx : x ∈ cube d N) : wrap N x = x := by
  funext i
  have hi := vectorsCoordinateMem hx i
  obtain ⟨k, hk, hkx⟩ := List.mem_map.mp hi
  have hklt := List.mem_range.mp hk
  have hnonneg : 0 ≤ x i + (N : Int) := by omega
  have hlt : x i + (N : Int) < ((2 * N + 1 : Nat) : Int) := by omega
  unfold wrap
  rw [Int.emod_eq_of_lt hnonneg hlt]
  omega

private theorem flipVecCasesZero {d : Nat} (a : Bool) (b : Fin d → Bool) :
    flipVec 0 (Fin.cases a b) = Fin.cases (!a) b := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [flipVec]
  · simp [flipVec, Fin.succ_ne_zero]

private theorem flipVecCasesSucc {d : Nat} (i : Fin d) (a : Bool) (b : Fin d → Bool) :
    flipVec i.succ (Fin.cases a b) = Fin.cases a (flipVec i b) := by
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [flipVec, Ne.symm (Fin.succ_ne_zero i)]
  · simp [flipVec]

theorem flipVecPerm {d : Nat} (i : Fin d) :
    ((vectors [true,false] d).map (flipVec i)).Perm (vectors [true,false] d) := by
  induction d with
  | zero => exact Fin.elim0 i
  | succ d ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [vectors, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_append, List.map_map, Function.comp_def, flipVecCasesZero, Bool.not_true,
        Bool.not_false]
      exact List.perm_append_comm
    · simp only [vectors, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_append, List.map_map, Function.comp_def, flipVecCasesSucc]
      simpa only [List.map_map, Function.comp_def] using
        ((ih j).map (fun f (k : Fin (d + 1)) => (Fin.cases true f k : Bool))).append
          ((ih j).map (fun f (k : Fin (d + 1)) => (Fin.cases false f k : Bool)))

end Potts

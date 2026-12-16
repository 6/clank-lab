import MirrorSum

/- Reflection and maximization on the periodic cell. -/
namespace Potts.Cut
open SliceFinite
open scoped Classical
variable {d N q m n : Nat}

def mismatch (x y : Fin (m+1)) := if x = y then 0 else 1
def bad (N : Nat) (f : Shift d m) := charge N mismatch f

private theorem mismatch_sym (x y : Fin (m+1)) : mismatch x y = mismatch y x := by
  simp [mismatch,eq_comm]

private theorem diagonalCost (es : List (Edge d)) (f : Shift d m) :
    (es.map fun e => mismatch (f e.1) (f e.1)).sum = 0 := by
  simp [mismatch,List.map_const',List.sum_replicate_nat]

theorem torusSplit (hN : 0 < N) (hq : 0 < q) (b : Rat) (hb : 1 ≤ b)
    (g : Code q m n) (f : Shift d m) (hf : 0 < bad N f) :
    Split (Z N hq b g) (bad N) (ensemble d (m+1) N (by omega)) f := by
  obtain ⟨z,hz,hpos⟩ := List.sum_pos_iff_exists_pos_nat.mp hf
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
  obtain ⟨M,hm⟩ := mirror_exists hN e he
  obtain ⟨h,hu,hv⟩ := M.copies f
  let u := M.copy f true
  let v := M.copy f false
  have mem (a) : M.copy f a ∈ ensemble d (m+1) N (by omega) := by
    apply (mem_assignments (fun i => List.mem_finRange i)).mpr
    intro x hx
    simp [Mirror.copy,hx]
  have hp : 0 < (M.cutEdges.map fun e => mismatch (u e.1) (v e.1)).sum := by
    have hx := (h _ ((mem_edges e).mp he)).2 (Int.le_of_lt hm.1)
    have hy := (M.cross e he (.inl hm)).2
    rw [hy] at hx
    apply List.sum_pos_iff_exists_pos_nat.mpr
    refine ⟨_,List.mem_map_of_mem (a := e) ?_,?_⟩
    · exact List.mem_filter.mpr ⟨he,decide_eq_true (show M.across e from hm)⟩
    · unfold cost at hpos
      rw [hx.1,hx.2] at hpos
      exact hpos
  refine ⟨u,mem _,v,mem _,M.planeCost mismatch f,M.inside mismatch u,M.inside mismatch v,
    ?_,?_,?_,Half d q n,V d → Fin q,b,hb,n,coords q n M.cutEdges,M.w b,
    M.ps hq,M.c b g f,?_,M.halves hq g u,M.halves hq g v,?_⟩
  · rw [bad,M.formula mismatch mismatch_sym h]
    exact Nat.lt_add_of_pos_right hp
  · rw [bad,M.formula mismatch mismatch_sym hu,diagonalCost,Nat.add_zero]
  · rw [bad,M.formula mismatch mismatch_sym hv,diagonalCost,Nat.add_zero]
  · intro p
    exact Rat.pow_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr (by grind)))
  · exact ⟨M.identify hq b g h,M.identify hq b g hu,M.identify hq b g hv⟩

def displaced (H : Nat) (j : Fin q) : Code q m (m+H) :=
  fun a i c => ⟨(if c = j then a.val else 0) + (if c = i then H else 0), by
    split <;> split <;> omega⟩

theorem unchanged (H : Nat) (j i k : Fin q) (a : Fin (m+1)) :
    metric (displaced H j a i) (displaced H j a k) =
    metric (displaced H j (0 : Fin (m+1)) i) (displaced H j (0 : Fin (m+1)) k) := by
  unfold metric
  apply congrArg List.sum
  apply List.map_congr_left
  intro c _
  simp [displaced,sq,Nat.add_sub_add_left]

theorem domination (hN : 0 < N) (hq : 0 < q) (b : Rat) (hb : 1 ≤ b)
    (H : Nat) (j : Fin q) (f : Shift d m) :
    Z N hq b (displaced H j) f ≤
    Z N hq b (displaced H j) (fun _ : V d => (0 : Fin (m+1))) := by
  let g : Code q m (m+H) := displaced H j
  let z : Shift d m := fun _ => 0
  let t : Shift d m := fun x => if x ∈ cube d N then f x else 0
  have ht : t ∈ ensemble d (m+1) N (by omega) := by
    apply (mem_assignments (fun i => List.mem_finRange i)).mpr
    intro x hx
    simp [t,hx]
  have eq (a c : Shift d m) (h : ∀ e ∈ edges d N, ∀ i k,
      metric (g (a e.1) i) (g (a (tip N e)) k) =
        metric (g (c e.1) i) (g (c (tip N e)) k)) :
      Z N hq b g a = Z N hq b g c := by
    unfold Z
    congr 1
    funext s
    apply congrArg (fun i : Nat => (b⁻¹)^i)
    apply congrArg List.sum
    apply List.map_congr_left
    intro e he
    exact h e he _ _
  have he : Z N hq b g f = Z N hq b g t := by
    apply eq
    intro e he i k
    simp only [t,(mem_edges e).mp he,Transfer.wrapMem,tip,ite_true]
  change Z N hq b g f ≤ Z N hq b g z
  rw [he]
  apply maximize _ _ _ (fun a _ => torusSplit hN hq b hb g a) _ _ t ht
  intro a _ ha
  suffices Z N hq b g a = Z N hq b g z by rw [this]; exact Rat.le_refl
  apply eq
  intro e he i k
  have h : a e.1 = a (tip N e) := by
    apply Classical.byContradiction
    intro hn
    have : 0 < bad N a := List.sum_pos_iff_exists_pos_nat.mpr
      ⟨_,List.mem_map_of_mem he, by simp [cost,mismatch,hn]⟩
    omega
  rw [h]
  exact unchanged H j i k _

#print axioms torusSplit
#print axioms domination
end Potts.Cut

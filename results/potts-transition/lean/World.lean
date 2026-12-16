import Route

namespace Potts

variable {d q : Nat}

private theorem vectors_mem_of_coords {α : Type} {xs : List α} {n : Nat}
    (x : Fin n → α) (h : ∀ i, x i ∈ xs) : x ∈ vectors xs n := by
  induction n with
  | zero =>
    have hx : x = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
    simp [vectors, hx]
  | succ n ih =>
    rw [vectors, List.mem_flatMap]
    refine ⟨x 0, h 0, List.mem_map.mpr ⟨fun i => x i.succ, ih _ (fun i => h i.succ), ?_⟩⟩
    funext i
    exact Fin.cases rfl (fun _ => rfl) i

private theorem vectors_length {α : Type} (xs : List α) (n : Nat) :
    (vectors xs n).length = xs.length ^ n := by
  induction n with
  | zero => simp [vectors]
  | succ n ih =>
    simp [vectors, List.length_flatMap, ih, List.map_const', List.sum_replicate_nat,
      Nat.pow_succ, Nat.mul_comm]

theorem cube_len (d n : Nat) : (cube d n).length = (2*n+1)^d := by
  simp [cube, vectors_length]

private theorem cube_mem_of_bounds {x : V d} {n : Nat}
    (h : ∀ i, -(n : Int) ≤ x i ∧ x i ≤ n) : x ∈ cube d n := by
  apply vectors_mem_of_coords
  intro i
  obtain ⟨hl, hr⟩ := h i
  have hcast : ((x i + n).toNat : Int) = x i + n := Int.toNat_of_nonneg (by omega)
  apply List.mem_map.mpr
  refine ⟨(x i + n).toNat, List.mem_range.mpr ?_, ?_⟩ <;> omega

private theorem le_sum_of_nat_mem {a : Nat} {xs : List Nat} (h : a ∈ xs) :
    a ≤ xs.sum := by
  induction xs with
  | nil => simp at h
  | cons b xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h
      simp only [List.sum_cons]
      omega

theorem cube_dist {x : V d} {n : Nat} (h : dist (zero d) x ≤ n) :
    x ∈ cube d n := by
  apply cube_mem_of_bounds
  intro i
  have hi : (x i).natAbs ≤ dist (zero d) x := by
    unfold dist
    apply le_sum_of_nat_mem
    exact List.mem_map.mpr ⟨i, List.mem_finRange i, by simp [zero]⟩
  have hib := Nat.le_trans hi h
  rcases Int.natAbs_eq (x i) with hp | hp <;> omega

private theorem wrap_mem_cube (n : Nat) (x : V d) : wrap n x ∈ cube d n := by
  apply cube_mem_of_bounds
  intro i
  have hm : (0 : Int) < ((2*n+1 : Nat) : Int) := by omega
  have hlo := Int.emod_nonneg (x i + n) (Int.ne_of_gt hm)
  have hhi := Int.emod_lt_of_pos (x i + n) hm
  unfold wrap
  omega

private theorem wrap_wrap (n : Nat) (x : V d) : wrap n (wrap n x) = wrap n x := by
  funext i
  simp only [wrap, Int.sub_add_cancel, Int.emod_emod]

private theorem wrap_step_wrap (n : Nat) (x : V d) (i : Fin d) (s : Int) :
    wrap n (step (wrap n x) i s) = wrap n (step x i s) := by
  funext j
  by_cases h : i = j
  · simp only [wrap, step, h, ite_true]
    have reorder (a : Int) : a - n + s + n = a + s := by omega
    rw [reorder, Int.emod_add_emod]
    rw [show x j + s + (n : Int) = x j + n + s by omega]
  · simpa only [wrap, step, h, ite_false] using congrFun (wrap_wrap n x) j

private theorem fields_const_mem {marks : List (Mark d q)} {a : Mark d q}
    (ha : a ∈ marks) (xs : List (V d)) :
    (fun _ => a) ∈ fields marks (fun _ => a) xs := by
  induction xs with
  | nil => simp [fields]
  | cons x xs ih =>
    rw [fields, List.mem_flatMap]
    refine ⟨a, ha, List.mem_map.mpr ⟨fun _ => a, ih, ?_⟩⟩
    funext y
    simp

private theorem closed_mem_worlds (hq : 0 < q) (n : Nat) :
    (fun _ => (⟨0, hq⟩, fun _ => false)) ∈ worlds d q n := by
  rw [worlds, dite_eq_left hq]
  apply List.mem_map.mpr
  refine ⟨fun _ => (⟨0, hq⟩, fun _ => false), fields_const_mem ?_ _, rfl⟩
  apply List.mem_flatMap.mpr
  refine ⟨⟨0, hq⟩, List.mem_finRange _, List.mem_map.mpr ⟨fun _ => false, ?_, rfl⟩⟩
  exact vectors_mem_of_coords _ (fun _ => by simp)

theorem mass_pos (hq : 0 < q) (t : Odds) (N : Nat) :
    0 < mass d q t N (fun _ => True) := by
  unfold mass
  apply List.sum_pos_iff_exists_pos_nat.mpr
  let f : State d q := fun _ => (⟨0, hq⟩, fun _ => false)
  refine ⟨weight t N f, List.mem_map.mpr ⟨f, closed_mem_worlds hq N, by simp⟩, ?_⟩
  unfold weight
  apply List.prod_pos_iff_forall_pos_nat.mpr
  intro a ha
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
  apply List.prod_pos_iff_forall_pos_nat.mpr
  intro b hb
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
  simpa [f] using t.hv

private theorem world_eq_of_wrap_eq {N : Nat} {f : State d q} (hw : f ∈ worlds d q N)
    {x y : V d} (h : wrap N x = wrap N y) : f x = f y := by
  unfold worlds at hw
  split at hw
  · obtain ⟨g, _, rfl⟩ := List.mem_map.mp hw
    exact congrArg g h
  · simp at hw

private theorem forward_color {t : Odds} {N : Nat} {f : State d q}
    (hw : f ∈ worlds d q N) (hp : 0 < weight t N f) (x : V d) (i : Fin d)
    (h : (f x).2 i = true) : (f x).1 = (f (step x i 1)).1 := by
  have hx : f (wrap N x) = f x := world_eq_of_wrap_eq hw (wrap_wrap N x)
  have hy : f (step (wrap N x) i 1) = f (step x i 1) :=
    world_eq_of_wrap_eq hw (wrap_step_wrap N x i 1)
  unfold weight at hp
  have hvertex := List.prod_pos_iff_forall_pos_nat.mp hp _
    (List.mem_map_of_mem (wrap_mem_cube N x))
  have hedge := List.prod_pos_iff_forall_pos_nat.mp hvertex _
    (List.mem_map_of_mem (List.mem_finRange i))
  rw [hx, hy, h] at hedge
  by_cases he : (f x).1 = (f (step x i 1)).1
  · exact he
  · simp [he] at hedge

private theorem step_back_forward (x : V d) (i : Fin d) :
    step (step x i (-1)) i 1 = x := by
  funext j
  by_cases h : i = j
  · simp only [step, h, ite_true]
    omega
  · simp [step, h]

theorem path_color {t : Odds} {N : Nat} {f : State d q}
    (hw : f ∈ worlds d q N) (hp : 0 < weight t N f)
    {x y : V d} (h : Path f x y) : (f x).1 = (f y).1 := by
  induction h with
  | start => rfl
  | @forward y i _ hb ih =>
    exact ih.trans (forward_color hw hp y i hb)
  | @back y i _ hb ih =>
    have hc := forward_color hw hp (step y i (-1)) i hb
    rw [step_back_forward] at hc
    exact ih.trans hc.symm

end Potts

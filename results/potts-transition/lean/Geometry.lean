import Route

namespace Potts

variable {d q : Nat}

theorem shifted_dist (x y : V d) :
    dist (zero d) (fun i => y i - x i) = dist x y := by
  unfold dist
  congr 1
  apply List.map_congr_left
  intro i _
  change (0 - (y i - x i)).natAbs = (x i - y i).natAbs
  have h : 0 - (y i - x i) = x i - y i := by omega
  rw [h]

theorem geometry_dist_self (x : V d) : dist x x = 0 := by
  simp [dist, List.map_const']

theorem geometry_dist_triangle (x y z : V d) :
    dist x z ≤ dist x y + dist y z := by
  unfold dist
  generalize List.finRange d = indices
  induction indices with
  | nil => simp
  | cons i is ih =>
      simp only [List.map_cons, List.sum_cons]
      have h := Int.natAbs_add_le (x i - y i) (y i - z i)
      have he : x i - y i + (y i - z i) = x i - z i := by omega
      rw [he] at h
      omega

private theorem geometry_sum_step (x : V d) (i : Fin d) (s : Int)
    (indices : List (Fin d)) (hn : indices.Nodup) :
    (indices.map fun j => (x j - step x i s j).natAbs).sum =
      if i ∈ indices then s.natAbs else 0 := by
  induction indices with
  | nil => simp
  | cons j js ih =>
      obtain ⟨hj, hjs⟩ := List.nodup_cons.mp hn
      simp only [List.map_cons, List.sum_cons, ih hjs]
      by_cases hij : i = j
      · subst j
        have he : x i - (x i + s) = -s := by omega
        simp [step, he, hj]
      · simp [step, hij]

theorem geometry_dist_step (a x : V d) (i : Fin d) (s : Int) :
    dist a (step x i s) ≤ dist a x + s.natAbs := by
  have h : dist x (step x i s) = s.natAbs := by
    unfold dist
    rw [geometry_sum_step x i s _ (List.nodup_finRange d)]
    simp [List.mem_finRange]
  rw [← h]
  exact geometry_dist_triangle a x (step x i s)

private theorem geometry_step_cancel (x : V d) (i : Fin d) (s : Int) :
    step (step x i s) i (-s) = x := by
  funext j
  by_cases h : i = j <;> simp [step, h, Int.add_neg_cancel_right]

private theorem geometry_path_trans {f : State d q} {x y z : V d}
    (hxy : Path f x y) (hyz : Path f y z) : Path f x z := by
  induction hyz with
  | start => exact hxy
  | forward i _ hb ih => exact .forward i ih hb
  | back i _ hb ih => exact .back i ih hb

private theorem geometry_path_symm {f : State d q} {x y : V d}
    (h : Path f x y) : Path f y x := by
  induction h with
  | start => exact .start
  | @forward y i _ hb ih =>
      have hcancel : step (step y i 1) i (-1) = y := geometry_step_cancel y i 1
      have hstep : Path f (step y i 1) (step (step y i 1) i (-1)) :=
        .back i .start (by rw [hcancel]; exact hb)
      rw [hcancel] at hstep
      exact geometry_path_trans hstep ih
  | @back y i _ hb ih =>
      have hcancel : step (step y i (-1)) i 1 = y := by
        simpa using geometry_step_cancel y i (-1)
      have hstep : Path f (step y i (-1)) (step (step y i (-1)) i 1) :=
        .forward i .start hb
      rw [hcancel] at hstep
      exact geometry_path_trans hstep ih

private theorem geometry_path_hit {f : State d q} {x y : V d}
    (h : Path f x y) {r : Nat} (hr : r ≤ dist x y) :
    ∃ z, dist x z = r ∧ Path f x z := by
  have advance {a b : V d} (hxb : Path f x b)
      (hstep : dist x b ≤ dist x a + 1)
      (ih : r ≤ dist x a → ∃ z, dist x z = r ∧ Path f x z)
      (hr : r ≤ dist x b) : ∃ z, dist x z = r ∧ Path f x z := by
    by_cases ha : r ≤ dist x a
    · exact ih ha
    · exact ⟨b, by omega, hxb⟩
  induction h with
  | start =>
      have hzero := geometry_dist_self x
      exact ⟨x, by omega, .start⟩
  | @forward y i h hb ih =>
      exact advance (.forward i h hb) (geometry_dist_step x y i 1) ih hr
  | @back y i h hb ih =>
      exact advance (.back i h hb) (geometry_dist_step x y i (-1)) ih hr

theorem split_cross {f : State d q}
    (hc : ∀ {x y : V d}, Path f x y → (f x).1 = (f y).1)
    {x : V d} {k : Nat} (h : Cross x (R d (k + 1)) f) :
    ∃ y, dist x y = 4 * R d k ∧ Cross x (R d k) f ∧ Cross y (R d k) f := by
  obtain ⟨hx, z, hxz, hz⟩ := h
  have hscale : R d (k + 1) = R d k * 8 := by
    simp [R, Nat.pow_succ, Nat.mul_assoc]
  rw [hscale] at hz
  obtain ⟨y, hy, hxy⟩ := geometry_path_hit hxz (r := 4 * R d k) (by omega)
  obtain ⟨u, hu, hxu⟩ := geometry_path_hit hxy (r := R d k) (by omega)
  have hyz := geometry_path_trans (geometry_path_symm hxy) hxz
  have htri := geometry_dist_triangle x y z
  obtain ⟨v, hv, hyv⟩ := geometry_path_hit hyz (r := R d k) (by omega)
  have hyColor : (f y).1.val = 0 := by
    rw [← hc hxy]
    exact hx
  exact ⟨y, hy, ⟨hx, u, hxu, hu⟩, ⟨hyColor, v, hyv, hv⟩⟩

end Potts

import Route
import Geometry

namespace Potts

def AdjOpen {d q : Nat} (f : State d q) (x y : V d) : Prop :=
  (∃ i, y = step x i 1 ∧ (f x).2 i = true) ∨ (∃ i, y = step x i (-1) ∧ (f y).2 i = true)

def Walk {d q : Nat} (f : State d q) : V d → List (V d) → V d → Prop
  | x, [], y => x = y
  | x, z :: zs, y => z = x ∧ ∃ w, AdjOpen f x w ∧ Walk f w zs y

variable {d q : Nat} {f : State d q}

private theorem adjOpen_dist_le (a : V d) {x y : V d} (h : AdjOpen f x y) :
    dist a y ≤ dist a x + 1 := by
  rcases h with ⟨i, rfl, _⟩ | ⟨i, rfl, _⟩
  · simpa using geometry_dist_step a x i 1
  · simpa using geometry_dist_step a x i (-1)

private theorem walk_snoc {x y z : V d} {ws : List (V d)}
    (h : Walk f x ws y) (hstep : AdjOpen f y z) : Walk f x (ws ++ [y]) z := by
  induction ws generalizing x with
  | nil =>
      obtain rfl : x = y := h
      exact ⟨rfl, z, hstep, rfl⟩
  | cons u us ih =>
      obtain ⟨rfl, w, hw, hrest⟩ := h
      exact ⟨rfl, w, hw, ih hrest⟩

private theorem walk_of_path {x y : V d} (h : Path f x y) : ∃ ws, Walk f x ws y := by
  induction h with
  | start => exact ⟨[], rfl⟩
  | forward i _ hb ih =>
      obtain ⟨ws, hw⟩ := ih
      exact ⟨_, walk_snoc hw (.inl ⟨i, rfl, hb⟩)⟩
  | back i _ hb ih =>
      obtain ⟨ws, hw⟩ := ih
      exact ⟨_, walk_snoc hw (.inr ⟨i, rfl, hb⟩)⟩

private theorem walk_dist_le {x y : V d} {ws : List (V d)} (h : Walk f x ws y) :
    dist x y ≤ ws.length := by
  induction ws generalizing x with
  | nil =>
      obtain rfl : x = y := h
      simp [geometry_dist_self]
  | cons u us ih =>
      obtain ⟨hu, w, hw, hrest⟩ := h
      subst u
      have hstep : dist x w ≤ 1 := by
        simpa [geometry_dist_self] using adjOpen_dist_le x hw
      have htail := ih hrest
      have htriangle := geometry_dist_triangle x w y
      simp only [List.length_cons]
      omega

private theorem walk_suffix {x y z : V d} {ws : List (V d)}
    (h : Walk f x ws y) (hz : z ∈ ws ++ [y]) :
    ∃ vs, Walk f z vs y ∧ (vs ++ [y]).Sublist (ws ++ [y]) := by
  induction ws generalizing x with
  | nil =>
      have hzy : z = y := by simpa using hz
      exact ⟨[], hzy, List.Sublist.refl _⟩
  | cons u us ih =>
      obtain ⟨hu, w, hw, hrest⟩ := h
      subst u
      rcases List.mem_cons.mp hz with hzx | hz
      · subst z
        exact ⟨x :: us, ⟨rfl, w, hw, hrest⟩, List.Sublist.refl _⟩
      · obtain ⟨vs, hv, hsub⟩ := ih hrest hz
        exact ⟨vs, hv, hsub.cons _⟩

private theorem walk_simple_hit {a x y : V d} {r : Nat} {ws : List (V d)}
    (h : Walk f x ws y) (hx : dist a x ≤ r) (hy : dist a y = r) :
    ∃ vs z, Walk f x vs z ∧ (vs ++ [z]).Nodup ∧ dist a z = r ∧
      (∀ u ∈ vs ++ [z], dist a u ≤ r) := by
  classical
  induction ws generalizing x with
  | nil =>
      have hxy : x = y := h
      subst x
      exact ⟨[], y, rfl, by simp, hy, by simpa⟩
  | cons u us ih =>
      by_cases hxr : dist a x = r
      · exact ⟨[], x, rfl, by simp, hxr, by simpa⟩
      obtain ⟨hu, w, hw, hrest⟩ := h
      subst u
      have hwstep := adjOpen_dist_le a hw
      have hwr : dist a w ≤ r := by omega
      obtain ⟨vs, z, hv, hnd, hzr, hbound⟩ := ih hrest hwr
      by_cases hm : x ∈ vs ++ [z]
      · obtain ⟨ts, ht, hsub⟩ := walk_suffix hv hm
        exact ⟨ts, z, ht, hsub.nodup hnd, hzr, fun u hu => hbound u (hsub.subset hu)⟩
      · refine ⟨x :: vs, z, ⟨rfl, w, hw, hv⟩, List.nodup_cons.mpr ⟨hm, hnd⟩, hzr, ?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact hx
        · exact hbound u hu

theorem simpleWalk {d q : Nat} {f : State d q} {x : V d} {r : Nat} (h : Cross x r f) :
    ∃ ws y, Walk f x ws y ∧ (ws ++ [y]).Nodup ∧ dist x y = r ∧
      (∀ z ∈ ws ++ [y], dist x z ≤ r) ∧ r ≤ ws.length := by
  obtain ⟨_, y, hp, hy⟩ := h
  obtain ⟨ws, hw⟩ := walk_of_path hp
  have hx : dist x x ≤ r := by simp [geometry_dist_self]
  obtain ⟨vs, z, hv, hnd, hzr, hbound⟩ := walk_simple_hit hw hx hy
  exact ⟨vs, z, hv, hnd, hzr, hbound, hzr ▸ walk_dist_le hv⟩

end Potts

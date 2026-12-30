/-
Copyright (c) 2026. Released under the Apache 2.0 license.

Gromov's four-point inequality for a graph with thin triangles.
-/
import Rule

namespace DiskGraphs

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A vertex on a geodesic divides its length. -/
theorem on_geodesic (hG : G.Connected) {x y v : V} (p : G.Walk x y) (hp : p.length = G.dist x y)
    (hv : v ∈ p.support) : G.dist x v + G.dist v y = G.dist x y := by
  classical
  have e := congrArg Walk.length (p.take_spec hv)
  rw [Walk.length_append] at e
  have h1 := dist_le (p.takeUntil v hv)
  have h2 := dist_le (p.dropUntil v hv)
  have h3 := hG.dist_triangle (u := x) (v := v) (w := y)
  omega

/-- The point where the third side of a triangle passes from one of the other two sides to the
other is close to the corner between them, up to the Gromov product. -/
theorem near_corner (hG : G.Connected) {δ : ℕ} (h : ThinTriangles G δ) {w x z : V}
    (p : G.Walk x z) (hp : p.length = G.dist x z) :
    ∃ v ∈ p.support, 2 * G.dist w v + G.dist x z ≤ G.dist w x + G.dist w z + 4 * δ + 2 := by
  classical
  obtain ⟨a, ha⟩ := hG.exists_walk_length_eq_dist x w
  obtain ⟨b, hb⟩ := hG.exists_walk_length_eq_dist z w
  let P : ℕ → Prop := fun k => ∃ q ∈ a.support, G.dist (p.getVert k) q ≤ δ
  have P0 : P 0 := ⟨x, a.start_mem_support, by simp⟩
  let k := Nat.findGreatest P p.length
  have kP : P k := Nat.findGreatest_spec (Nat.zero_le _) P0
  have kn : k ≤ p.length := Nat.findGreatest_le _
  obtain ⟨q, hq, dq⟩ := kP
  -- the next vertex, or the end, is close to the other side
  have next : ∃ k', k ≤ k' ∧ k' ≤ k + 1 ∧ k' ≤ p.length ∧ ∃ r ∈ b.support,
      G.dist (p.getVert k') r ≤ δ := by
    rcases kn.eq_or_lt with e | l
    · exact ⟨k, le_rfl, by omega, kn, z, b.start_mem_support, by rw [e]; simp⟩
    · refine ⟨k + 1, by omega, le_rfl, l, ?_⟩
      obtain ⟨r, hr | hr, dr⟩ := h x z w p a b hp ha hb _ (p.getVert_mem_support (k + 1))
      · exact absurd ⟨r, hr, dr⟩ (Nat.findGreatest_is_greatest (Nat.lt_succ_self k) l)
      · exact ⟨r, hr, dr⟩
  obtain ⟨k', k1, k2, k3, r, hr, dr⟩ := next
  have g1 := on_geodesic hG a ha hq
  have g2 := on_geodesic hG b hb hr
  have e1 := on_geodesic hG p hp (p.getVert_mem_support k)
  have e2 := on_geodesic hG p hp (p.getVert_mem_support k')
  have s1 := dist_le (p.take k)
  have s2 := dist_le (p.drop k')
  rw [Walk.take_length] at s1
  rw [Walk.drop_length] at s2
  -- the two vertices are at distance at most one
  have s3 : G.dist (p.getVert k) (p.getVert k') ≤ 1 := by
    rcases (by omega : k' = k ∨ k' = k + 1) with e | e
    · rw [e]; simp
    · rw [e]; exact (dist_eq_one_iff_adj.2 (p.adj_getVert_succ (by omega))).le
  refine ⟨p.getVert k, p.getVert_mem_support k, ?_⟩
  have t1 := hG.dist_triangle (u := p.getVert k) (v := q) (w := w)
  have t2 := hG.dist_triangle (u := x) (v := q) (w := p.getVert k)
  have t3 := hG.dist_triangle (u := p.getVert k') (v := r) (w := w)
  have t4 := hG.dist_triangle (u := z) (v := r) (w := p.getVert k')
  have t5 := hG.dist_triangle (u := p.getVert k) (v := p.getVert k') (w := w)
  have t6 := hG.dist_triangle (u := p.getVert k) (v := p.getVert k') (w := z)
  rw [G.dist_comm (u := q) (v := p.getVert k)] at t2
  rw [G.dist_comm (u := r) (v := p.getVert k')] at t4
  rw [G.dist_comm (u := z) (v := p.getVert k')] at t4
  rw [G.dist_comm (u := w) (v := p.getVert k), G.dist_comm (u := w) (v := x),
    G.dist_comm (u := w) (v := z)]
  omega

/-- **Gromov's four-point inequality** for a graph with `δ`-thin triangles. -/
theorem four_point (hG : G.Connected) {δ : ℕ} (h : ThinTriangles G δ) (w x y z : V) :
    G.dist x z + G.dist y w ≤
      max (G.dist x y + G.dist z w) (G.dist y z + G.dist x w) + 2 * (3 * δ + 1) := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist x z
  obtain ⟨a, ha⟩ := hG.exists_walk_length_eq_dist x y
  obtain ⟨b, hb⟩ := hG.exists_walk_length_eq_dist z y
  obtain ⟨v, hv, dv⟩ := near_corner hG h (w := w) p hp
  obtain ⟨q, hq, dq⟩ := h x z y p a b hp ha hb v hv
  have t0 := hG.dist_triangle (u := w) (v := v) (w := q)
  have ty := hG.dist_triangle (u := w) (v := q) (w := y)
  rw [G.dist_comm (u := y) (v := w), G.dist_comm (u := z) (v := w), G.dist_comm (u := x) (v := w),
    G.dist_comm (u := y) (v := z)]
  rcases hq with hq | hq
  · have g := on_geodesic hG a ha hq
    have tx := hG.dist_triangle (u := w) (v := q) (w := x)
    rw [G.dist_comm (u := q) (v := x)] at tx
    omega
  · have g := on_geodesic hG b hb hq
    have tz := hG.dist_triangle (u := w) (v := q) (w := z)
    rw [G.dist_comm (u := q) (v := z)] at tz
    omega

end DiskGraphs

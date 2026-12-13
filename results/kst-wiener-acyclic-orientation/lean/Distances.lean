import Sums

namespace KST

theorem total_vertices_kind (f : Kind → Nat) :
    total vertices (fun u => f u.1) = total kinds (fun i => size i * f i) := by
  unfold vertices
  rw [total_flatMap]
  apply total_congr
  intro i _
  simp [block, total_map, total_const]

theorem total_pairs_kind (f : Kind → Kind → Nat) :
    (total vertices fun u => total vertices fun v => f u.1 v.1) =
      total kinds (fun i => total kinds (fun j => (size i * size j) * f i j)) := by
  calc
    _ = total vertices (fun u => total kinds (fun j => size j * f u.1 j)) :=
      total_congr _ (fun u _ => total_vertices_kind (f u.1))
    _ = _ := by
      rw [total_vertices_kind (fun i => total kinds (fun j => size j * f i j))]
      simp only [total_mul, Nat.mul_assoc]

theorem walk_snoc {V : Type} {D : Digraph V} {u v w : V} {n : Nat}
    (h : Walk D u v n) (hvw : D v w) : Walk D u w (n + 1) := by
  induction h with
  | nil => exact .cons hvw (.nil w)
  | cons huv _ ih => exact .cons huv (ih hvw)

theorem walk_reverse {V : Type} {D : Digraph V} {u v : V} {n : Nat}
    (h : Walk D u v n) : Walk (reverse D) v u n := by
  induction h with
  | nil => exact .nil _
  | cons huv _ ih => exact walk_snoc ih huv

theorem distance_reverse {V : Type} (D : Digraph V) (u v : V) :
    distance (reverse D) u v = distance D v u := by
  by_cases h : ∃ n, Walk D v u n
  · obtain ⟨n, hn⟩ := h
    have hl := (distance_spec (walk_reverse hn)).1
    have hr := (distance_spec hn).1
    exact Nat.le_antisymm (distance_spec (walk_reverse hr)).2
      (distance_spec (D := D) (walk_reverse hl)).2
  · have h' : ¬ ∃ n, Walk (reverse D) u v n := by
      rintro ⟨n, hn⟩
      exact h ⟨n, walk_reverse hn⟩
    rw [distance_of_unreachable h, distance_of_unreachable h']

theorem wiener_reverse (D : Digraph Vertex) : wiener (reverse D) = wiener D := by
  simp only [wiener, distance_reverse]
  exact total_swap vertices vertices (fun u v => distance D v u)

theorem graph_symm {u v : Vertex} (h : graph u v) : graph v u := h.symm

theorem Orientation.flip {D : Digraph Vertex} (h : Orientation D) :
    Orientation (reverse D) := ⟨fun u v h' => graph_symm (h.edge v u h'),
      fun u v h' => (h.covers u v h').symm, fun u v => h.anti v u⟩

noncomputable def indicator (p : Prop) : Nat :=
  open Classical in if p then 1 else 0

noncomputable def arcCount (D : Digraph Vertex) : Nat :=
  total vertices fun u => total vertices fun v => indicator (D u v)

noncomputable def excessPair (D : Digraph Vertex) (uv : Vertex × Vertex) : Nat :=
  distance D uv.1 uv.2 - indicator (D uv.1 uv.2)

noncomputable def excess (D : Digraph Vertex) : Nat :=
  total vertices fun u => total vertices fun v => excessPair D (u, v)

theorem walk_zero {V : Type} {D : Digraph V} {u v : V}
    (h : Walk D u v 0) : u = v := by
  cases h
  rfl

theorem walk_one {V : Type} {D : Digraph V} {u v : V}
    (h : Walk D u v 1) : D u v := by
  cases h with
  | cons hArc hRest => simpa only [walk_zero hRest] using hArc

theorem distance_arc {D : Digraph Vertex} (hD : Orientation D) {u v : Vertex}
    (h : D u v) : distance D u v = 1 := by
  have hne : u ≠ v := fun e => by subst v; exact hD.anti u u h h
  obtain ⟨hw, hle⟩ := distance_spec (Walk.cons h (.nil v))
  have hz : distance D u v ≠ 0 := fun h => hne (walk_zero (h ▸ hw))
  omega

theorem wiener_eq_count_add_excess {D : Digraph Vertex} (hD : Orientation D) :
    wiener D = arcCount D + excess D := by
  unfold wiener arcCount excess
  rw [← total_add]
  apply total_congr
  intro u _
  rw [← total_add]
  apply total_congr
  intro v _
  by_cases huv : D u v
  · simp [excessPair, indicator, huv, distance_arc hD huv]
  · simp [excessPair, indicator, huv]

theorem arcCount_reverse (D : Digraph Vertex) : arcCount (reverse D) = arcCount D :=
  total_swap vertices vertices (fun u v => indicator (D v u))

theorem twice_arcCount {D : Digraph Vertex} (hD : Orientation D) :
    arcCount D + arcCount D = total vertices (fun u => total vertices
      (fun v => indicator (graph u v))) := by
  conv => lhs; arg 2; rw [← arcCount_reverse D]
  unfold arcCount
  rw [← total_add]
  apply total_congr
  intro u _
  rw [← total_add]
  apply total_congr
  intro v _
  by_cases he : graph u v
  · rcases hD.covers u v he with huv | hvu
    · simp [indicator, reverse, he, huv, hD.anti u v huv]
    · simp [indicator, reverse, he, hvu, hD.anti v u hvu]
  · have h1 : ¬ D u v := fun h => he (hD.edge u v h)
    have h2 : ¬ D v u := fun h => he (graph_symm (hD.edge v u h))
    simp [indicator, reverse, he, h1, h2]

theorem all_arcCount {D E : Digraph Vertex} (hD : Orientation D) (hE : Orientation E) :
    arcCount D = arcCount E := by
  have h := (twice_arcCount hD).trans (twice_arcCount hE).symm
  omega

theorem distance_two_nonedge {D : Digraph Vertex} (hD : Orientation D)
    {u v w : Vertex} (huv : D u v) (hvw : D v w)
    (hne : u ≠ w) (hno : ¬ graph u w) : excessPair D (u, w) = 2 := by
  have hnot : ¬ D u w := fun h => hno (hD.edge u w h)
  have hw : Walk D u w 2 := .cons huv (.cons hvw (.nil w))
  obtain ⟨hmin, hle⟩ := distance_spec hw
  have hEq : distance D u w = 2 := by
    have hz : distance D u w ≠ 0 := fun h => hne (walk_zero (h ▸ hmin))
    have ho : distance D u w ≠ 1 := fun h => hnot (walk_one (h ▸ hmin))
    omega
  simp [excessPair, indicator, hEq, hnot]

def pairs : List (Vertex × Vertex) := vertices.flatMap fun u => vertices.map fun v => (u, v)

theorem mem_pairs (uv : Vertex × Vertex) : uv ∈ pairs :=
  List.mem_flatMap.mpr ⟨uv.1, mem_vertices uv.1,
    List.mem_map.mpr ⟨uv.2, mem_vertices uv.2, rfl⟩⟩

theorem excess_lower (D : Digraph Vertex) (ps : List (Vertex × Vertex)) (hn : ps.Nodup)
    (h : ∀ p ∈ ps, 2 ≤ excessPair D p) : ps.length * 2 ≤ excess D := by
  have hle := total_le_of_subset ps pairs hn (fun {p} _ => mem_pairs p) (excessPair D)
  have heq : total pairs (excessPair D) = excess D := by
    simp [pairs, total_flatMap, total_map, excess]
  exact Nat.le_trans (lower_total ps (excessPair D) 2 h) (heq ▸ hle)

end KST

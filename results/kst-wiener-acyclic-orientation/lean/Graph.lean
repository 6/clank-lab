import Distances

namespace KST

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

def maskList : List Mask :=
  [(false, false, false), (false, false, true), (false, true, false), (false, true, true),
   (true, false, false), (true, false, true), (true, true, false), (true, true, true)]

theorem mem_masks (m : Mask) : m ∈ maskList := by
  rcases m with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> decide

def support (i j : Kind) : Bool :=
  classArc (true, true, true) i j || classArc (true, true, true) j i

private theorem classOrientationCheck :
    ∀ m ∈ maskList, ∀ i j : Kind,
      (support i j = true ↔ classArc m i j = true ∨ classArc m j i = true) ∧
      (classArc m i j = true → classArc m j i = false) := by decide +kernel

theorem graph_iff {u v : Vertex} : graph u v ↔ support u.1 v.1 = true := by
  simp [graph, support, candidate]

theorem candidate_valid (m : Mask) : Orientation (candidate m) := by
  have hc := classOrientationCheck m (mem_masks m)
  refine ⟨fun u v h => graph_iff.mpr ((hc u.1 v.1).1.mpr (Or.inl h)),
    fun u v h => (hc u.1 v.1).1.mp (graph_iff.mp h), ?_⟩
  intro u v h hr
  have hfalse := (hc u.1 v.1).2 h
  change classArc m v.1 u.1 = true at hr
  simp [hfalse] at hr

theorem form_valid (m : Mask) (r : Bool) : Orientation (form m r) := by
  cases r
  · exact candidate_valid m
  · exact (candidate_valid m).flip

def edgeWeight (i j : Kind) : Nat :=
  if classArc (true, true, true) i j then 1 else 0

private theorem edgeWeight_sum :
    total kinds (fun i => total kinds (fun j => (size i * size j) * edgeWeight i j))
      = 8159073 := by decide +kernel

theorem graph_order : vertices.length = 9042 := by decide +kernel

theorem arcCount_eq {D : Digraph Vertex} (hD : Orientation D) : arcCount D = 8159073 := by
  rw [all_arcCount hD (candidate_valid (true, true, true))]
  unfold arcCount
  have hi (u v : Vertex) :
      indicator (candidate (true, true, true) u v) = edgeWeight u.1 v.1 := by
    cases h : classArc (true, true, true) u.1 v.1 <;> simp [indicator, candidate, edgeWeight, h]
  simp only [hi, total_pairs_kind, edgeWeight_sum]

theorem small_excess {D : Digraph Vertex} (hD : Orientation D) (h : wiener D ≤ 8161011) :
    excess D ≤ 1938 := by
  rw [wiener_eq_count_add_excess hD, arcCount_eq hD] at h
  omega

def aKind (j : Fin 8) : Kind := ⟨14 + j.val, by omega⟩

theorem size_aKind (j : Fin 8) : size (aKind j) = 1000 := by
  change (if 14 + j.val < 10 then 1 else if 14 + j.val < 14 then 8 else 1000) = _
  rw [if_neg (by omega), if_neg (by omega)]

def a (j : Fin 8) (i : Fin 1000) : Vertex := ⟨aKind j, i.cast (size_aKind j).symm⟩

def z (i : Fin 1000) : Vertex := ⟨22, i⟩

theorem vertex_ext {u v : Vertex} (hk : u.1 = v.1) (hi : u.2.val = v.2.val) : u = v := by
  rcases u with ⟨k, i⟩
  rcases v with ⟨l, j⟩
  change k = l at hk
  subst l
  exact congrArg (fun x => (⟨k, x⟩ : Vertex)) (Fin.ext hi)

theorem a_kind (j : Fin 8) (i : Fin 1000) : isA (a j i).1 := by
  simp only [a, aKind, isA]
  omega

theorem a_cases (u : Vertex) (h : isA u.1) : ∃ j i, u = a j i := by
  rcases u with ⟨k, i⟩
  have hk : 14 ≤ k.val ∧ k.val < 22 := h
  let j : Fin 8 := ⟨k.val - 14, by omega⟩
  have hj : k = aKind j := Fin.ext (by simp [aKind, j]; omega)
  refine ⟨j, i.cast ?_, vertex_ext hj rfl⟩
  rw [hj, size_aKind]

theorem z_cases (u : Vertex) (h : u.1.val = 22) : ∃ i, u = z i := by
  rcases u with ⟨k, i⟩
  have hk : k = 22 := Fin.ext h
  subst k
  exact ⟨i, rfl⟩

theorem a_injective (j : Fin 8) {i k : Fin 1000} (h : a j i = a j k) : i = k := by
  exact Fin.ext (congrArg (fun v : Vertex => v.2.val) h)

theorem z_injective {i j : Fin 1000} (h : z i = z j) : i = j := by
  cases h
  rfl

private theorem zSupport :
    ∀ i : Kind, support i 22 = decide (14 ≤ i.val ∧ i.val < 22) := by decide +kernel

private theorem aIndependent :
    ∀ i j : Kind, 14 ≤ i.val → i.val < 22 → 14 ≤ j.val → j.val < 22 →
      support i j = false := by decide +kernel

theorem az_edge (a' w : Vertex) (ha : isA a'.1) (hz : w.1.val = 22) : graph a' w := by
  have hk : w.1 = 22 := Fin.ext hz
  apply graph_iff.mpr
  rw [hk, zSupport]
  exact decide_eq_true ha

theorem az_noedge (u w : Vertex) (hu : ¬ isA u.1) (hz : w.1.val = 22) :
    ¬ graph u w := by
  have hk : w.1 = 22 := Fin.ext hz
  rw [graph_iff, hk, zSupport]
  exact fun h => hu (of_decide_eq_true h)

theorem aa_noedge (u v : Vertex) (hu : isA u.1) (hv : isA v.1) : ¬ graph u v := by
  rw [graph_iff, aIndependent _ _ hu.1 hu.2 hv.1 hv.2]
  decide

private theorem attachSpecification :
    ∀ i j : Kind, 14 ≤ i.val → i.val < 22 → j.val < 14 →
      (support i j = true ↔ i.val - 13 ≤ rank j) := by decide +kernel

theorem attach_iff (a' c : Vertex) (ha : isA a'.1) (hc : c.1.val < 14) :
    graph a' c ↔ a'.1.val - 13 ≤ rank c.1 :=
  graph_iff.trans (attachSpecification _ _ ha.1 ha.2 hc)

private theorem classCases :
    ∀ i j : Kind, support i j = true →
      (14 ≤ i.val ∧ i.val < 22 ∧ j.val = 22) ∨
      (14 ≤ j.val ∧ j.val < 22 ∧ i.val = 22) ∨
      (14 ≤ i.val ∧ i.val < 22 ∧ j.val < 14) ∨
      (14 ≤ j.val ∧ j.val < 22 ∧ i.val < 14) ∨
      (i.val < 14 ∧ j.val < 14 ∧ rank i < rank j) ∨
      (i.val < 14 ∧ j.val < 14 ∧ rank j < rank i) ∨
      (i.val < 3 ∧ j.val < 3 ∧ i ≠ j) := by decide +kernel

theorem edge_cases {u v : Vertex} (h : graph u v) :
    (isA u.1 ∧ v.1.val = 22) ∨ (isA v.1 ∧ u.1.val = 22) ∨
    (isA u.1 ∧ v.1.val < 14) ∨ (isA v.1 ∧ u.1.val < 14) ∨
    (u.1.val < 14 ∧ v.1.val < 14 ∧ rank u.1 < rank v.1) ∨
    (u.1.val < 14 ∧ v.1.val < 14 ∧ rank v.1 < rank u.1) ∨
    (u.1.val < 3 ∧ v.1.val < 3 ∧ u.1 ≠ v.1) := by
  simpa only [isA, and_assoc] using classCases _ _ (graph_iff.mp h)

private theorem rank_bound_check : ∀ i : Kind, rank i ≤ 8 := by decide +kernel

theorem rank_bound (u : Vertex) : rank u.1 ≤ 8 := rank_bound_check _

end KST

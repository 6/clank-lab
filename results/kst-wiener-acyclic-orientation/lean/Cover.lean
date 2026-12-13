import Cuts

namespace KST

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

def x : Vertex := ⟨0, ⟨0, by decide⟩⟩
def y : Vertex := ⟨1, ⟨0, by decide⟩⟩
def t : Vertex := ⟨2, ⟨0, by decide⟩⟩

private theorem classForward :
    ∀ m ∈ maskList, ∀ i j : Kind, support i j = true →
      ((isA i ∧ j.val = 22) ∨ (isA i ∧ j.val < 14) ∨
       (i.val < 14 ∧ j.val < 14 ∧ rank i < rank j)) →
      classArc m i j = true := by decide +kernel

private theorem singleton {u : Vertex} (h : u.1.val < 3) : u.2.val = 0 := by
  have hh := u.2.isLt
  have hu : u.1.val < 10 := by omega
  have hs : size u.1 = 1 := by simp [size, hu]
  omega

private theorem triangle_vertices (u : Vertex) (h : u.1.val < 3) :
    u = x ∨ u = y ∨ u = t := by
  have hi := singleton h
  have hd : u.1.val = 0 ∨ u.1.val = 1 ∨ u.1.val = 2 := by omega
  rcases hd with hd | hd | hd
  · exact Or.inl (vertex_ext (Fin.ext hd) hi)
  · exact Or.inr (Or.inl (vertex_ext (Fin.ext hd) hi))
  · exact Or.inr (Or.inr (vertex_ext (Fin.ext hd) hi))

private theorem agree {D E : Digraph Vertex} (hD : Orientation D) (hE : Orientation E)
    {u v : Vertex} (hd : D u v) (he : E u v) :
    (D u v ↔ E u v) ∧ (D v u ↔ E v u) :=
  ⟨⟨fun _ => he, fun _ => hd⟩,
    ⟨fun h => (hD.anti _ _ hd h).elim, fun h => (hE.anti _ _ he h).elim⟩⟩

private theorem agreeReverse {D E : Digraph Vertex} (hD : Orientation D) (hE : Orientation E)
    {u v : Vertex} (hg : graph u v) (hc : D u v ↔ E u v) : D v u ↔ E v u := by
  constructor
  · intro hd
    exact (hE.covers _ _ hg).resolve_left (fun he => hD.anti _ _ (hc.mpr he) hd)
  · intro he
    exact (hD.covers _ _ hg).resolve_left (fun hd => hE.anti _ _ (hc.mp hd) he)

private theorem normalized {D : Digraph Vertex} (hD : Orientation D) (hs : excess D ≤ 1938)
    (haz : AZForward D) : ∃ m, D = candidate m := by
  classical
  let m : Mask := (decide (D x y), decide (D y t), decide (D t x))
  refine ⟨m, ?_⟩
  have hE := candidate_valid m
  have forward {u v : Vertex} (hg : graph u v)
      (h : (isA u.1 ∧ v.1.val = 22) ∨ (isA u.1 ∧ v.1.val < 14) ∨
        (u.1.val < 14 ∧ v.1.val < 14 ∧ rank u.1 < rank v.1)) : candidate m u v :=
    classForward _ (mem_masks m) _ _ (graph_iff.mp hg) h
  have az {u v : Vertex} (hu : isA u.1) (hv : v.1.val = 22) : D u v := by
    obtain ⟨j,i,rfl⟩ := a_cases u hu
    obtain ⟨k,rfl⟩ := z_cases v hv
    exact haz j i k
  have xy : D x y ↔ candidate m x y := by
    change D x y ↔ decide (D x y) = true
    simp
  have yt : D y t ↔ candidate m y t := by
    change D y t ↔ decide (D y t) = true
    simp
  have tx : D t x ↔ candidate m t x := by
    change D t x ↔ decide (D t x) = true
    simp
  funext u v
  apply propext
  by_cases hg : graph u v
  · rcases edge_cases hg with ⟨ha,hz⟩ | ⟨ha,hz⟩ | ⟨ha,hc⟩ | ⟨ha,hc⟩ |
        ⟨hu,hv,hr⟩ | ⟨hu,hv,hr⟩ | ⟨hu,hv,hn⟩
    · exact (agree hD hE (az ha hz) (forward hg (Or.inl ⟨ha,hz⟩))).1
    · exact (agree hD hE (az ha hz) (forward (graph_symm hg) (Or.inl ⟨ha,hz⟩))).2
    · exact (agree hD hE (attach_forward hD hs haz ha hc hg)
        (forward hg (Or.inr (Or.inl ⟨ha,hc⟩)))).1
    · exact (agree hD hE (attach_forward hD hs haz ha hc (graph_symm hg))
        (forward (graph_symm hg) (Or.inr (Or.inl ⟨ha,hc⟩)))).2
    · exact (agree hD hE (core_up hD hs haz hu hv hr hg)
        (forward hg (Or.inr (Or.inr ⟨hu,hv,hr⟩)))).1
    · exact (agree hD hE (core_up hD hs haz hv hu hr (graph_symm hg))
        (forward (graph_symm hg) (Or.inr (Or.inr ⟨hv,hu,hr⟩)))).2
    · rcases triangle_vertices u hu with rfl | rfl | rfl <;>
        rcases triangle_vertices v hv with rfl | rfl | rfl
      · exact (hn rfl).elim
      · exact xy
      · exact agreeReverse hD hE (graph_symm hg) tx
      · exact agreeReverse hD hE (graph_symm hg) xy
      · exact (hn rfl).elim
      · exact yt
      · exact tx
      · exact agreeReverse hD hE (graph_symm hg) yt
      · exact (hn rfl).elim
  · exact ⟨fun h => (hg (hD.edge _ _ h)).elim, fun h => (hg (hE.edge _ _ h)).elim⟩

theorem cover (D : Digraph Vertex) (hD : Orientation D) (hW : wiener D ≤ 8161011) :
    ∃ m r, D = form m r := by
  have hs := small_excess hD hW
  obtain h | h := az_uniform hD hs
  · obtain ⟨m, hm⟩ := normalized hD hs h
    exact ⟨m, false, hm⟩
  · have hw : wiener (reverse D) ≤ 8161011 :=
      Nat.le_trans (Nat.le_of_eq (wiener_reverse D)) hW
    have hr := small_excess hD.flip hw
    obtain ⟨m, hm⟩ := normalized hD.flip hr h
    exact ⟨m, true, congrArg reverse hm⟩

end KST

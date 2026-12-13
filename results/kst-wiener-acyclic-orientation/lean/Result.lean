import Cover
import Values

namespace KST

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

private def triangleIndegree (m : Mask) (k : Kind) : Nat :=
  total ([0, 1, 2] : List Kind) (fun i => if triangle m i k then 1 else 0)

private def topologicalRank (m : Mask) (k : Kind) : Nat :=
  4 * level k + triangleIndegree m k

private theorem rankCheck :
    ∀ m ∈ maskList, cycles m = false → ∀ i j : Kind,
      classArc m i j = true → topologicalRank m i < topologicalRank m j := by decide +kernel

private theorem walk_rises {m : Mask} (hc : cycles m = false) {u v : Vertex} {n : Nat}
    (hw : Walk (candidate m) u v n) :
    topologicalRank m u.1 + n ≤ topologicalRank m v.1 := by
  induction hw with
  | nil => omega
  | cons he _ ih =>
    have hstep := rankCheck m (mem_masks m) hc _ _ he
    omega

private theorem acyclicCase (m : Mask) (r : Bool) (hc : cycles m = false) :
    acyclic (form m r) := by
  have ha : acyclic (candidate m) := by
    intro u n hn hw
    have hr := walk_rises hc hw
    omega
  cases r
  · exact ha
  · intro u n hn hw
    exact ha u n hn (walk_reverse hw)

private theorem cycleBits (m : Mask) (hc : cycles m = true) :
    m = (true,true,true) ∨ m = (false,false,false) := by
  rcases m with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> simp_all [cycles]

private theorem triangleCase (m : Mask) (r : Bool) (hc : cycles m = true) :
    hasTriangle (form m r) := by
  obtain rfl | rfl := cycleBits m hc
  · cases r
    · exact ⟨x,y,t,by decide,by decide,by decide,rfl,rfl,rfl⟩
    · exact ⟨x,t,y,by decide,by decide,by decide,rfl,rfl,rfl⟩
  · cases r
    · exact ⟨x,t,y,by decide,by decide,by decide,rfl,rfl,rfl⟩
    · exact ⟨x,y,t,by decide,by decide,by decide,rfl,rfl,rfl⟩

theorem exact_minima : Claim :=
  main_of_inputs ⟨cover, form_valid, values, triangleCase, acyclicCase⟩

private theorem pathToFirstBlock :
    ∀ i : Kind, support i 14 = true ∨
      (support i 22 = true ∧ support 22 14 = true) ∨
      (support i 3 = true ∧ support 3 14 = true) := by decide +kernel

theorem graph_connected (u v : Vertex) : ∃ n, Walk graph u v n := by
  have toAnchor (w : Vertex) : ∃ n, Walk graph w (a 0 0) n := by
    obtain h | ⟨h1,h2⟩ | ⟨h1,h2⟩ := pathToFirstBlock w.1
    · exact ⟨1, .cons (graph_iff.mpr h) (.nil _)⟩
    · have hza : graph (z 0) (a 0 0) := graph_iff.mpr h2
      exact ⟨2, .cons (graph_iff.mpr h1) (.cons hza (.nil _))⟩
    · let p : Vertex := ⟨3, ⟨0, by decide⟩⟩
      have hpa : graph p (a 0 0) := graph_iff.mpr h2
      exact ⟨2, .cons (graph_iff.mpr h1) (.cons hpa (.nil _))⟩
  have reverseWalk (w w' : Vertex) (n : Nat) (h : Walk graph w w' n) : Walk graph w' w n := by
    have hr : reverse graph = graph := by
      funext a b
      exact propext ⟨graph_symm, graph_symm⟩
    exact hr ▸ walk_reverse h
  have append {s t : Vertex} {n : Nat} (h : Walk graph s t n) :
      (∃ k, Walk graph t v k) → ∃ k, Walk graph s v k := by
    induction h with
    | nil => exact id
    | cons he _ ih =>
      intro ht
      obtain ⟨k, hk⟩ := ih ht
      exact ⟨k + 1, .cons he hk⟩
  obtain ⟨n, hu⟩ := toAnchor u
  obtain ⟨k, hv⟩ := toAnchor v
  exact append hu ⟨k, reverseWalk _ _ _ hv⟩

-- The minimizing orientation requested by Conjecture 11 does not exist on this graph.
theorem counterexample :
    ¬ ∃ D, Orientation D ∧ acyclic D ∧ ∀ E, Orientation E → wiener D ≤ wiener E := by
  rintro ⟨D,hD,ha,hmin⟩
  obtain ⟨⟨E,hE,hw⟩,_,hall⟩ := exact_minima
  have hlu := hmin E hE
  have hac := (hall D hD).2.2 ha
  omega

#print axioms KST.cover
#print axioms KST.exact_minima
#print axioms KST.counterexample
#print axioms KST.graph_connected
#print axioms KST.graph_ne
#print axioms KST.graph_order
#print axioms KST.arcCount_eq

end KST

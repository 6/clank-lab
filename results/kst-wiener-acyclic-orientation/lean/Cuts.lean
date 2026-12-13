import Graph

namespace KST

theorem graph_ne {u v : Vertex} (h : graph u v) : u ≠ v := by
  rintro rfl
  obtain h | h := h
  all_goals exact (candidate_valid (true,true,true)).anti u u h h

private theorem mixed_impossible {D : Digraph Vertex} (hD : Orientation D)
    (hs : excess D ≤ 1938) {center left right : Vertex}
    (hl : D left center) (hr : D center right) (l : List Vertex)
    (hn : l.Nodup) (hlen : l.length = 1000)
    (hedge : ∀ w ∈ l, graph center w)
    (hno : ∀ w ∈ l, ¬ graph left w ∧ ¬ graph w right) : False := by
  classical
  let s := l.erase left
  let f (w : Vertex) : Vertex × Vertex := if D center w then (left,w) else (w,right)
  have hm {w} (h : w ∈ s) : w ∈ l := List.mem_of_mem_erase h
  have hne {w} (h : w ∈ s) : w ≠ left := by
    rintro rfl
    exact hn.not_mem_erase h
  have hnodup : (s.map f).Nodup := by
    apply List.pairwise_map.mpr
    apply (hn.sublist List.erase_sublist).imp_of_mem
    intro u v hu hv huv he
    change f u = f v at he
    by_cases hU : D center u <;> by_cases hV : D center v
    · exact huv (congrArg Prod.snd (by simpa [f,hU,hV] using he : (left,u) = (left,v)))
    · exact hne hv (congrArg Prod.fst (by simpa [f,hU,hV] using he : (left,u) = (v,right))).symm
    · exact hne hu (congrArg Prod.fst (by simpa [f,hU,hV] using he : (u,right) = (left,v)))
    · exact huv (congrArg Prod.fst (by simpa [f,hU,hV] using he : (u,right) = (v,right)))
  have hcontrib : ∀ p ∈ s.map f, 2 ≤ excessPair D p := by
    intro p hp
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
    obtain ⟨hL, hR⟩ := hno w (hm hw)
    by_cases hF : D center w
    · simp [f,hF, distance_two_nonedge hD hl hF (Ne.symm (hne hw)) hL]
    · have hB := (hD.covers center w (hedge w (hm hw))).resolve_left hF
      have hwR : w ≠ right := fun e => hF (e ▸ hr)
      simp [f,hF, distance_two_nonedge hD hB hr hwR hR]
  have hbig := excess_lower D (s.map f) hnodup hcontrib
  have hlen' := List.le_length_erase (a := left) (l := l)
  simp only [List.length_map] at hbig
  change l.length - 1 ≤ s.length at hlen'
  omega

private theorem mapped_nodup {V : Type} (f : Fin 1000 → V)
    (hf : ∀ i j, f i = f j → i = j) : ((List.finRange 1000).map f).Nodup := by
  apply List.pairwise_map.mpr
  exact (List.nodup_finRange 1000).imp (fun h he => h (hf _ _ he))

private theorem z_not_a (i : Fin 1000) : ¬ isA (z i).1 := by
  change ¬ (14 ≤ 22 ∧ 22 < 22)
  decide

private theorem rowForward {D : Digraph Vertex} (hD : Orientation D) (hs : excess D ≤ 1938)
    {j i k} (h : D (a j i) (z k)) (k' : Fin 1000) : D (a j i) (z k') := by
  have ha := a_kind j i
  obtain h' | h' := hD.covers _ _ (az_edge (a j i) (z k') ha rfl)
  · exact h'
  exfalso
  refine mixed_impossible hD hs h' h ((List.finRange 1000).map z)
    (mapped_nodup z (fun _ _ => z_injective)) (by simp) ?_ ?_
  · intro w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    exact az_edge _ _ ha rfl
  · intro w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    exact ⟨az_noedge _ _ (z_not_a k') rfl, az_noedge _ _ (z_not_a i) rfl⟩

private theorem colForward {D : Digraph Vertex} (hD : Orientation D) (hs : excess D ≤ 1938)
    {j i k} (h : D (a j i) (z k)) (j' : Fin 8) (i' : Fin 1000) : D (a j' i') (z k) := by
  obtain h' | h' := hD.covers _ _ (az_edge (a j' i') (z k) (a_kind j' i') rfl)
  · exact h'
  exfalso
  refine mixed_impossible hD hs h h' ((List.finRange 1000).map (a j))
    (mapped_nodup (a j) (fun _ _ => a_injective j)) (by simp) ?_ ?_
  · intro w hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
    exact graph_symm (az_edge _ _ (a_kind j i) rfl)
  · intro w hw
    obtain ⟨l, _, rfl⟩ := List.mem_map.mp hw
    exact ⟨aa_noedge _ _ (a_kind j i) (a_kind j l), aa_noedge _ _ (a_kind j l) (a_kind j' i')⟩

def AZForward (D : Digraph Vertex) : Prop := ∀ j i k, D (a j i) (z k)

theorem az_uniform {D : Digraph Vertex} (hD : Orientation D) (hs : excess D ≤ 1938) :
    AZForward D ∨ AZForward (reverse D) := by
  obtain h | h := hD.covers _ _ (az_edge (a 0 0) (z 0) (a_kind 0 0) rfl)
  · exact Or.inl fun j i k => colForward hD hs (rowForward hD hs h k) j i
  right
  intro j i k
  obtain hf | hb := hD.covers _ _ (az_edge (a j i) (z k) (a_kind j i) rfl)
  · exact (hD.anti _ _ h (colForward hD hs (rowForward hD hs hf 0) 0 0)).elim
  · exact hb

private theorem many {D : Digraph Vertex} (hs : excess D ≤ 1938)
    (f : Fin 1000 → Vertex × Vertex) (hf : ∀ i j, f i = f j → i = j)
    (h : ∀ i, excessPair D (f i) = 2) : False := by
  have hbig := excess_lower D ((List.finRange 1000).map f) (mapped_nodup f hf) (by
    intro p hp
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    exact Nat.le_of_eq (h i).symm)
  simp at hbig
  omega

theorem attach_forward {D : Digraph Vertex} (hD : Orientation D) (hs : excess D ≤ 1938)
    (haz : AZForward D) {a' c : Vertex} (ha : isA a'.1) (hc : c.1.val < 14)
    (he : graph a' c) : D a' c := by
  obtain hf | hb := hD.covers _ _ he
  · exact hf
  obtain ⟨j,i,rfl⟩ := a_cases a' ha
  have hnoA : ¬ isA c.1 := fun h => by omega
  exact (many hs (fun k => (c,z k))
    (fun _ _ h => z_injective (congrArg Prod.snd h)) (fun k =>
      distance_two_nonedge hD hb (haz j i k)
        (fun h => by have := congrArg (fun v : Vertex => v.1.val) h; change c.1.val = 22 at this; omega)
        (az_noedge _ _ hnoA rfl))).elim

theorem core_up {D : Digraph Vertex} (hD : Orientation D) (hs : excess D ≤ 1938)
    (haz : AZForward D) {u v : Vertex} (hu : u.1.val < 14) (hv : v.1.val < 14)
    (hr : rank u.1 < rank v.1) (he : graph u v) : D u v := by
  obtain hf | hb := hD.covers _ _ he
  · exact hf
  have hrank := rank_bound v
  let j : Fin 8 := ⟨rank v.1 - 1, by omega⟩
  have hval (k : Fin 1000) : (a j k).1.val = 14 + (rank v.1 - 1) := rfl
  exact (many hs (fun k => (a j k,u))
    (fun _ _ h => a_injective j (congrArg Prod.fst h)) (fun k => by
      have ha := a_kind j k
      have hE := (attach_iff (a j k) v ha hv).mpr (by rw [hval]; omega)
      have hN : ¬ graph (a j k) u := fun e => by
        have hh := (attach_iff (a j k) u ha hu).mp e
        rw [hval] at hh
        omega
      exact distance_two_nonedge hD (attach_forward hD hs haz ha hv hE) hb
        (fun h => by have hh := congrArg (fun w : Vertex => w.1.val) h; rw [hval] at hh; omega) hN)).elim

end KST

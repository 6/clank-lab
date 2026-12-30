/- Replace each edge by a block. Distinct source edges retain their circular order. -/
import Circle
namespace Spokes

def Valid (n : ℕ) (e : Edge) := 1 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ n

theorem Cyclic.mem {n w} (c : Cyclic n w) (e : Edge) : e ∈ w ↔ Valid n e := c.2.1 _ _

theorem expand_nd {w : Events} (nd : w.Nodup) (f : Edge → Events) (decode : Edge → Edge)
    (local_nd : ∀ e ∈ w, (f e).Nodup) (each : ∀ e ∈ w, ∀ d ∈ f e, decode d = e) :
    (w.flatMap f).Nodup := by
  induction w with
  | nil => simp
  | cons e w ih =>
    obtain ⟨ne,tail⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨local_nd _ (by simp),ih tail (fun a ha => local_nd a (List.mem_cons_of_mem _ ha))
      (fun a ha => each a (List.mem_cons_of_mem _ ha)),?_⟩
    intro a ha b hb eq
    subst b
    obtain ⟨t,ht,mem⟩ := List.mem_flatMap.mp hb
    have et := (each _ (by simp : e ∈ e::w) a ha).symm.trans
      (each _ (List.mem_cons_of_mem _ ht) a mem)
    exact ne (et.symm ▸ ht)

theorem prepend_lt {l w : Events} {a b} (nd : (l ++ w).Nodup) (ma : a ∈ w) (mb : b ∈ w)
    (h : w.idxOf a < w.idxOf b) : (l ++ w).idxOf a < (l ++ w).idxOf b := by
  rw [List.idxOf_append_of_notMem (show a ∉ l from fun x => nd_ne nd x ma rfl),
      List.idxOf_append_of_notMem (show b ∉ l from fun x => nd_ne nd x mb rfl)]
  omega

theorem expand_lt {w : Events} {a b x y : Edge} {f : Edge → Events}
    (nd : (w.flatMap f).Nodup) (ma : a ∈ w) (mb : b ∈ w)
    (h : w.idxOf a < w.idxOf b) (hx : x ∈ f a) (hy : y ∈ f b) :
    (w.flatMap f).idxOf x < (w.flatMap f).idxOf y := by
  induction w with
  | nil => contradiction
  | cons e w ih =>
    rw [List.flatMap_cons] at nd ⊢
    have eb : e ≠ b := by
      intro eq
      subst e
      simp at h
    have bw := (List.mem_cons.mp mb).resolve_left (Ne.symm eb)
    have yw := List.mem_flatMap.mpr ⟨b,bw,hy⟩
    by_cases ea : e = a
    · subst e
      exact before nd hx yw
    have aw := (List.mem_cons.mp ma).resolve_left (Ne.symm ea)
    rw [List.idxOf_cons_ne w ea, List.idxOf_cons_ne w eb] at h
    exact prepend_lt nd (List.mem_flatMap.mpr ⟨a,aw,hx⟩) yw
      (ih (List.nodup_append.mp nd).2.1 aw bw (Nat.lt_of_succ_lt_succ h))

theorem expand_cw {w : Events} {a b c x y z : Edge} {f : Edge → Events}
    (nd : (w.flatMap f).Nodup) (ma : a ∈ w) (mb : b ∈ w) (mc : c ∈ w)
    (t : Cw w a b c) (hx : x ∈ f a) (hy : y ∈ f b) (hz : z ∈ f c) :
    Cw (w.flatMap f) x y z := by
  rcases t with ⟨u,v⟩|⟨u,v⟩|⟨u,v⟩
  · exact Or.inl ⟨expand_lt nd ma mb u hx hy,expand_lt nd mb mc v hy hz⟩
  · exact Or.inr (Or.inl ⟨expand_lt nd mb mc u hy hz,expand_lt nd mc ma v hz hx⟩)
  · exact Or.inr (Or.inr ⟨expand_lt nd mc ma u hz hx,expand_lt nd ma mb v hx hy⟩)

theorem Cyclic.expand_tri {n w i j k} (cw : Cyclic n w) {f : Edge → Events}
    (nd : (w.flatMap f).Nodup) (lo : 1 ≤ i) (ij : i < j) (jk : j < k) (hi : k ≤ n)
    {x y z : Edge} (hx : x ∈ f (i,j)) (hy : y ∈ f (j,k)) (hz : z ∈ f (i,k)) :
    Cw (w.flatMap f) x y z :=
  expand_cw nd ((cw.2.1 i j).mpr ⟨lo,ij,by omega⟩) ((cw.2.1 j k).mpr ⟨by omega,jk,hi⟩)
    ((cw.2.1 i k).mpr ⟨lo,by omega,hi⟩) (cw.tri lo ij jk hi) hx hy hz

theorem expand_edges {n w m} (cw : Cyclic n w) (f : Edge → Events) (decode : Edge → Edge)
    (local_nd : ∀ e, Valid n e → (f e).Nodup)
    (each : ∀ e, Valid n e → ∀ d ∈ f e, Valid m d ∧ decode d = e)
    (cover : ∀ d, Valid m d → Valid n (decode d) ∧ d ∈ f (decode d)) :
    (w.flatMap f).Nodup ∧ (∀ i j, (i,j) ∈ w.flatMap f ↔ 1 ≤ i ∧ i < j ∧ j ≤ m) := by
  constructor
  · exact expand_nd cw.1 f decode (fun e h => local_nd e ((cw.mem _).mp h))
      (fun e h d hd => (each e ((cw.mem _).mp h) d hd).2)
  · intro i j
    constructor
    · intro h
      obtain ⟨e,he,mem⟩ := List.mem_flatMap.mp h
      exact (each e ((cw.mem _).mp he) _ mem).1
    · intro h
      obtain ⟨v,r⟩ := cover (i,j) h
      exact List.mem_flatMap.mpr ⟨_, (cw.mem _).mpr v,r⟩

end Spokes

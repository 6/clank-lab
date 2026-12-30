/- Copy vertex 1 as the last hub. Each edge 1j is followed immediately by the new spoke jp. -/
import EndEdge
namespace Spokes

def extra (m : ℕ) (e : Edge) : Events :=
  e :: (if e.1 = 1 then [(e.2,m+1)] else [])

theorem kept (m : ℕ) (e : Edge) : e ∈ extra m e := List.mem_cons_self ..
theorem added (m j : ℕ) : (j,m+1) ∈ extra m (1,j) := by simp [extra]

theorem extra_mem {m w i j} (_cy : Cyclic m w) :
    (i,j) ∈ w.flatMap (extra m) ↔ (i,j) ∈ w ∨ j = m+1 ∧ (1,i) ∈ w := by
  constructor
  · intro h
    obtain ⟨⟨a,b⟩,mem,e⟩ := List.mem_flatMap.mp h
    rw [extra] at e
    rcases List.mem_cons.mp e with he|he
    · exact Or.inl (he.symm ▸ mem)
    · dsimp only at he
      split at he
      next ha =>
        subst a
        have t := List.mem_singleton.mp he
        cases t
        exact Or.inr ⟨rfl,mem⟩
      · contradiction
  · rintro (mem|⟨rfl,mem⟩)
    · exact List.mem_flatMap.mpr ⟨_,mem,kept _ _⟩
    · exact List.mem_flatMap.mpr ⟨_,mem,added _ _⟩

theorem extra_nd {m w} (cy : Cyclic m w) : (w.flatMap (extra m)).Nodup := by
  apply expand_nd cy.1 _ (fun d => if d.2 = m+1 then (1,d.1) else d)
  · rintro ⟨a,b⟩ mem
    have h : 1 ≤ a ∧ a < b ∧ b ≤ m := cy.labels _ mem
    simp only [extra]
    split <;> simp; omega
  · rintro ⟨a,b⟩ mem d md
    have h : 1 ≤ a ∧ a < b ∧ b ≤ m := cy.labels _ mem
    rcases List.mem_cons.mp md with rfl|t
    · exact ite_eq_right (by dsimp; omega)
    · dsimp only at t
      split at t
      next ha =>
        obtain rfl := List.mem_singleton.mp t
        simp [ha]
      · contradiction

theorem prepend_cw {w : Events} {a b c e : Edge} (nd : (e::w).Nodup)
    (ma : a ∈ w) (mb : b ∈ w) (mc : c ∈ w) (t : Cw w a b c) : Cw (e::w) a b c := by
  have no := (List.nodup_cons.mp nd).1
  have ne : ∀ d ∈ w, e ≠ d := fun d hd eq => no (eq.symm ▸ hd)
  unfold Cw Around at *
  rw [List.idxOf_cons_ne w (ne _ ma),List.idxOf_cons_ne w (ne _ mb),
    List.idxOf_cons_ne w (ne _ mc)]
  omega

theorem Cyclic.copy {m w} (cy : Cyclic m w) (hm : 1 ≤ m) :
    Cyclic (m+1) ((1,m+1)::w.flatMap (extra m)) := by
  have nd := extra_nd cy
  have all_nd : ((1,m+1)::w.flatMap (extra m)).Nodup := by
    rw [List.nodup_cons, extra_mem cy,cy.2.1,cy.2.1]
    exact ⟨by omega,nd⟩
  refine ⟨all_nd,?_,?_⟩
  · intro i j
    rw [List.mem_cons, Prod.mk.injEq, extra_mem cy, cy.2.1, cy.2.1]
    constructor <;> intro q <;> omega
  intro i j k lo ij jk hi
  by_cases h : k = m+1
  · subst k
    by_cases h1 : i = 1
    · subst i
      obtain ⟨l,r,rfl⟩ := List.append_of_mem ((cy.2.1 1 j).mpr ⟨le_rfl,ij,by omega⟩)
      have ab := precedes all_nd ((1,m+1)::(l.flatMap (extra m) ++ [(1,j)]))
        ((j,m+1)::r.flatMap (extra m)) (by simp [extra])
        (a := (1,j)) (b := (j,m+1)) (by simp) (by simp)
      have ca := precedes all_nd [(1,m+1)] _ rfl
        (a := (1,m+1)) (b := (1,j)) (by simp) (by simp [extra])
      exact Or.inr (Or.inr ⟨ca,ab⟩)
    · have z : 1 < i := by omega
      have t := cy.expand_tri nd le_rfl z ij (by omega)
        (added _ _) (kept _ _) (added _ _)
      exact prepend_cw all_nd ((extra_mem cy).mpr (Or.inl ((cy.2.1 _ _).mpr ⟨lo,ij,by omega⟩)))
        ((extra_mem cy).mpr (Or.inr ⟨rfl,(cy.2.1 _ _).mpr ⟨le_rfl,by omega,by omega⟩⟩))
        ((extra_mem cy).mpr (Or.inr ⟨rfl,(cy.2.1 _ _).mpr ⟨le_rfl,z,by omega⟩⟩)) t.cycle
  · have t := cy.expand_tri nd lo ij jk (by omega) (kept _ _) (kept _ _) (kept _ _)
    apply prepend_cw all_nd _ _ _ t <;> rw [extra_mem cy,cy.2.1] <;> exact Or.inl (by omega)

theorem extra_core {m w} (lab : Labels m w) : core m (w.flatMap (extra m)) = w := by
  induction w with
  | nil => rfl
  | cons e w ih =>
    obtain ⟨a,b⟩ := e
    rw [List.flatMap_cons, core_append, ih lab.cons.2.2, extra, core_cons,
      ite_eq_left lab.cons.2.1.2]
    split
    · rw [core_cons, ite_eq_right (by omega : ¬m+1 ≤ m), core_nil]; rfl
    · rfl

theorem copyFirst {m s} (fr : Frame m 1 m s) (eq : core m s = s) :
    ∃ r, Cyclic m (s ++ r) ∧ Ends m 1 r := by
  obtain ⟨r,cy⟩ := internal fr eq
  have cp := cy.copy fr.2.1
  rw [List.flatMap_append] at cp
  have rot : Cyclic (m+1) (r.flatMap (extra m) ++ [(1,m+1)] ++ s.flatMap (extra m)) := by
    rw [List.append_assoc]
    apply Cyclic.rot
    simpa using cp
  refine ⟨r,cy,r.flatMap (extra m), s.flatMap (extra m),rot,?_,
    extra_core (cy.labels.sub fun e he => List.mem_append_right _ he)⟩
  intro mem
  have a := List.mem_flatMap.mpr ⟨_,end_edge fr,added m m⟩
  exact nd_ne (l := (1,m+1)::s.flatMap (extra m)) (r := r.flatMap (extra m))
    cp.1 (List.mem_cons_of_mem _ a) mem rfl

#print axioms copyFirst

end Spokes

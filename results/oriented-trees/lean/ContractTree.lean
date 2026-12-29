import Contraction

/-! Connected contraction fibers preserve the rooted tree interface and
the bound on leaves. The retained edges have unique lifts. -/
namespace Triad.Tree
variable {V H : Type} {E : V → V → Prop} {F : H → H → Prop} {q : V → H}
  {r x y a b : V} {i j : Nat} {u v : H}

inductive Flat (E : V → V → Prop) (q : V → H) (x : V) : V → Prop
  | self : Flat E q x x
  | step {a b : V} : Flat E q x a → E a b → q a = q b → Flat E q x b

structure Contract (E : V → V → Prop) (F : H → H → Prop) (q : V → H) : Prop where
  onto : ∀ u, ∃ x, q x = u
  connected : ∀ {x y}, q x = q y → Flat E q x y
  image : ∀ {u v}, F u v ↔ u ≠ v ∧ ∃ x y, E x y ∧ q x = u ∧ q y = v

namespace Root
variable {R : Root E r}

/-- Count retained edges and remember the first vertex of the current
fiber along the path from the root. -/
inductive Entry (R : Root E r) (q : V → H) : V → Nat → V → Prop
  | base : Entry R q r 0 r
  | same {x y : V} {i : Nat} {a : V} : Entry R q x i a → R.Child x y → q x = q y → Entry R q y i a
  | cross {x y : V} {i : Nat} {a : V} : Entry R q x i a → R.Child x y → q x ≠ q y → Entry R q y (i+1) y

namespace Entry

theorem total (R : Root E r) (q : V → H) (x) : ∃ i a, R.Entry q x i a := by
  induction R.all x with
  | self => exact ⟨0,r,.base⟩
  | @step x y _ e ih =>
    obtain ⟨i,a,h⟩ := ih
    by_cases f : q x = q y
    · exact ⟨_,_,.same h e f⟩
    · exact ⟨_,_,.cross h e f⟩

theorem bounded (h : R.Entry q x i a) : i ≤ R.depth x := by
  induction h with
  | base => exact Nat.zero_le _
  | same _ e _ ih => have := e.2; omega
  | cross _ e _ ih => have := e.2; omega

theorem atRoot (h : R.Entry q r i a) : i = 0 ∧ a = r := by
  cases h with
  | base => exact ⟨rfl,rfl⟩
  | same _ e _ | cross _ e _ => have := R.zero; have := e.2; omega

theorem unique (h : R.Entry q x i a) (g : R.Entry q x j b) : i = j ∧ a = b := by
  induction h generalizing j b with
  | base => exact ⟨g.atRoot.1.symm,g.atRoot.2.symm⟩
  | same _ e f ih =>
    cases g with
    | base => have := R.zero; have := e.2; omega
    | same p w _ => exact ih ((w.parent e) ▸ p)
    | cross _ w k => exact (k ((e.parent w) ▸ f)).elim
  | cross _ e f ih =>
    cases g with
    | base => have := R.zero; have := e.2; omega
    | same _ w k => exact (f ((w.parent e) ▸ k)).elim
    | cross p w _ => exact ⟨congrArg Nat.succ (ih ((w.parent e) ▸ p)).1,rfl⟩

theorem flat (h : R.Entry q x i a) (p : Flat E q x y) : R.Entry q y i a := by
  induction p with
  | self => exact h
  | @step u v _ e f ih =>
    rcases R.direction e with w|w
    · exact .same ih w f
    · obtain ⟨j,b,g⟩ := total R q v
      obtain ⟨rfl,rfl⟩ := ih.unique (.same g w f.symm)
      exact g

theorem source (h : R.Entry q x i a) :
    q x = q r ∨ ∃ b j c, R.Entry q b j c ∧ R.Child b a ∧ q a = q x ∧ q b ≠ q a ∧ i = j+1 := by
  induction h with
  | base => exact .inl rfl
  | same _ _ f ih =>
    rcases ih with e | ⟨b,j,c,g,w,z,k,t⟩
    · exact .inl (f.symm.trans e)
    · exact .inr ⟨b,j,c,g,w,z.trans f,k,t⟩
  | cross h e k _ => exact .inr ⟨_,_,_,h,e,rfl,k,rfl⟩

end Entry
end Root

namespace Contract
variable (C : Contract E F q) (R : Root E r)

include C R in
theorem symm (h : F u v) : F v u := by
  obtain ⟨ne,x,y,e,hx,hy⟩ := C.image.mp h
  exact C.image.mpr ⟨Ne.symm ne,y,x,R.symm e,hy,hx⟩

include C in
theorem pairs (u) : ∃ i, ∃ a x, q x = u ∧ R.Entry q x i a := by
  obtain ⟨x,e⟩ := C.onto u
  obtain ⟨i,a,h⟩ := Root.Entry.total R q x
  exact ⟨i,a,x,e,h⟩

noncomputable def rank (C : Contract E F q) (R : Root E r) (u : H) :=
  Classical.choose (C.pairs R u)

theorem read (h : R.Entry q x i a) : C.rank R (q x) = i := by
  obtain ⟨b,y,eq,g⟩ := Classical.choose_spec (C.pairs R (q x))
  exact ((g.flat (C.connected eq)).unique h).1

theorem go (e : R.Child x y) (ne : q x ≠ q y) : C.rank R (q y) = C.rank R (q x) + 1 := by
  obtain ⟨i,a,h⟩ := Root.Entry.total R q x
  rw [C.read R h,C.read R (.cross h e ne)]

theorem lift (e : F u v) (up : C.rank R v = C.rank R u + 1) :
    ∃ x y, R.Child x y ∧ q x = u ∧ q y = v := by
  obtain ⟨ne,x,y,p,rfl,rfl⟩ := C.image.mp e
  refine ⟨x,y,(R.direction p).resolve_right ?_,rfl,rfl⟩
  intro rev
  have := C.go R rev (Ne.symm ne)
  omega

include C in
theorem retained (e : R.Child x y) (g : R.Child a b) (hy : q y = q b)
    (ne : q x ≠ q y) (nf : q a ≠ q b) : x = a ∧ y = b := by
  obtain ⟨_,_,s⟩ := Root.Entry.total R q x
  obtain ⟨_,_,t⟩ := Root.Entry.total R q a
  have eq := (((s.cross e ne).flat (C.connected hy)).unique (t.cross g nf)).2
  exact ⟨e.parent (eq.symm ▸ g),eq⟩

include C R in
theorem root : Nonempty (Root F (q r)) := by
  refine ⟨⟨C.rank R,R.bound,?_,C.read R .base,fun e => C.symm R e,?_,?_,?_⟩⟩
  · intro u
    obtain ⟨x,rfl⟩ := C.onto u
    obtain ⟨_,_,h⟩ := Root.Entry.total R q x
    rw [C.read R h]
    exact Nat.le_trans h.bounded (R.le x)
  · intro u v e
    obtain ⟨ne,x,y,p,rfl,rfl⟩ := C.image.mp e
    exact (R.direction p).imp (fun h => C.go R h ne) (fun h => C.go R h (Ne.symm ne))
  · intro u ne
    obtain ⟨x,rfl⟩ := C.onto u
    obtain ⟨i,a,h⟩ := Root.Entry.total R q x
    obtain ⟨b,_,_,_,w,s,t,_⟩ := h.source.resolve_left ne
    refine ⟨q b,C.image.mpr ⟨fun eq => t (eq.trans s.symm),b,a,w.1,rfl,s⟩,?_⟩
    rw [← s]
    exact C.go R w t
  · intro u v w e g h k
    obtain ⟨x,y,p,rfl,rfl⟩ := C.lift R e h
    obtain ⟨a,b,t,rfl,eq⟩ := C.lift R g k
    have n : q a ≠ q b := fun z => (C.image.mp g).1 (z.trans eq)
    exact congrArg q (C.retained R p t eq.symm (C.image.mp e).1 n).1

include C in
theorem rooted (tree : Rooted E) : Rooted F := by
  intro u
  obtain ⟨x,rfl⟩ := C.onto u
  obtain ⟨S⟩ := tree x
  exact C.root S

include C in
theorem fold (tree : Rooted E) : Fold E F q := by
  constructor
  · intro x y e
    by_cases eq : q x = q y
    · exact .inl eq
    · exact .inr (C.image.mpr ⟨eq,x,y,e,rfl,rfl⟩)
  · intro a b x y p w ne ga gb
    obtain ⟨S⟩ := tree a
    have nf : q x ≠ q y := fun h => ne (ga.trans (h.trans gb.symm))
    refine C.retained S (S.fromRoot p) ((S.direction w).resolve_right ?_) gb ne nf
    intro rev
    have t := C.go S rev (Ne.symm nf)
    rw [← ga,← gb] at t
    have := C.go S (S.fromRoot p) ne
    omega

include C in
theorem liftLeaf (tree : Rooted E) (h : Leaf F v) : ∃ x, Leaf E x ∧ q x = v := by
  obtain ⟨⟨u,e⟩,only⟩ := h
  obtain ⟨ne,y,x,w,rfl,rfl⟩ := C.image.mp e
  obtain ⟨S⟩ := tree x
  obtain ⟨T⟩ := C.root S
  have edge := S.fromRoot (S.symm w)
  have hi := T.fromRoot (T.symm e)
  have fold := C.fold tree
  obtain ⟨z,l,p⟩ := edge.leafBelow
  refine ⟨z,l,?_⟩
  clear l
  induction p with
  | self => rfl
  | @step a b _ ab ih =>
    have eq := ih
    rcases fold.edge ab.1 with same|up
    · exact same.symm.trans eq
    · rw [eq] at up
      have k := only _ _ up e
      have bad : T.depth (q a) ≤ T.depth (q b) := fold.monotone S T ab
      rw [eq,k] at bad
      have := hi.2
      omega

include C in
theorem three (tree : Rooted E) (bound : Three E) : Three F := by
  intro a b c d ha hb hc hd
  obtain ⟨i,s,rfl⟩ := C.liftLeaf tree ha
  obtain ⟨j,t,rfl⟩ := C.liftLeaf tree hb
  obtain ⟨k,u,rfl⟩ := C.liftLeaf tree hc
  obtain ⟨l,v,rfl⟩ := C.liftLeaf tree hd
  rcases bound i j k l s t u v with h|h|h|h|h|h <;> subst_vars <;> simp

#print axioms rooted
#print axioms fold
#print axioms three
end Contract
end Triad.Tree

import Std

/-! Tree facts for counting contacts. The tree interface uses a bounded
rooting at each vertex. No enumeration of the vertices or bound on the
lengths of the arms is needed. -/

namespace Triad.Tree
variable {V : Type} {E : V → V → Prop} {x y z u v a b c r : V}

def Leaf (E : V → V → Prop) (x : V) := (∃ y, E x y) ∧ ∀ y z, E x y → E x z → y = z

def Three (E : V → V → Prop) := ∀ a b c d, Leaf E a → Leaf E b → Leaf E c → Leaf E d →
  a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d

structure Root (E : V → V → Prop) (r : V) where
  depth : V → Nat
  bound : Nat
  le : ∀ x, depth x ≤ bound
  zero : depth r = 0
  symm : ∀ {x y}, E x y → E y x
  step : ∀ {x y}, E x y → depth y = depth x + 1 ∨ depth x = depth y + 1
  back : ∀ x, x ≠ r → ∃ y, E y x ∧ depth x = depth y + 1
  unique : ∀ {x y z}, E y x → E z x → depth x = depth y + 1 → depth x = depth z + 1 → y = z

abbrev Rooted (E : V → V → Prop) := ∀ r, Nonempty (Root E r)

namespace Root
variable (R : Root E r)

def Child (x y : V) := E x y ∧ R.depth y = R.depth x + 1

inductive Under (R : Root E r) (x : V) : V → Prop
  | self : Under R x x
  | step {y z : V} : Under R x y → R.Child y z → Under R x z

variable {R}

theorem Child.under (e : R.Child x y) : R.Under x y := .step .self e

theorem Child.parent (f : R.Child x y) (g : R.Child z y) : x = z :=
  R.unique f.1 g.1 f.2 g.2

theorem Under.trans (h : R.Under x y) (g : R.Under y z) : R.Under x z := by
  induction g with
  | self => exact h
  | step _ e ih => exact .step ih e

theorem Under.le (h : R.Under x y) : R.depth x ≤ R.depth y := by
  induction h with
  | self => exact Nat.le_refl _
  | step _ e ih => exact e.2.symm ▸ Nat.le_succ_of_le ih

theorem Under.same (h : R.Under x y) (eq : R.depth x = R.depth y) : x = y := by
  cases h with
  | self => rfl
  | step h e => have := h.le; have := e.2; omega

theorem Under.prev (h : R.Under x y) (e : R.Child z y) : x = y ∨ R.Under x z := by
  cases h with
  | self => exact .inl rfl
  | step h f => exact .inr ((f.parent e) ▸ h)

theorem Under.compare (h : R.Under x z) (g : R.Under y z) : R.Under x y ∨ R.Under y x := by
  induction h with
  | self => exact .inr g
  | step h e ih =>
    rcases g.prev e with rfl|k
    · exact .inl (.step h e)
    · exact ih k

theorem Under.level (h : R.Under x z) (g : R.Under y z) (eq : R.depth x = R.depth y) :
    x = y := (h.compare g).elim (fun e => e.same eq) (fun e => (e.same eq.symm).symm)

theorem Under.first (h : R.Under x z) (ne : x ≠ z) :
    ∃ y, R.Child x y ∧ R.Under y z := by
  induction h with
  | self => exact (ne rfl).elim
  | @step y z _ e ih =>
    by_cases k : x = y
    · exact ⟨z,k.symm ▸ e,.self⟩
    obtain ⟨w,f,p⟩ := ih k
    exact ⟨w,f,.step p e⟩

variable (R)

theorem all (x : V) : R.Under r x := by
  suffices ∀ n, R.depth x ≤ n → R.Under r x from this _ (Nat.le_refl _)
  intro n
  induction n generalizing x with
  | zero =>
    intro h
    by_cases e : x = r
    · exact e.symm ▸ Under.self
    obtain ⟨_,_,f⟩ := R.back x e
    omega
  | succ n ih =>
    intro h
    by_cases e : x = r
    · exact e.symm ▸ Under.self
    obtain ⟨y,k,f⟩ := R.back x e
    exact .step (ih y (by omega)) ⟨k,f⟩

theorem fromRoot (e : E r y) : R.Child r y :=
  ⟨e,(R.step e).resolve_right (by have := R.zero; omega)⟩

theorem direction (e : E x y) : R.Child x y ∨ R.Child y x :=
  (R.step e).imp (fun h => ⟨e,h⟩) (fun h => ⟨R.symm e,h⟩)

variable {R}

theorem Child.leafBelow (e : R.Child x y) : ∃ z, Leaf E z ∧ R.Under y z := by
  suffices ∀ k, R.bound ≤ R.depth y + k → ∃ z, Leaf E z ∧ R.Under y z from this R.bound (by omega)
  intro k
  induction k generalizing x y with
  | zero =>
    intro h
    refine ⟨y,⟨⟨x,R.symm e.1⟩,fun u v f g => ?_⟩,.self⟩
    have parent (w) (hw : E y w) : R.Child w y := (R.direction hw).resolve_left
      (fun z => by have := z.2; have := R.le w; omega)
    exact (parent u f).parent (parent v g)
  | succ k ih =>
    intro h
    by_cases a : ∃ w, R.Child y w
    · obtain ⟨w,f⟩ := a
      obtain ⟨z,l,t⟩ := ih f (by have := f.2; omega)
      exact ⟨z,l,f.under.trans t⟩
    · have parent (w) (hw : E y w) : R.Child w y := (R.direction hw).resolve_left
        (fun z => a ⟨w,z⟩)
      exact ⟨y,⟨⟨x,R.symm e.1⟩,fun u v f g => (parent u f).parent (parent v g)⟩,.self⟩

theorem Child.separate (e : R.Child x y) (f : R.Child x z) (ne : y ≠ z)
    (h : R.Under y u) (g : R.Under z v) : u ≠ v := by
  rintro rfl
  exact ne (h.level g (e.2.trans f.2.symm))

end Root

def Fork (E : V → V → Prop) (x : V) :=
  ∃ a b c, E x a ∧ E x b ∧ E x c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

theorem Fork.others (f : Fork E x) (p : V) :
    ∃ a b, E x a ∧ E x b ∧ a ≠ b ∧ a ≠ p ∧ b ≠ p := by
  obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := f
  by_cases s : a = p
  · exact ⟨b,c,hb,hc,bc,s ▸ Ne.symm ab,s ▸ Ne.symm ac⟩
  by_cases t : b = p
  · exact ⟨a,c,ha,hc,ac,s,t ▸ Ne.symm bc⟩
  exact ⟨a,b,ha,hb,ab,s,t⟩

/-- Two branch vertices would give two leaves each, on disjoint arms.
Root at one branch vertex, putting the other in one of its subtrees. -/
theorem uniqueFork (rooted : Rooted E) (three : Three E) (f : Fork E x) (g : Fork E y) :
    x = y := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨R⟩ := rooted x
  obtain ⟨p,e,below⟩ := (R.all y).first ne
  obtain ⟨a,b,ha,hb,ab,ap,bp⟩ := f.others p
  have s := R.fromRoot ha
  have t := R.fromRoot hb
  obtain ⟨u,lu,au⟩ := s.leafBelow
  obtain ⟨v,lv,bv⟩ := t.leafBelow
  obtain ⟨q,hq,kq⟩ := R.back y (Ne.symm ne)
  have parent : R.Child q y := ⟨hq,kq⟩
  obtain ⟨c,d,hc,hd,cd,cq,dq⟩ := g.others q
  have i := (R.direction hc).resolve_right (fun z => cq (z.parent parent))
  have j := (R.direction hd).resolve_right (fun z => dq (z.parent parent))
  obtain ⟨w,lw,cw⟩ := i.leafBelow
  obtain ⟨z,lz,dz⟩ := j.leafBelow
  have pw := below.trans (i.under.trans cw)
  have pz := below.trans (j.under.trans dz)
  rcases three u v w z lu lv lw lz with h|h|h|h|h|h
  · exact s.separate t ab au bv h
  · exact s.separate e ap au pw h
  · exact s.separate e ap au pz h
  · exact t.separate e bp bv pw h
  · exact t.separate e bp bv pz h
  · exact i.separate j cd cw dz h

/-- A fork has exactly three neighbors. -/
theorem degree (rooted : Rooted E) (three : Three E)
    (ha : E x a) (hb : E x b) (hc : E x c) (hv : E x v)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : v = a ∨ v = b ∨ v = c := by
  obtain ⟨R⟩ := rooted x
  have i := R.fromRoot ha
  have j := R.fromRoot hb
  have k := R.fromRoot hc
  have l := R.fromRoot hv
  obtain ⟨s,ls,u⟩ := i.leafBelow
  obtain ⟨t,lt,w⟩ := j.leafBelow
  obtain ⟨p,lp,z⟩ := k.leafBelow
  obtain ⟨q,lq,r⟩ := l.leafBelow
  rcases three q s t p lq ls lt lp with h|h|h|h|h|h
  · exact .inl (Classical.byContradiction fun ne => l.separate i ne r u h)
  · exact .inr (.inl (Classical.byContradiction fun ne => l.separate j ne r w h))
  · exact .inr (.inr (Classical.byContradiction fun ne => l.separate k ne r z h))
  · exact (i.separate j ab u w h).elim
  · exact (i.separate k ac u z h).elim
  · exact (j.separate k bc w z h).elim

end Triad.Tree
#print axioms Triad.Tree.uniqueFork
#print axioms Triad.Tree.degree

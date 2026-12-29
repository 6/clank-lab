import ThreeLeaves

/-! Count the original contacts of a layer of the contracted tree.
The layer function on the auxiliary tree need only be monotone away
from the root. It may be constant on arbitrarily many edges. -/

namespace Triad.Tree
variable {V I : Type} {E : V → V → Prop} {r x y z a b c d u v : V}
  {R : Root E r} {L : V → Nat} {k : Nat}

def Monotone (R : Root E r) (L : V → Nat) := ∀ ⦃x y⦄, R.Child x y → L x ≤ L y

theorem Monotone.under (m : Monotone R L) (h : R.Under x y) : L x ≤ L y := by
  induction h with
  | self => exact Nat.le_refl _
  | step _ e ih => exact Nat.le_trans ih (m e)

structure Across (R : Root E r) (L : V → Nat) (k : Nat) (a b : V) : Prop where
  out : R.Child a b
  low : L a = k
  high : L b = k+1

/-- The retained edge on the way to a fixed leaf is unique at a given
layer. Flat edges between successive changes are allowed. -/
theorem Across.unique (h : Across R L k a b) (g : Across R L k c d)
    (m : Monotone R L) (p : R.Under b z) (q : R.Under d z) : a = c ∧ b = d := by
  have eq : b = d := by
    rcases p.compare q with u|u
    · rcases u.prev g.out with e|f
      · exact e
      · have := m.under f; have := h.high; have := g.low; omega
    · rcases u.prev h.out with e|f
      · exact e.symm
      · have := m.under f; have := g.high; have := h.low; omega
  exact ⟨h.out.parent (eq.symm ▸ g.out),eq⟩

/-- For unit height the contacts are adjacent. Otherwise a and b are
the near and far halves of a split interior component. -/
def Split (R : Root E r) (L : V → Nat) (k : Nat) (a b x y : V) :=
  Across R L k a b ∧ E a x ∧ L x = k ∧ E b y ∧ L y = k+1

def Contact (R : Root E r) (L : V → Nat) (k : Nat) (unit : Bool) (x y : V) :=
  if unit then Across R L k x y else ∃ a b, Split R L k a b x y

theorem Split.out (h : Split R L k a b x y) : R.Child b y := by
  apply (R.direction h.2.2.2.1).resolve_right
  intro e
  have f := congrArg L (e.parent h.1.out)
  rw [h.1.low,h.2.2.2.2] at f
  omega

theorem Split.fork (h : Split R L k a b x y) (g : Split R L k c d u y)
    (ne : x ≠ u) : Fork E a ∧ E a u ∧ L u = k := by
  have e := h.out.parent g.out
  subst d
  have f := h.1.out.parent g.1.out
  subst c
  have bx : b ≠ x := fun eq => by have := congrArg L eq; have := h.1.high; have := h.2.2.1; omega
  have bu : b ≠ u := fun eq => by have := congrArg L eq; have := h.1.high; have := g.2.2.1; omega
  exact ⟨⟨b,x,u,h.1.out.1,h.2.1,g.2.1,bx,bu,ne⟩,g.2.1,g.2.2.1⟩

variable {unit : Bool}

theorem branch (rooted : Rooted E) (three : Three E)
    (p : Contact R L k unit x y) (q : Contact R L k unit u y) (ne : x ≠ u)
    (s : Contact R L k unit v z) (t : Contact R L k unit r' z) (ne' : v ≠ r') :
    y = z := by
  cases unit with
  | true =>
    change Across R L k x y at p
    change Across R L k u y at q
    exact (ne (p.out.parent q.out)).elim
  | false =>
    obtain ⟨a,b,h⟩ := p
    obtain ⟨_,_,g⟩ := q
    obtain ⟨c,d,j⟩ := s
    obtain ⟨_,_,i⟩ := t
    obtain ⟨f,au,lu⟩ := h.fork g ne
    have eq := uniqueFork rooted three f (j.fork i ne').1
    subst c
    have bx : b ≠ x := fun e => by have := congrArg L e; have := h.1.high; have := h.2.2.1; omega
    have bu : b ≠ u := fun e => by have := congrArg L e; have := h.1.high; omega
    have same : d = b := by
      rcases degree rooted three h.1.out.1 h.2.1 au j.1.out.1 bx bu ne with e|e|e
      · exact e
      · have := congrArg L e; have := j.1.high; have := h.2.2.1; omega
      · have := congrArg L e; have := j.1.high; omega
    subst d
    apply Classical.byContradiction
    intro bad
    have ay : a ≠ y := fun e => by have := congrArg L e; have := h.1.low; have := h.2.2.2.2; omega
    have az : a ≠ z := fun e => by have := congrArg L e; have := h.1.low; have := j.2.2.2.2; omega
    have both : Fork E b := ⟨a,y,z,R.symm h.1.out.1,h.out.1,j.out.1,ay,az,bad⟩
    have := congrArg L (uniqueFork rooted three f both)
    have := h.1.low
    have := h.1.high
    omega

theorem Contact.below (p : Contact R L k unit x y) : ∃ z, Leaf E z ∧ R.Under y z := by
  cases unit with
  | true => exact Across.out (show Across R L k x y from p) |>.leafBelow
  | false =>
    obtain ⟨_,_,h⟩ := p
    exact h.out.leafBelow

theorem Contact.same (p : Contact R L k unit x y) (q : Contact R L k unit u v)
    (m : Monotone R L) (l : R.Under y z) (g : R.Under v z) : y = v := by
  cases unit with
  | true =>
    change Across R L k x y at p
    exact (p.unique q m l g).2
  | false =>
    obtain ⟨_,_,h⟩ := p
    obtain ⟨_,_,j⟩ := q
    have eq := (h.1.unique j.1 m (h.out.under.trans l) (j.out.under.trans g)).2
    exact l.level g (h.out.2.trans (by rw [eq,j.out.2]))

/-- The far contacts inject into the leaves by *any* choice of outward
leaf for each contact. In particular four of them repeat. -/
theorem leaves (three : Three E) (m : Monotone R L)
    (p : Contact R L k unit x a) (q : Contact R L k unit y b)
    (s : Contact R L k unit u c) (t : Contact R L k unit v d) :
    a = b ∨ a = c ∨ a = d ∨ b = c ∨ b = d ∨ c = d := by
  obtain ⟨i,hi,pi⟩ := p.below
  obtain ⟨j,hj,qj⟩ := q.below
  obtain ⟨l,hl,sl⟩ := s.below
  obtain ⟨w,hw,tw⟩ := t.below
  rcases three i j l w hi hj hl hw with h|h|h|h|h|h
  · exact .inl (p.same q m (h ▸ pi) qj)
  · exact .inr (.inl (p.same s m (h ▸ pi) sl))
  · exact .inr (.inr (.inl (p.same t m (h ▸ pi) tw)))
  · exact .inr (.inr (.inr (.inl (q.same s m (h ▸ qj) sl))))
  · exact .inr (.inr (.inr (.inr (.inl (q.same t m (h ▸ qj) tw)))))
  · exact .inr (.inr (.inr (.inr (.inr (s.same t m (h ▸ sl) tw)))))

/-- The two contact bounds for an arbitrary family of crossings in one
layer. The source values inject into the nodes, so equality counts
original values even when the contracted classes coincide. -/
theorem layerBound {A : Type} (rooted : Rooted E) (three : Three E) (m : Monotone R L)
    (near far : I → A) (place : A → V) (inj : ∀ x y, place x = place y → x = y)
    (cross : ∀ i, Contact R L k unit (place (near i)) (place (far i))) :
    (∀ a b c d, far a = far b ∨ far a = far c ∨ far a = far d ∨
        far b = far c ∨ far b = far d ∨ far c = far d) ∧
    (∀ a b c d, far a = far b → near a ≠ near b → far c = far d → near c ≠ near d →
        far a = far c) := by
  constructor
  · intro a b c d
    rcases leaves three m (cross a) (cross b) (cross c) (cross d) with h|h|h|h|h|h
    · exact .inl (inj _ _ h)
    · exact .inr (.inl (inj _ _ h))
    · exact .inr (.inr (.inl (inj _ _ h)))
    · exact .inr (.inr (.inr (.inl (inj _ _ h))))
    · exact .inr (.inr (.inr (.inr (.inl (inj _ _ h)))))
    · exact .inr (.inr (.inr (.inr (.inr (inj _ _ h)))))
  · intro a b c d ab nab cd ncd
    exact inj _ _ (branch rooted three (cross a) (ab.symm ▸ cross b)
      (fun e => nab (inj _ _ e)) (cross c) (cd.symm ▸ cross d) (fun e => ncd (inj _ _ e)))

#print axioms layerBound
end Triad.Tree

import Layer

/-! A rooted contraction cannot go backwards along a path from the
root. It would have to repeat a retained edge. This gives the monotone
layer function needed to count the original contacts. -/

namespace Triad.Tree

variable {V H I A : Type} {E : V → V → Prop} {F : H → H → Prop}
  {r : V} {q : V → H} {x y a b : V} {k : Nat} {unit : Bool}

structure Fold (E : V → V → Prop) (F : H → H → Prop) (q : V → H) : Prop where
  edge : ∀ {a b}, E a b → q a = q b ∨ F (q a) (q b)
  once : ∀ {a b x y}, E a b → E x y → q a ≠ q b → q a = q x → q b = q y → a = x ∧ b = y

namespace Fold
variable (f : Fold E F q) (R : Root E r) (T : Root F (q r))

/-- Record the last uncontracted edge on the path to x, if any. -/
def Last (R : Root E r) (T : Root F (q r)) (x : V) :=
  q x = q r ∨ ∃ a b, R.Child a b ∧ R.Under b x ∧ q b = q x ∧ T.Child (q a) (q x)

include f

theorem next (prev : Last R T x) (e : R.Child x y) :
    q x = q y ∨ T.Child (q x) (q y) := by
  rcases f.edge e.1 with eq|adj
  · exact .inl eq
  apply Or.inr
  apply (T.direction adj).resolve_right
  intro back
  rcases prev with eq|⟨a,b,h,p,same,last⟩
  · have bad := back.2
    rw [eq,T.zero] at bad
    omega
  · have ne : q a ≠ q b := by
      rw [same]
      intro h
      have k := last.2
      rw [h] at k
      omega
    have eq := (f.once h.1 (R.symm e.1) ne (last.parent back) same).1
    have := congrArg R.depth eq
    have := h.2
    have := p.le
    have := e.2
    omega

theorem last (x) : Last R T x := by
  have h := R.all x
  induction h with
  | self => exact .inl rfl
  | @step x y _ e ih =>
    rcases f.next R T ih e with eq|up
    · rcases ih with s|⟨a,b,t,p,k,g⟩
      · exact .inl (eq.symm.trans s)
      · exact .inr ⟨a,b,t,.step p e,k.trans eq,eq ▸ g⟩
    · exact .inr ⟨x,y,e,.self,rfl,up⟩

theorem monotone : Monotone R (fun x => T.depth (q x)) := by
  intro x y e
  rcases f.next R T (f.last R T x) e with h|h
  · exact Nat.le_of_eq (congrArg T.depth h)
  · exact Nat.le_of_lt (h.2 ▸ Nat.lt_succ_self _ : T.depth (q x) < T.depth (q y))

theorem across (e : E a b) (lo : T.depth (q a) = k) (hi : T.depth (q b) = k+1) :
    Across R (fun x => T.depth (q x)) k a b := by
  refine ⟨(R.direction e).resolve_right ?_,lo,hi⟩
  intro rev
  have bad : T.depth (q b) ≤ T.depth (q a) := f.monotone R T rev
  omega

end Fold

/-- Crossings in the auxiliary tree before choosing a root. In the
split case only the middle edge survives the contraction. -/
def Passage (E : V → V → Prop) (q : V → H) (unit : Bool) (x y : V) :=
  if unit then E x y else ∃ a b, E a x ∧ E a b ∧ E b y ∧ q a = q x ∧ q b = q y

theorem Passage.contact (f : Fold E F q) (R : Root E r) (T : Root F (q r))
    (p : Passage E q unit x y) (lo : T.depth (q x) = k) (hi : T.depth (q y) = k+1) :
    Contact R (fun x => T.depth (q x)) k unit x y := by
  cases unit with
  | true => exact f.across R T p lo hi
  | false =>
    obtain ⟨a,b,ax,ab,yb,h,g⟩ := p
    exact ⟨a,b,f.across R T ab (h.symm ▸ lo) (g.symm ▸ hi),ax,lo,yb,hi⟩

/-- The two constant depths can be in either order. Choose which
position is far once for the whole family. -/
def Bounds (near far : I → A) :=
  (∀ a b c d, far a = far b ∨ far a = far c ∨ far a = far d ∨
        far b = far c ∨ far b = far d ∨ far c = far d) ∧
  (∀ a b c d, far a = far b → near a ≠ near b → far c = far d → near c ≠ near d →
        far a = far c)

theorem contacts (rooted : Rooted E) (three : Three E) (f : Fold E F q)
    (T : Root F (q r)) (s : I) (x y : I → A) (place : A → V)
    (inj : ∀ a b, place a = place b → a = b)
    (pass : ∀ i, Passage E q unit (place (x i)) (place (y i)))
    (adj : F (q (place (x s))) (q (place (y s))))
    (left : ∀ i, T.depth (q (place (x i))) = T.depth (q (place (x s))))
    (right : ∀ i, T.depth (q (place (y i))) = T.depth (q (place (y s)))) :
    Bounds x y ∨ Bounds y x := by
  obtain ⟨R⟩ := rooted r
  rcases T.step adj with h|h
  · exact .inl (layerBound rooted three (f.monotone R T) x y place inj
      (fun i => (pass i).contact f R T (left i) ((right i).trans h)))
  · have rev (i) : Passage E q unit (place (y i)) (place (x i)) := by
      cases unit with
      | true => exact R.symm (pass i)
      | false =>
        obtain ⟨a,b,e,g,l,m,n⟩ := pass i
        exact ⟨b,a,l,R.symm g,e,n,m⟩
    exact .inr (layerBound rooted three (f.monotone R T) y x place inj
      (fun i => (rev i).contact f R T (right i) ((left i).trans h)))

#print axioms Fold.monotone
#print axioms contacts
end Triad.Tree

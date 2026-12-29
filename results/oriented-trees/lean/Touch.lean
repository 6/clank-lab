import Ports

/-! Two rim vertices touching the same interior component are joined
through its interior. The result is an avoiding walk on one side,
or an incidence of the two quotient classes on opposite sides. -/
namespace Triad.Graph.Band
open Tree
variable {V : Type} {G : Graph V} {h : Int} (K : G.Band h)

theorem walkLink {P : V → Prop} {a b}
    (l : Link K.E (fun v => P v.val) a b) :
    ∃ w : G.Walk h a.val b.val, ∀ i, i ≤ w.t.n → P (w.v i) := by
  induction l with
  | self p =>
    exact ⟨⟨⟨0,fun _ => G.z a.val,fun _ _ => K.range a,by simp⟩,
      fun _ => a.val,rfl,rfl,fun _ _ => rfl,by simp⟩,fun _ _ => p⟩
  | @step b c l e p ih =>
    obtain ⟨w,ok⟩ := ih
    let m := w.t.n
    let v := fun i => if i ≤ m then w.v i else c.val
    have bound (i) (hi : i ≤ m+1) : (0 ≤ G.z (v i) ∧ G.z (v i) ≤ h) ∧ P (v i) := by
      unfold v
      split
      next d => rw [w.level _ d]; exact ⟨w.t.bounds _ d,ok i d⟩
      exact ⟨K.range c,p⟩
    have edge (i) (hi : i < m+1) : G.Adj (v i) (v (i+1)) := by
      unfold v
      rw [ite_eq_left (show i ≤ m by omega)]
      by_cases t : i < m
      · rw [ite_eq_left (show i+1 ≤ m from t)]
        exact w.adj i t
      rw [show i = m by omega,ite_eq_right (show ¬ m+1 ≤ m by omega)]
      exact w.finish.symm ▸ (show G.Adj b.val c.val from e)
    exact ⟨⟨⟨m+1,fun i => G.z (v i),fun i hi => (bound i hi).1,
      fun i hi => (edge i hi).imp (fun f => G.rise f) (fun f => G.rise f)⟩,v,
      (ite_eq_left (Nat.zero_le m)).trans w.start,ite_eq_right (show ¬m+1 ≤ m by omega),
      fun _ _ => rfl,edge⟩,fun i hi => (bound i hi).2⟩

theorem fan {u x} (e : K.C u (K.loc x)) : ∃ a, K.p a = u ∧ K.E a (K.node x) := by
  obtain ⟨_,a,b,t,f,g⟩ := e
  exact ⟨a,f,K.singleton g ▸ t⟩

theorem via {x y : K.Point} {u} (a : K.Near u x) (b : K.Near u y) :
    ∃ w : G.Walk h (K.node x).val (K.node y).val, ∀ i, i ≤ w.t.n →
      w.v i = (K.node x).val ∨ w.v i = (K.node y).val ∨
        (0 < G.z (w.v i) ∧ G.z (w.v i) < h) := by
  let P := fun v : V => v = (K.node x).val ∨ v = (K.node y).val ∨ (0 < G.z v ∧ G.z v < h)
  apply K.walkLink (P := P)
  rcases a with e|⟨c,e⟩
  · have g := K.loc_inj (e.symm.trans (b.resolve_right (fun k => k.1 x e)))
    exact g ▸ (Link.self (P := fun v : K.Node => P v.val) (x := K.node x) (.inl rfl))
  have d := (b.resolve_left (c y)).2
  obtain ⟨i,rfl,s⟩ := K.fan e
  obtain ⟨j,eq,t⟩ := K.fan d
  have inside : Link K.E K.inner i j := by
    rcases (show i = j ∨ Link K.E K.inner i j from Quotient.exact eq.symm) with rfl|l
    · exact .self (K.centerInner c)
    exact l
  have path : Link K.E (fun v => P v.val) (K.node x) j := by
    clear eq t
    induction inside with
    | self f => exact .step (.self (.inl rfl)) (K.esymm s) (.inr (.inr f))
    | step _ f z ih => exact .step ih f (.inr (.inr z))
  exact .step path t (.inr (.inl rfl))

theorem same {u x y} (a : K.Near u x) (b : K.Near u y) (color : x.isRight = y.isRight) :
    K.image x = K.image y := by
  obtain ⟨w,ok⟩ := K.via a b
  rcases x with x|x <;> rcases y with y|y
  · apply congrArg Sum.inl
    apply Quotient.sound
    have e : G.z (K.node (.inl x)).val = 0 := x.property.2
    have f : G.z (K.node (.inl y)).val = 0 := y.property.2
    refine ⟨w,((w.level _ (Nat.zero_le _)).symm.trans ((congrArg G.z w.start).trans e)),
      (w.level _ (Nat.le_refl _)).symm.trans ((congrArg G.z w.finish).trans f),?_⟩
    intro i hi
    rw [← w.level _ hi]
    rcases ok i hi with t|t|t
    · rw [t,e]; exact K.pos
    · rw [t,f]; exact K.pos
    exact t.2
  · contradiction
  · contradiction
  · apply congrArg Sum.inr
    apply Quotient.sound
    refine ⟨w.flip,(w.flip.level _ (Nat.zero_le _)).symm.trans
        ((congrArg (G.flip h).z w.flip.start).trans x.property.2),
      (w.flip.level _ (Nat.le_refl _)).symm.trans
        ((congrArg (G.flip h).z w.flip.finish).trans y.property.2),?_⟩
    intro i hi
    change h - w.t.z i < h
    rw [← w.level _ hi]
    have pos := K.pos
    rcases ok i hi with t|t|t
    · rw [t,K.height]; change h - h < h; omega
    · rw [t,K.height]; change h - h < h; omega
    omega

theorem toInc {x : K.Vertex} {y : K.flip.Vertex}
    (e : K.E (K.node (.inl x)) (K.node (.inr y)) ∨
      ∃ u, K.Near u (.inl x) ∧ K.Near u (.inr y)) :
    K.Inc (K.proj x) (K.flip.proj y) := by
  let X := K.node (.inl x)
  let Y := K.node (.inr y)
  have path : ∃ w : G.Walk h X.val Y.val, ∀ i, i ≤ w.t.n →
      w.v i = X.val ∨ w.v i = Y.val ∨ (0 < G.z (w.v i) ∧ G.z (w.v i) < h) := by
    rcases e with f|⟨u,a,b⟩
    · exact K.walkLink (P := fun v => v = X.val ∨ v = Y.val ∨ (0 < G.z v ∧ G.z v < h))
        (.step (.self (.inl rfl)) f (.inr (.inl rfl)))
    exact K.via a b
  obtain ⟨w,ok⟩ := path
  have lo : G.z X.val = 0 := x.property.2
  have hi : G.z Y.val = h := K.height (.inr y)
  refine ⟨x,y,rfl,rfl,trim w (w.through lo hi) ?_⟩
  intro i l
  rw [← w.level _ l]
  have pos := K.pos
  rcases ok i l with e|e|e
  · rw [e,lo]; exact ⟨fun _ => rfl,by intro; omega⟩
  · rw [e,hi]; exact ⟨by intro; omega,fun _ => rfl⟩
  constructor <;> intro <;> omega


noncomputable def q (a : K.J) := K.image a.property.choose

theorem q_eq {a : K.J} {x} (n : K.Near (K.base a) x) (e : K.side a = x.isRight) :
    K.q a = K.image x :=
  K.same a.property.choose_spec.1 n (a.property.choose_spec.2.symm.trans e)

theorem q_place (x) : K.q (K.place x) = K.image x := K.q_eq (.inl rfl) rfl

theorem q_port {u x} (n : K.Near u x) : K.q (K.port u x n) = K.image x := K.q_eq n rfl

theorem distinct {x y} (f : K.F x y) : x ≠ y := fun e => K.opposite f (congrArg _ e)

theorem diff {x y : K.Point} (e : x.isRight ≠ y.isRight)
    (d : K.E (K.node x) (K.node y) ∨ ∃ u, K.Near u x ∧ K.Near u y) :
    K.F (K.image x) (K.image y) := by
  rcases x with x|x <;> rcases y with y|y
  · exact (e rfl).elim
  · exact K.toInc d
  · exact K.toInc (d.imp K.esymm (by rintro ⟨u,a,b⟩; exact ⟨u,b,a⟩))
  exact (e rfl).elim

theorem retained {a b} (c : K.C (K.base a) (K.base b)) (e : K.side a = K.side b) :
    K.q a = K.q b := by
  rcases K.rimEdge c with ⟨x,k⟩|⟨x,k⟩
  · have n : K.Center (K.base b) := by
      intro y l
      rw [k,l] at c
      exact (K.locEdge c).2.2 ((congrArg K.side (K.placed k)).symm.trans
        (e.trans (congrArg K.side (K.placed l))))
    have d := K.csymm c
    rw [k] at d
    exact (K.q_eq (.inl k) (congrArg K.side (K.placed k))).trans
      (K.q_eq (.inr ⟨n,d⟩) (e.symm.trans (congrArg K.side (K.placed k)))).symm
  · have n : K.Center (K.base a) := by
      intro y l
      rw [l,k] at c
      exact (K.locEdge c).2.2 ((congrArg K.side (K.placed l)).symm.trans
        (e.trans (congrArg K.side (K.placed k))))
    rw [k] at c
    exact (K.q_eq (.inr ⟨n,c⟩) (e.trans (congrArg K.side (K.placed k)))).trans
      (K.q_eq (.inl k) (congrArg K.side (K.placed k))).symm

theorem imageEdge {a b} (e : K.D a b) (ne : K.q a ≠ K.q b) :
    K.F (K.q a) (K.q b) := by
  rcases e with ⟨d,n⟩|⟨c,s|s⟩
  · have i := a.property.choose_spec
    have j := b.property.choose_spec
    apply K.diff (x := a.property.choose) (y := b.property.choose)
    · exact fun t => n (i.2.trans (t.trans j.2.symm))
    · exact .inr ⟨_,i.1,show K.Near (K.base a) b.property.choose by rw [d]; exact j.1⟩
  · exact (ne (K.retained c s)).elim
  · have aRim (u) : ∃ x, u = K.loc x := by
      obtain ⟨a,rfl⟩ := K.first.onto u
      rcases K.classify a with ⟨_,_⟩|⟨x,rfl⟩
      · omega
      exact ⟨_,rfl⟩
    obtain ⟨x,k⟩ := aRim (K.base a)
    obtain ⟨y,l⟩ := aRim (K.base b)
    rw [k,l] at c
    rw [K.placed k,K.placed l,K.q_place,K.q_place]
    exact K.diff (K.locEdge c).2.2 (.inl (K.locEdge c).1)

#print axioms imageEdge
end Triad.Graph.Band

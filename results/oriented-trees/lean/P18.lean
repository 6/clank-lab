import Triad
import P18Graph

/-!
# Toronto Problem 18 for all finite oriented trees

`Triad.Affine.p18` removes the leaf hypothesis from `Triad.Affine.triad`.
The same two finite-algebra implications are parameters of both theorems.

The key obstruction is `outer`. Two simultaneous walks which leave a
vertex on different branches and remain distinct at positive times
cannot both finish weakly closer to the root if the pairs are rigid.
The proof relates the minimum number of colour changes in `P18Graph`
to the actual depth in the incidence tree of a level interval. Then
`matchedOfRigid` supplies the equal minima needed by the return lemma.
Finally an outermost active vertex gives the forbidden pair of walks.
-/

/-! ## Putting a signed level interval in the coordinates of a band -/

namespace Return.Graph
set_option maxHeartbeats 1200000
variable {T : Tree} {B : Strip T} {x y z : T.V}

abbrev Strip.span (B : Strip T) := B.k - B.a

structure Frame (B : Strip T) where
  G : Triad.Graph T.V
  level : ∀ x, G.z x = height T B.s x - B.a
  edge : ∀ x y, G.Adj x y ↔ Edge T x y

namespace Frame
variable (C : Frame B)

theorem inside (x : T.V) : B.ins x ↔ 0 ≤ C.G.z x ∧ C.G.z x ≤ B.span := by
  rw [C.level]; unfold Strip.ins Strip.span; omega

theorem side (b : Bool) (x : T.V) :
    B.endAt b x ↔ C.G.z x = if b then B.span else 0 := by
  rw [C.level]; unfold Strip.endAt Strip.span; split <;> omega

theorem walk {P : T.V → Prop} (f : ∀ v, P v → B.ins v) (p : Con T P x y) :
    ∃ w : C.G.Walk B.span x y, ∀ i, i ≤ w.t.n → P (w.v i) := by
  have make (v : Nat → T.V) (n : Nat) (h : ∀ i, i ≤ n → P (v i))
      (e : ∀ i, i < n → Edge T (v i) (v (i+1))) :
      ∃ w : C.G.Walk B.span (v 0) (v n), ∀ i, i ≤ w.t.n → P (w.v i) := by
    let t : Triad.Trace B.span := ⟨n,fun i => C.G.z (v i),
      fun i a => (C.inside _).mp (f _ (h i a)),fun i a => by
        rcases (C.edge _ _).mpr (e i a) with g|g
        · exact .inl (C.G.rise g)
        exact .inr (C.G.rise g)⟩
    exact ⟨⟨t,v,rfl,rfl,fun _ _ => rfl,fun i l => (C.edge _ _).mpr (e i l)⟩,h⟩
  induction p with
  | start a => exact make (fun _ => x) 0 (fun _ _ => a) (by intros; omega)
  | @push u v _ e a ih =>
    obtain ⟨w,l⟩ := ih
    let r := fun i => if i ≤ w.t.n then w.v i else v
    have q (i) (h : i ≤ w.t.n) : r i = w.v i := ite_eq_left h
    have m : r (w.t.n+1) = v := ite_eq_right (by omega)
    have g := make r (w.t.n+1) (by
      intro i _
      unfold r
      split
      · exact l _ (by assumption)
      exact a) (by
        intro i hi
        rw [q _ (by omega)]
        by_cases b : i = w.t.n
        · rw [b,w.finish,m]; exact e
        rw [q _ (by omega)]
        exact (C.edge _ _).mp (w.adj _ (by omega)))
    rwa [q _ (by omega),w.start,m] at g

theorem con (w : C.G.Walk B.span x y) {P : T.V → Prop} (h : ∀ i, i ≤ w.t.n → P (w.v i)) :
    Con T P x y := by
  have f (i) (l : i ≤ w.t.n) : Con T P x (w.v i) := by
    induction i with
    | zero => have a := h _ l; rw [w.start] at *; exact .start a
    | succ i ih => exact .push (ih (by omega)) ((C.edge _ _).mp (w.adj i l)) (h _ l)
  simpa only [w.finish] using f _ (Nat.le_refl _)

theorem region (w : C.G.Walk B.span x y) : Con T B.ins x y := by
  apply C.con w
  intro i l
  rw [C.inside,w.level i l]
  exact w.t.bounds i l

theorem band (both : ∀ b, ∃ x, B.endAt b x ∧ Con T B.ins T.v x) :
    ∃ K : C.G.Band B.span, ∀ x, K.mem x ↔ Con T B.ins T.v x := by
  let A := Con T B.ins T.v
  refine ⟨⟨by have := B.lt; unfold Strip.span; omega,A,?_,?_,?_,?_⟩,fun _ => Iff.rfl⟩
  · obtain ⟨x,h,c⟩ := both false
    exact ⟨x,c,(C.side _ _).mp h⟩
  · obtain ⟨x,h,c⟩ := both true
    exact ⟨x,c,(C.side _ _).mp h⟩
  · intro x y u v
    exact ⟨(C.walk (fun _ => id) (Con.cat (Con.rev u) v)).choose⟩
  rintro x y ⟨w⟩
  exact ⟨fun p => Con.cat p (C.region w),fun p => Con.cat p (C.region w).rev⟩

end Frame

/-- The incidence tree without any hypothesis on leaves. -/
theorem hueTree {V : Type} {G : Triad.Graph V} {h : Int} (K : G.Band h)
    (rooted : Triad.Tree.Rooted G.Adj) : Triad.Tree.Rooted K.F := by
  obtain ⟨r,hr,_⟩ := K.low
  obtain ⟨R⟩ := rooted r
  have path (y) (hy : K.mem y) : Triad.Tree.Link G.Adj K.mem r y := by
    obtain ⟨w⟩ := K.connected _ _ hr hy
    have go (i) (b : i ≤ w.t.n) : Triad.Tree.Link G.Adj K.mem r (w.v i) := by
      induction i with
      | zero => rw [w.start]; exact .self hr
      | succ i ih => exact .step (ih (by omega)) (w.adj i b) (w.inside hr _ b)
    simpa only [w.finish] using go _ (Nat.le_refl _)
  obtain ⟨_,c⟩ := R.restrictTree hr path
  have t : Triad.Tree.Rooted K.E := c.rooted rooted
  exact K.quotientTree.rooted ((K.expansion t).rooted (K.first.rooted t))

end Return.Graph

/-! ## Lifting a path of boundary classes to a walk with a bounded number of changes -/

namespace Return.Graph.Frame
set_option maxHeartbeats 1200000
variable {T : Tree} {B : Strip T} (C : Frame B) (K : C.G.Band B.span)
  {a x y : T.V} {n : Nat} {b : Bool}

theorem inner (b) (x) (q : 0 < C.G.z x ∧ C.G.z x < B.span) : B.clear b x := by
  rw [Strip.clear,C.inside,C.side]
  split <;> omega

include C in
theorem clean (b) (x) (q : B.endAt b x) : B.clear b x := by
  rw [C.side] at q
  rw [Strip.clear,C.inside,C.side]
  have t : 0 < B.span := Int.sub_pos_of_lt B.lt
  cases b <;> simp only [Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,ite_false] at * <;> omega

theorem here (p : K.Point) : B.endAt p.isRight (K.node p).val :=
  (C.side _ _).mpr (K.height p)

theorem flat {p q : K.Point} (e : K.image p = K.image q)
    (h : Paint B a n p.isRight (K.node p).val) : Paint B a n q.isRight (K.node q).val := by
  rcases p with p|p <;> rcases q with q|q
  · have f : C.G.Avoid B.span p.val q.val := Quotient.exact (Sum.inl.inj e)
    obtain ⟨w,_,_,t⟩ := f
    change Paint B a n false q.val
    refine h.extend (C.con w ?_)
    intro i l
    change B.clear false _
    rw [Strip.clear,C.inside,C.side,w.level _ l]
    exact ⟨w.t.bounds i l,Int.ne_of_lt (t i l)⟩
  · contradiction
  · contradiction
  have f : (C.G.flip B.span).Avoid B.span p.val q.val := Quotient.exact (Sum.inr.inj e)
  obtain ⟨w,_,_,t⟩ := f
  change Paint B a n true q.val
  refine h.extend (C.con w.unflip ?_)
  intro i l
  change B.clear true (w.v i)
  rw [Strip.clear,C.inside,C.side]
  have k : B.span - C.G.z (w.v i) = w.t.z i := w.level _ l
  have := w.t.bounds i l
  have := t i l
  change _ ∧ C.G.z (w.v i) ≠ 0
  omega

theorem runAcross (w : C.G.Walk B.span x y) (last : B.endAt (!b) y)
    (strict : ∀ i, 0 < i → i < w.t.n → 0 < w.t.z i ∧ w.t.z i < B.span)
    (p : Paint B a n b x) : Paint B a (n+1) (!b) y := by
  have pos : 0 < w.t.n := by
    apply Nat.pos_of_ne_zero; intro e
    have eq := w.finish
    rw [show w.t.n = 0 by omega,w.start] at eq
    exact p.good.2 (eq ▸ last)
  have l (i) (hi : i < w.t.n) : Paint B a n b (w.v i) := by
    induction i with
    | zero => rw [w.start]; exact p
    | succ i ih =>
      apply Paint.stay (ih (by omega)) ((C.edge _ _).mp (w.adj _ (by omega)))
      apply C.inner
      rw [w.level _ (by omega)]
      exact strict _ (by omega) hi
  have e := (C.edge _ _).mp (w.adj (w.t.n-1) (by omega))
  rw [show w.t.n-1+1 = w.t.n by omega,w.finish] at e
  exact .flip (l _ (by omega)) e (C.clean _ _ last)

theorem one {p q : K.Point} (f : K.F (K.image p) (K.image q))
    (u : Paint B a n p.isRight (K.node p).val) : Paint B a (n+1) q.isRight (K.node q).val := by
  rcases p with p|p <;> rcases q with q|q
  · exact False.elim f
  · obtain ⟨x,y,i,j,w,_,s⟩ := f
    apply C.flat K (p:=.inr y) (q:=.inr q) (congrArg Sum.inr j)
    exact C.runAcross (b:=false) w (C.here K (.inr y)) s
      (C.flat K (p:=.inl p) (q:=.inl x) (congrArg Sum.inl i.symm) u)
  · obtain ⟨x,y,i,j,w,_,s⟩ := f
    apply C.flat K (p:=.inl x) (q:=.inl q) (congrArg Sum.inl i)
    apply C.runAcross (b:=true) w.reverse (C.here K (.inl x)) _
      (C.flat K (p:=.inr p) (q:=.inr y) (congrArg Sum.inr j.symm) u)
    intro k h l
    change k < w.t.n at l
    exact s (w.t.n-k) (by omega) (by omega)
  exact False.elim f

theorem repPoint (u : K.Hue) : ∃ q, K.image q = u := by
  rcases u with u|u
  · exact ⟨.inl (K.rep u),congrArg Sum.inl (K.proj_rep u)⟩
  exact ⟨.inr (K.flip.rep u),congrArg Sum.inr (K.flip.proj_rep u)⟩

theorem upper (r : K.Point) {c : K.Hue} (u : Triad.Steps K.F (K.image r) n c)
    (p : K.Point) (eq : K.image p = c) :
    Paint B (K.node r).val n p.isRight (K.node p).val := by
  induction u generalizing p with
  | nil => exact C.flat K eq.symm (.start (C.clean _ _ (C.here K r)))
  | @next n y z _ f ih =>
    obtain ⟨q,e⟩ := C.repPoint K y
    exact C.one K (p:=q) (q:=p) (by rw [eq,e]; exact f) (ih q e)

end Return.Graph.Frame

/-! ## Tracking the last boundary class visited to prove the converse bound -/

namespace Return.Graph.Frame
set_option maxHeartbeats 1200000
variable {T : Tree} {B : Strip T} (C : Frame B) (K : C.G.Band B.span)
  {x y : T.V} {n : Nat} {b : Bool}

def Between (x y v : T.V) : Prop :=
  B.ins v ∧ (v = x ∨ v = y ∨ 0 < C.G.z v ∧ C.G.z v < B.span)

theorem near (p q : K.Point)
    (u : Con T (C.Between (K.node p).val (K.node q).val) (K.node p).val (K.node q).val) :
    K.image p = K.image q ∨ K.F (K.image p) (K.image q) := by
  have cross (x : K.Vertex) (y : K.flip.Vertex)
      (c : Con T (C.Between x.val y.val) x.val y.val) : C.G.Cross B.span x.val y.val := by
    have lo : C.G.z x.val = 0 := K.height (.inl x)
    have hi : C.G.z y.val = B.span := K.height (.inr y)
    have pos := K.pos
    obtain ⟨w,t⟩ := C.walk (fun _ h => h.1) c
    apply Triad.Graph.trim w (w.through lo hi)
    intro i l
    rw [← w.level i l]
    rcases (t i l).2 with eq|eq|j
    · rw [eq]; exact ⟨fun _ => rfl,by intro; omega⟩
    · rw [eq]; exact ⟨by intro; omega,fun _ => rfl⟩
    exact ⟨by intro; omega,by intro; omega⟩
  rcases p with p|p <;> rcases q with q|q
  · left; apply congrArg Sum.inl; apply Quotient.sound
    change C.G.Avoid B.span p.val q.val
    obtain ⟨w,t⟩ := C.walk (fun _ h => h.1) u
    refine ⟨w,?_,?_,?_⟩
    · rw [← w.level _ (Nat.zero_le _),w.start]; exact K.height (.inl p)
    · rw [← w.level _ (Nat.le_refl _),w.finish]; exact K.height (.inl q)
    intro i l
    rw [← w.level i l]
    rcases (t i l).2 with eq|eq|j
    · rw [eq,K.height]; exact K.pos
    · rw [eq,K.height]; exact K.pos
    exact j.2
  · exact .inr ⟨p,q,rfl,rfl,cross p q u⟩
  · exact .inr ⟨q,p,rfl,rfl,cross q p
      (u.rev.mono fun _ h => ⟨h.1,h.2.elim (fun g => .inr (.inl g)) (fun v => v.elim Or.inl (fun j => .inr (.inr j)))⟩)⟩
  left; apply congrArg Sum.inr; apply Quotient.sound
  change (C.G.flip B.span).Avoid B.span p.val q.val
  obtain ⟨w,t⟩ := C.walk (fun _ h => h.1) u
  refine ⟨w.flip,?_,?_,?_⟩
  · change B.span - w.t.z 0 = 0
    rw [← w.level _ (Nat.zero_le _),w.start,K.height]; exact Int.sub_self _
  · change B.span - w.t.z w.t.n = 0
    rw [← w.level _ (Nat.le_refl _),w.finish,K.height]; exact Int.sub_self _
  intro i l
  change i ≤ w.t.n at l
  change B.span - w.t.z i < B.span
  rw [← w.level i l]
  have pos := K.pos
  rcases (t i l).2 with eq|eq|j
  · rw [eq,K.height]; change B.span - B.span < B.span; omega
  · rw [eq,K.height]; change B.span - B.span < B.span; omega
  omega

variable {o : K.Hue} (R : Triad.Tree.Root K.F o)
def Front (n : Nat) (b : Bool) (x : T.V) :=
  K.mem x ∧ ∃ p : K.Point, R.depth (K.image p) ≤ n ∧ (R.depth (K.image p) = n → p.isRight = b) ∧
    Con T (C.Between (K.node p).val (K.node p).val) (K.node p).val x

theorem frontStep {m : Nat} {c : Bool} (f : C.Front K R n b x) (e : Edge T x y)
    (l : B.clear c y) (nm : n ≤ m) (bc : n=m → b=c) : C.Front K R m c y := by
  obtain ⟨hx,p,le,t,u⟩ := f
  have hy : K.mem y :=
    (K.whole _ _ ⟨(C.walk (fun _ => id) (Con.push (Con.start ((C.inside _).mpr
      (K.range ⟨x,hx⟩))) e l.1)).choose⟩).mp hx
  refine ⟨hy,?_⟩
  rcases K.classify ⟨y,hy⟩ with g|⟨q,eq⟩
  · exact ⟨p,by omega,fun z => (t (by omega)).trans (bc (by omega)),.push u e ⟨l.1,.inr (.inr g)⟩⟩
  have ey : y = (K.node q).val := congrArg Subtype.val eq
  have qc : q.isRight = c := by
    have a := C.here K q
    rw [← ey] at a
    have v := l.2
    cases h : q.isRight <;> cases c <;> rw [h] at a <;> first | rfl | exact False.elim (v a)
  have d : R.depth (K.image q) ≤ m := by
    have h := C.near K p q (Con.push (u.mono (by
      rintro i ⟨r,(g|g|g)⟩
      · exact ⟨r,.inl g⟩
      · exact ⟨r,.inl g⟩
      exact ⟨r,.inr (.inr g)⟩)) (ey ▸ e) ⟨ey ▸ l.1,.inr (.inl rfl)⟩)
    rcases h with h|h
    · rw [← h]; omega
    have ne := K.opposite h
    have lt : R.depth (K.image p) < m := by
      by_cases a : R.depth (K.image p) = m
      · have k := (t (by omega)).trans ((bc (by omega)).trans qc.symm)
        cases p <;> cases q <;> exact False.elim (ne k)
      omega
    have := R.step h
    omega
  refine ⟨q,d,fun _ => qc,?_⟩
  rw [ey]
  exact .start ⟨ey ▸ l.1,.inl rfl⟩

theorem lower (r : K.Point) (eq : K.image r = o) (v : Paint B (K.node r).val n b x) :
    C.Front K R n b x := by
  induction v with
  | @start b h =>
    refine ⟨(K.node r).property,r,by rw [eq,R.zero]; omega,?_,.start ⟨h.1,.inl rfl⟩⟩
    intro _
    have k := C.here K r
    cases e : r.isRight <;> cases b <;> rw [e] at k <;> first | rfl | exact False.elim (h.2 k)
  | stay _ e h ih => exact C.frontStep K R ih e h (Nat.le_refl _) (fun _ => rfl)
  | flip _ e h ih => exact C.frontStep K R ih e h (by omega) (by intro; omega)

theorem best (r p : K.Point) (eq : K.image r = o) :
    Best B (K.node r).val (R.depth (K.image p)) p.isRight (K.node p).val := by
  refine ⟨C.upper K r (eq.symm ▸ R.path (K.image p)) p rfl,?_⟩
  intro m v
  obtain ⟨_,q,u,_,g⟩ := C.lower K R r eq v
  have h : K.node p = K.node q := by
    rcases g.fin.2 with h|h|h
    · exact Subtype.ext h
    · exact Subtype.ext h
    exact False.elim (K.rim p h)
  rw [K.node_inj _ _ h]
  exact u

end Return.Graph.Frame

/-! ## Obtaining rigidity by minimizing a family on which the first label varies -/

namespace Triad.Affine
variable {V M : Type} {n : Nat} {E : V → V → Prop} {D : Domain V M}
  {W : Marks D n} {S : MapN V n → Prop} {o : Op V}

/-- Every closed test P which accepts the pair, or accepts the trace
    against one fixed point of U, accepts all of U. -/
def Rigid (E : V → V → Prop) (w : Special o) (x y : V) :=
  ∃ U : V → Prop, U x ∧ U y ∧ ∀ P, Closed (Poly E) P →
    (P x ∧ P y ∨ ∃ a, U a ∧ ∀ z, U z → P (w.trace a z)) → ∀ z, U z → P z

theorem Rigid.same (w : Special o) (x : V) : Rigid E w x x := by
  refine ⟨(· = x),rfl,rfl,?_⟩
  rintro P _ (⟨t,_⟩|⟨a,rfl,u⟩) z rfl
  · exact t
  have k := u z rfl
  rw [← w.wnu _ _ ⟨0,o.pos⟩,show pulse (⟨0,o.pos⟩ : Fin o.n) z z = fun _ => z by
    funext i; simp [pulse],o.idem] at k
  exact k

/-- Minimize for a nonconstant first label. This avoids needing a
    generation theorem for the chosen affine quotient. -/
theorem Marks.Lifted.rigidPair (L : W.Lifted E S) (d : D.Divisor (Poly E))
    (finite : Listed V) (ho : Poly E o) (w : Special o) :
    ∃ s t, S s ∧ S t ∧ (W.label s).1 ≠ (W.label t).1 ∧ ∀ v, Rigid E w (s v) (t v) := by
  let P := fun R : MapN V n → Prop =>
    Sub E R ∧ ∃ s t, R s ∧ R t ∧ (W.label s).1 ≠ (W.label t).1
  obtain ⟨m,h⟩ := d.nontrivial
  obtain ⟨x,hx,ex⟩ := L.onto (m,m)
  obtain ⟨y,hy,ey⟩ := L.onto (D.g.zero,m)
  have f := ((Listed.fin n).maps finite (D.rep m)).maps finite (D.rep m)
  obtain ⟨R,⟨closed,s,t,rs,rt,ne⟩,sub,minimal⟩ := f.minimal P S
    ⟨L.closed,x,y,hx,hy,by rw [ex,ey]; exact h⟩
  refine ⟨s,t,sub _ rs,sub _ rt,ne,fun v => ?_⟩
  let U := fun x => ∃ a, R a ∧ a v = x
  refine ⟨U,⟨_,rs,rfl⟩,⟨_,rt,rfl⟩,?_⟩
  rintro Q cq good _ ⟨z,rz,rfl⟩
  let A := fun u => R u ∧ Q (u v)
  have ca : Sub E A := fun g hg a ha =>
    ⟨closed g hg a (fun i => (ha i).1),cq g hg _ (fun i => (ha i).2)⟩
  suffices P A from (minimal A this (fun _ l => l.1) z rz).2
  refine ⟨ca,?_⟩
  rcases good with g|⟨_,⟨a,ra,rfl⟩,inQ⟩
  · exact ⟨s,t,⟨rs,g.1⟩,⟨rt,g.2⟩,ne⟩
  let H := fun z : MapN V n => fun u => w.trace (a u) (z u)
  have act (z) (l : R z) : A (H z) ∧ W.label (H z) = W.label z := by
    refine ⟨⟨?_,inQ _ ⟨z,l,rfl⟩⟩,(L.exceptional d ho w (sub _ ra) (sub _ l)).2⟩
    let j : Fin o.n := ⟨0,o.pos⟩
    have eq : H z = compose o (pulse j a z) := by
      funext u
      rw [show H z u = _ from (w.wnu (a u) (z u) j).symm]
      unfold compose
      congr 1
      funext i
      unfold pulse
      split <;> rfl
    rw [eq]
    apply closed _ ho
    intro i
    unfold pulse
    split <;> assumption
  exact ⟨_,_,(act _ rs).1,(act _ rt).1,by rw [(act _ rs).2,(act _ rt).2]; exact ne⟩

end Triad.Affine

/-! ## Equal depths in the incidence tree give equal minimum costs -/

namespace Triad.Affine
variable {V : Type} {G : Graph V} {h : Int} {E : V → V → Prop} {o : Op V}
  {w : Special o} {x y : V} (K : G.Band h)
  {u : K.Hue} {t : K.Hue → K.Hue → K.Hue}
  (op : Tree.TraceOp K.F t) (R : Tree.Root K.F u)
  (center : ∀ b d, K.F u b → K.F b d → t u d = u)

theorem neighbor (rooted : Tree.Rooted K.F) (v : K.Hue) : ∃ a, K.F v a := by
  obtain ⟨T⟩ := rooted v
  have any : ∃ a : K.Hue, a ≠ v := by
    obtain ⟨a,ha⟩ := K.low
    obtain ⟨b,hb⟩ := K.flip.low
    cases v
    · exact ⟨.inr (K.flip.proj ⟨_,hb⟩),by intro e; cases e⟩
    · exact ⟨.inl (K.proj ⟨_,ha⟩),by intro e; cases e⟩
  obtain ⟨a,ne⟩ := any
  obtain ⟨c,f,_⟩ := (T.all a).first (Ne.symm ne)
  exact ⟨c,f.1⟩

include op center in
theorem equalRank (rooted : Tree.Rooted K.F) (rig : Rigid E w x y)
    {A : V → Prop} (ax : A x) (ay : A y) (X : Subtype A → K.Hue)
    (same : ∀ a b, (X a).isRight = (X b).isRight)
    (compatible : ∀ f, Poly E f → ∃ g : (Fin f.n → K.Hue) → K.Hue,
      (∀ a, g (fun _ => a) = a) ∧ (∀ a b, (∀ i, K.F (a i) (b i)) → K.F (g a) (g b)) ∧
      ∀ a : Fin f.n → Subtype A, ∃ h : A (f.f (fun i => (a i).val)),
        X ⟨_,h⟩ = g (fun i => X (a i)))
    (trace : ∀ a b : Subtype A, ∃ h : A (w.trace a.val b.val),
      X ⟨_,h⟩ = t (X a) (X b)) :
    R.depth (X ⟨x,ax⟩) = R.depth (X ⟨y,ay⟩) := by
  obtain ⟨U,ux,uy,gen⟩ := rig
  have cc (B) (cl : Tree.Closed K.F B) :
      Closed (Poly E) (fun v => ∃ h : A v, B (X ⟨v,h⟩)) := by
    intro f hf a ha
    obtain ⟨g,idg,poly,act⟩ := compatible f hf
    let v := fun i => (⟨_,(ha i).choose⟩ : Subtype A)
    obtain ⟨j,eq⟩ := act v
    exact ⟨j,eq.symm ▸ (cl _ g idg poly _ (fun i => (ha i).choose_spec) :
      B (g (fun i => X (v i))))⟩
  have inA (z) (hz : U z) : A z := (gen _ (cc (fun _ => True) (by intro _ _ _ _ _ _; trivial))
    (.inl ⟨⟨ax,trivial⟩,⟨ay,trivial⟩⟩) z hz).choose
  let Z := fun a : Subtype U => X ⟨_,inA a.val a.property⟩
  have sat : Tree.Saturated K.F t Z := by
    intro B cl a all b
    refine (gen _ (cc B cl) (.inr ⟨a.val,a.property,?_⟩) b.val b.property).choose_spec
    intro z hz
    obtain ⟨p,q⟩ := trace ⟨_,inA a.val a.property⟩ ⟨_,inA z hz⟩
    exact ⟨p,by rw [q]; exact all ⟨z,hz⟩⟩
  exact Tree.constant op R center Sum.isRight K.opposite Z (fun _ _ => same _ _)
    (fun _ => neighbor K rooted _) sat.shrink ⟨x,ux⟩ ⟨y,uy⟩

end Triad.Affine

namespace Return.Graph
open Triad.Affine
set_option maxHeartbeats 1200000
variable {T : Tree} {E : T.V → T.V → Prop} {o : Op T.V}

theorem matchedOfRigid (W : Pair T) (ho : Poly E o) (w : Special o)
    (all : ∀ i, i ≤ W.n → Rigid E w (W.pt i false) (W.pt i true))
    (make : ∀ B : Strip T, ∃ C : Frame B, Triad.Tree.Rooted C.G.Adj ∧
      ∀ f, Poly E f → Poly C.G.arc f) : Matched W := by
  intro B both
  obtain ⟨C,tree,send⟩ := make B
  obtain ⟨K,mem⟩ := C.band both
  have rooted := hueTree K tree
  obtain ⟨t,op,left,right⟩ := liftedTrace K (send o ho) w
  obtain ⟨a,ha⟩ := K.low
  obtain ⟨u,center⟩ := op.center rooted (.inl (K.proj ⟨a,ha⟩))
  obtain ⟨R⟩ := rooted u
  obtain ⟨r,eq⟩ := C.repPoint K u
  have best := C.best K R r
  refine ⟨(K.node r).val,?_⟩
  intro i l b good
  have m (e) := (mem _).mpr (good e).2
  have h (e) := (C.side _ _).mp (good e).1
  have tr {a b : T.V} (X : K.Side a) (Y : K.Side b) : K.Side (w.trace a b) := by
    let P : C.G.Poly o.n := ⟨o.pos,o.f,o.idem,send _ ho⟩
    rw [← w.wnu _ _ ⟨0,o.pos⟩]
    apply K.closed P
    intro j
    unfold pulse
    split <;> assumption
  cases b
  · have j (e) : K.Side (W.pt i e) := ⟨m e,h e⟩
    let p := fun e => (Sum.inl ⟨_,j e⟩ : K.Point)
    have same : R.depth (K.image (p false)) = R.depth (K.image (p true)) := by
      apply equalRank K op R center rooted (all i l) (j false) (j true)
        (fun x => .inl (K.proj x)) (fun _ _ => rfl)
      · intro f hf
        let P : C.G.Poly f.n := ⟨f.pos,f.f,f.idem,send _ hf⟩
        obtain ⟨g,idg,poly,a,_⟩ := K.descend P
        exact ⟨g,idg,poly,fun x => ⟨(K.act P x).property,(a x).symm⟩⟩
      exact fun x y => ⟨tr x.property y.property,left _ _ _ rfl⟩
    refine ⟨R.depth (K.image (p false)),?_⟩
    intro e
    cases e
    · exact best (p false) eq
    rw [same]; exact best (p true) eq
  have j (e) : K.flip.Side (W.pt i e) := by
    refine ⟨m e,?_⟩
    change B.span - C.G.z (W.pt i e) = 0
    rw [h]; exact Int.sub_self _
  let p := fun e => (Sum.inr ⟨_,j e⟩ : K.Point)
  have same : R.depth (K.image (p false)) = R.depth (K.image (p true)) := by
    apply equalRank K op R center rooted (all i l) (j false) (j true)
      (fun x => .inr (K.flip.proj x)) (fun _ _ => rfl)
    · intro f hf
      let P : C.G.Poly f.n := ⟨f.pos,f.f,f.idem,send _ hf⟩
      obtain ⟨g,idg,poly,_,a⟩ := K.descend P
      exact ⟨g,idg,poly,fun x => ⟨(K.flip.act (P.flip B.span) x).property,(a x).symm⟩⟩
    intro x y
    refine ⟨?_,right _ _ _ rfl⟩
    let P : C.G.Poly o.n := ⟨o.pos,o.f,o.idem,send _ ho⟩
    rw [← w.wnu _ _ ⟨0,o.pos⟩]
    apply K.flip.closed (P.flip B.span)
    intro k
    unfold pulse
    split
    · exact y.property
    exact x.property
  refine ⟨R.depth (K.image (p false)),?_⟩
  intro e
  cases e
  · exact best (p false) eq
  rw [same]; exact best (p true) eq
end Return.Graph

/-! ## Rooted trees and their level intervals as inputs to the return lemma -/

namespace Triad.Affine
open Tree
set_option maxHeartbeats 1200000
variable {V : Type} {G : Graph V} {r v : V} (R : Root G.Adj v) {o : Op V}

theorem ancestors (x : V) (i : Nat) :
    ∃ y, R.Under y x ∧ (i ≤ R.depth x → R.depth y = i) := by
  induction R.all x with
  | self => exact ⟨_,.self,by have := R.zero; omega⟩
  | @step a b _ e ih =>
    by_cases eq : i = R.depth b
    · exact ⟨_,.self,fun _ => eq.symm⟩
    obtain ⟨y,c,d⟩ := ih
    exact ⟨y,.step c e,fun _ => d (by have := e.2; omega)⟩

noncomputable def ancestor (x : V) (i : Nat) := (ancestors R x i).choose
theorem underAnc (x) (i) : R.Under (ancestor R x i) x := (ancestors R x i).choose_spec.1
theorem ancDepth (x) (i) (hi : i ≤ R.depth x) :
    R.depth (ancestor R x i) = i := (ancestors R x i).choose_spec.2 hi

theorem above {x : V} {i j} (le : i ≤ j) (l : j ≤ R.depth x) :
    R.Under (ancestor R x i) (ancestor R x j) := by
  rcases (underAnc R x i).compare (underAnc R x j) with a|a
  · exact a
  have p := a.le
  rw [ancDepth R _ _ l,ancDepth R _ _ (Nat.le_trans le l)] at p
  rw [a.same (by rw [ancDepth R _ _ l,ancDepth R _ _ (Nat.le_trans le l)]; omega)]
  exact .self

theorem adjAnc (x) (i) (hi : i < R.depth x) :
    G.Adj (ancestor R x i) (ancestor R x (i+1)) := by
  have a := ancDepth R x i (by omega)
  have b := ancDepth R x (i+1) hi
  have ne : ancestor R x i ≠ ancestor R x (i+1) := by intro e; rw [e] at a; omega
  obtain ⟨y,e,g⟩ := (above R (Nat.le_succ i) hi).first ne
  rw [← g.same (by exact e.2.trans ((congrArg Nat.succ a).trans b.symm))]
  exact e.1

noncomputable def view : Return.Graph.Tree where
  V := V
  v := v
  len := R.depth
  anc := ancestor R
  ht := G.z
  root x := (underAnc R x 0).level (R.all x) ((ancDepth R _ _ (Nat.zero_le _)).trans R.zero.symm)
  tip x := (underAnc R _ _).same (ancDepth R x _ (Nat.le_refl _))
  idx := ancDepth R
  pref x d j le l := ((underAnc R _ _).trans (underAnc R x d)).level (underAnc R x j)
    ((ancDepth R _ j (by rw [ancDepth R x d l]; exact le)).trans
      (ancDepth R x j (Nat.le_trans le l)).symm)
  unit x i l := by
    rcases adjAnc R x i l with h|h
    · exact .inl (G.rise h)
    have := G.rise h
    right; omega

theorem translates (x y) : G.Adj x y ↔ Return.Graph.Edge (view R) x y := by
  have f {x y} (h : R.Child x y) : Return.Graph.Down (view R) x y :=
    ⟨h.2,(underAnc R y (R.depth x)).level h.under (ancDepth R _ _ (by have := h.2; omega))⟩
  have g {x y} (h : Return.Graph.Down (view R) x y) : G.Adj x y := by
    have a : R.depth y = R.depth x + 1 := h.1
    have b : ancestor R y (R.depth x) = x := h.2
    have c := adjAnc R y (R.depth x) (by omega)
    rw [b,← a,show ancestor R y (R.depth y) = y from (view R).tip y] at c
    exact c
  exact ⟨fun e => (R.direction e).imp f f,fun e => e.elim g (fun h => R.symm (g h))⟩

theorem frames (tree : Rooted G.Adj) (B : Return.Graph.Strip (view R)) :
    ∃ C : Return.Graph.Frame B, Rooted C.G.Adj ∧ ∀ f, Poly G.arc f → Poly C.G.arc f := by
  let z := fun x => Return.Graph.height (view R) B.s x - B.a
  by_cases b : B.s = true
  · let J : Graph V := ⟨G.arc,z,by
      intro x y e
      have := G.rise e
      simp only [z,Return.Graph.height,b,ite_true]
      change G.z y - B.a = G.z x - B.a + 1
      omega⟩
    exact ⟨⟨J,fun _ => rfl,translates R⟩,tree,fun _ => id⟩
  let J : Graph V := ⟨fun x y => G.arc y x,z,by
    intro x y e
    have := G.rise e
    simp only [z,Return.Graph.height,b]
    change -G.z y - B.a = -G.z x - B.a + 1
    omega⟩
  have eq : J.Adj = G.Adj := funext fun _ => funext fun _ => propext or_comm
  exact ⟨⟨J,fun _ => rfl,fun x y => or_comm.trans (translates R x y)⟩,eq.symm ▸ tree,
    fun _ p x y e => p y x e⟩

end Triad.Affine

/-! ## A simultaneous return cannot occur on two distinct branches -/

namespace Triad.Affine
open Tree
set_option maxHeartbeats 1200000
variable {V : Type} {G : Graph V} {r v : V} {o : Op V}

/-- Two aligned rigid walks from v, disjoint at every positive time,
    cannot both end at depth at most the depth of v for any fixed rooting. -/
theorem outer (tree : Rooted G.Adj) (ho : Poly G.arc o) (w : Special o) (H : Root G.Adj r)
    (m : Nat) (pos : 0 < m) (p : Nat → Bool → V) (start : ∀ b, p 0 b = v)
    (step : ∀ i, i < m → ∀ b, G.Adj (p i b) (p (i+1) b))
    (alone : ∀ i, 0 < i → i ≤ m → p i true ≠ p i false)
    (sync : ∀ i, i ≤ m → ∀ b, G.z (p i b) = G.z (p i false))
    (rig : ∀ i, i ≤ m → Rigid G.arc w (p i false) (p i true))
    (le : ∀ b, H.depth (p m b) ≤ H.depth v) : False := by
  have first (b) : G.Adj v (p 1 b) := by simpa only [start] using step 0 pos b
  have down : ∃ b, H.Child v (p 1 b) := by
    rcases H.direction (first true) with h|h
    · exact ⟨_,h⟩
    rcases H.direction (first false) with g|g
    · exact ⟨_,g⟩
    exact False.elim (alone 1 (by decide) pos (h.parent g))
  obtain ⟨b,child⟩ := down
  have hit : ∃ i, i ≤ m ∧ 0 < i ∧ ∃ e, p i e = v := by
    apply Classical.byContradiction
    intro no
    have deep (i) (l : 0 < i) (u : i ≤ m) : H.Under v (p i b) := by
      induction i with
      | zero => omega
      | succ i ih =>
        by_cases k : i = 0
        · subst i; exact child.under
        have c := ih (by omega) (by omega)
        rcases H.direction (step i u b) with f|f
        · exact .step c f
        exact (c.prev f).resolve_left (fun eq => no ⟨_,by omega,by omega,b,eq.symm⟩)
    have c := deep _ pos (Nat.le_refl _)
    exact no ⟨m,Nat.le_refl _,pos,b,(c.same (Nat.le_antisymm c.le (le b))).symm⟩
  obtain ⟨n,nm,⟨pn,e,eq⟩,no⟩ := Return.first (fun i => 0 < i ∧ ∃ e, p i e = v) hit
  obtain ⟨R⟩ := tree v
  let W : Return.Graph.Pair (view R) :=
    ⟨n,p,pn,start,fun i h f => (translates R _ _).mp (step i (by omega) f),
      alone _ (by decide) pos,fun i l u f he => no _ u ⟨l,f,he⟩,
      fun i h => sync i (by omega),
      (sync n nm e).symm.trans (congrArg G.z eq)⟩
  have ma := Return.Graph.matchedOfRigid W ho w (fun i l => rig _ (Nat.le_trans l nm)) (frames R tree)
  have iff : p n false = v ↔ p n true = v := Return.Graph.together W ma
  apply alone n pn nm
  cases e
  · exact (iff.mp eq).trans eq.symm
  exact eq.trans (iff.mpr eq).symm

end Triad.Affine

/-! ## Realizing the affine action on a new subalgebra of neighbours -/

namespace Triad.Affine
set_option maxHeartbeats 1200000
variable {V M : Type} {n : Nat} {E : V → V → Prop} {D : Domain V M}
  {W : Marks D n} {S : MapN V n → Prop} {x y : Fin n → V}

def Active (E : V → V → Prop) (v : V) :=
  ∃ (M : Type) (D : Domain V M), D.Divisor (Poly E) ∧ D.Minimal (Poly E) ∧
    ((∀ a, D.B a → E v a) ∨ (∀ a, D.B a → E a v))

/-- Keep the same abstract action while realizing it on a different
    subalgebra. The term witnessing subtraction transfers as well. -/
theorem Domain.relocate (d : D.Divisor (Poly E)) (Q : Domain V M) (eq : Q.g = D.g)
    (lift : ∀ o, Poly E o → ∀ F : D.Action o, ∃ H : Q.Action o, H.f = F.f) :
    Q.Divisor (Poly E) := by
  refine ⟨by rw [eq]; exact d.nontrivial,?_,?_,?_⟩
  · intro o ho
    obtain ⟨f⟩ := d.linear o ho
    exact ⟨(lift _ ho f).choose⟩
  · intro U hu
    rw [eq]
    apply d.small U
    intro o ho a ha
    obtain ⟨f⟩ := d.linear o ho
    obtain ⟨g,p⟩ := lift _ ho f
    let b := fun i => Q.rep (D.q (a i))
    have e : (fun i => Q.q (b i)) = (fun i => D.q (a i)) := funext fun i => Q.section_eq _
    have keep := hu o ho b (fun i => ⟨Q.inside _,(Q.section_eq (D.q (a i))).symm ▸ (ha i).2⟩)
    rw [g.descends b (fun _ => Q.inside _),p,e] at keep
    rwa [f.descends _ (fun i => (ha i).1)]
  obtain ⟨t,ht,sub⟩ := d.malcev
  refine ⟨t,ht,?_⟩
  intro a ha
  let b := fun i => D.rep (Q.q (a i))
  have law (s : Term V (Fin 3)) (u : s.uses (Poly E)) :
      let X := s.eval (fun o => o.f) a
      let Y := s.eval (fun o => o.f) b
      Q.B X ∧ D.B Y ∧ Q.q X = D.q Y := by
    induction s with
    | var i => exact ⟨ha i,D.inside _,(D.section_eq _).symm⟩
    | app o args ih =>
      obtain ⟨f⟩ := d.linear _ u.1
      obtain ⟨g,p⟩ := lift _ u.1 f
      have h := fun i => ih i (u.2 i)
      refine ⟨g.closed _ (fun i => (h i).1),f.closed _ (fun i => (h i).2.1),?_⟩
      simp only [Term.eval]
      rw [g.descends _ (fun i => (h i).1),f.descends _ (fun i => (h i).2.1),p]
      exact congrArg f.f (funext fun i => (h i).2.2)
  rw [(law t ht).2.2,sub b (fun _ => D.inside _),eq]
  simp only [b,D.section_eq]

namespace Marks.Lifted
variable (L : W.Lifted E S) (d : D.Divisor (Poly E))
include L d

theorem keepsFirst (nz : ¬ W.Wide S x) {a b} (ha : S a) (hb : S b) (same : a x = b x) :
    (W.label a).1 = (W.label b).1 := by
  have m : W.Moves S x (D.g.diff (W.label b) (W.label a)) := L.transfer d ha hb same
  have e : D.g.add (W.label b).1 (D.g.neg (W.label a).1) = D.g.zero :=
    Classical.byContradiction fun ne => nz (L.wide_of d m ne)
  have g := D.g.sub_add (W.label b).1 (W.label a).1
  rwa [e,D.g.left] at g

theorem keepsSecond (nz : ¬ W.Vertical S y) {a b} (ha : S a) (hb : S b)
    (same : a y = b y) (f : (W.label a).1 = (W.label b).1) :
    (W.label a).2 = (W.label b).2 := by
  have m : W.Moves S y (D.g.diff (W.label b) (W.label a)) := L.transfer d ha hb same
  rw [Group.diff,f,D.g.inv] at m
  have e : D.g.add (W.label b).2 (D.g.neg (W.label a).2) = D.g.zero :=
    Classical.byContradiction fun ne => nz (L.vertical_of d m ne)
  have g := D.g.sub_add (W.label b).2 (W.label a).2
  rwa [e,D.g.left] at g

theorem active (finite : Listed V) (l : W.Vertical S x) (nz : ¬ W.Wide S x)
    (next : ¬ W.Vertical S y) (edge : Edge E x y ∨ Edge E y x) {s} (hs : S s) :
    Active E (s x) := by
  classical
  let H := fun a => S a ∧ a x = s x
  let U := fun v => ∃ a, H a ∧ a y = v
  let q := fun v => if h : U v then (W.label h.choose).2 else D.g.zero
  have eval {a} (ha : H a) : q (a y) = (W.label a).2 := by
    have h : U (a y) := ⟨a,ha,rfl⟩
    rw [show q (a y) = _ from dite_eq_left h]
    obtain ⟨u,v⟩ := h.choose_spec
    exact L.keepsSecond d next u.1 ha.1 v (L.keepsFirst d nz u.1 ha.1 (u.2.trans ha.2.symm))
  have onto : ∀ m, ∃ v, U v ∧ q v = m := by
    intro m
    obtain ⟨a,t,f,g⟩ := l (D.g.add m (D.g.neg (W.label s).2)) s hs
    have h : H a := ⟨t,f.symm⟩
    exact ⟨_,⟨_,h,rfl⟩,(eval h).trans ((congrArg Prod.snd g).trans (D.g.sub_add _ _))⟩
  let A : Domain V M := ⟨D.g,U,q,onto⟩
  have action (o) (ho : Poly E o) (F : D.Action o) (a) (ha : ∀ i : Fin o.n, U (a i)) :
      U (o.f a) ∧ q (o.f a) = F.f (fun i => q (a i)) := by
    let b := fun i => (ha i).choose
    have h (i) : H (b i) ∧ b i y = a i := (ha i).choose_spec
    have m : H (compose o b) := ⟨L.closed _ ho _ (fun i => (h i).1.1),
      (congrArg o.f (funext fun i => (h i).1.2)).trans (o.idem _)⟩
    have e : compose o b y = o.f a := congrArg o.f (funext fun i => (h i).2)
    refine ⟨⟨_,m,e⟩,?_⟩
    rw [← e,eval m,L.act d F (fun i => (h i).1.1)]
    exact congrArg F.f (funext fun i => ((h i).2 ▸ (eval (h i).1).symm))
  have cl : Closed (Poly E) U := fun o ho a ha => (action o ho (Classical.choice (d.linear o ho)) a ha).1
  obtain ⟨B,⟨closed,cov⟩,sub,minimal⟩ := finite.minimal (fun B => Closed (Poly E) B ∧ A.Covers B)
    U ⟨cl,onto⟩
  let Q : Domain V M := ⟨D.g,B,q,cov⟩
  have dq := Domain.relocate d Q rfl (by
    intro o ho F
    exact ⟨⟨F.f,closed _ ho,fun a ha => (action _ ho F _ (fun i => sub _ (ha i))).2,
      F.additive⟩,rfl⟩)
  refine ⟨M,Q,dq,⟨fun C f t => minimal C ⟨f,t⟩⟩,?_⟩
  rcases edge with g|g
  · left
    intro v hv
    obtain ⟨a,⟨ha,f⟩,rfl⟩ := sub v hv
    rw [← f]; exact (L.solution a ha).2 _ _ g
  right
  intro v hv
  obtain ⟨a,⟨ha,f⟩,rfl⟩ := sub v hv
  rw [← f]; exact (L.solution a ha).2 _ _ g

end Marks.Lifted
end Triad.Affine

/-! ## Forcing an active vertex farther from the root -/

namespace Triad.Affine
open Tree
set_option maxHeartbeats 1200000
variable {V M : Type} {n : Nat} {E : V → V → Prop} {D : Domain V M}
  {W : Marks D n} {S : MapN V n → Prop} {o : Op V}

theorem Marks.Lifted.route (L : W.Lifted E S) (d : D.Divisor (Poly E))
    (minimal : D.Minimal (Poly E)) (finite : Listed V) :
    ∃ (m : Nat) (p : Nat → Fin n → V), p 0 = W.X ∧
      (∀ i, i < m → Edge E (p i) (p (i+1)) ∨ Edge E (p (i+1)) (p i)) ∧
      (∀ i, i ≤ m → ¬ W.Wide S (p i)) ∧
      ∀ s, S s → Active E (s (p m)) := by
  let A := fun x => ∃ (m : Nat) (p : Nat → Fin n → V), p 0 = W.X ∧
    (∀ i, i < m → Edge E (p i) (p (i+1)) ∨ Edge E (p (i+1)) (p i)) ∧
    (∀ i, i ≤ m → ¬ W.Wide S (p i)) ∧ p m = x
  have aux (v) (path : Path E S W.X v) :
      (∃ x, A x ∧ ∀ s, S s → Active E (s x)) ∨
      A v ∧ W.Vertical S v ∧ ¬ W.Wide S v := by
    induction path with
    | start h =>
      have l := L.atX d minimal
      exact .inr ⟨⟨0,fun _ => W.X,rfl,by intros; omega,fun _ _ => L.incompatible h l,rfl⟩,
        l,L.incompatible h l⟩
    | @next x y _ edge hy ih =>
      rcases ih with ok|⟨a,l,k⟩
      · exact .inl ok
      by_cases j : W.Vertical S y
      · have u := L.incompatible hy j
        refine .inr ⟨?_,j,u⟩
        obtain ⟨m,p,f,g,h,rfl⟩ := a
        let q := fun i => if i ≤ m then p i else y
        have before (i) (e : i ≤ m) : q i = p i := ite_eq_left e
        have last : q (m+1) = y := ite_eq_right (by omega)
        refine ⟨m+1,q,(before 0 (Nat.zero_le _)).trans f,?_,?_,last⟩
        · intro i t
          rw [before _ (by omega)]
          by_cases e : i = m
          · rw [e,last]; exact edge
          rw [before _ (by omega)]; exact g _ (by omega)
        intro i t
        unfold q
        split
        · exact h _ (by assumption)
        exact u
      exact .inl ⟨x,a,fun _ hs => L.active d finite l k j edge hs⟩
  obtain ⟨_,⟨m,p,f,g,h,rfl⟩,ok⟩ := (aux W.Y (L.connected d)).resolve_right
    (fun a => a.2.2 (L.atY d minimal))
  exact ⟨m,p,f,g,h,ok⟩

theorem deepest {G : Graph V} (tree : Rooted G.Adj) {v : V} (act : Active G.arc v) :
    ∃ (H : Root G.Adj v) (x : V), Active G.arc x ∧
      ∀ y, Active G.arc y → H.depth y ≤ H.depth x := by
  obtain ⟨H⟩ := tree v
  obtain ⟨i,_,⟨x,a,e⟩,no⟩ := Return.first
    (fun i => ∃ x, Active G.arc x ∧ H.bound - H.depth x = i) (hi:=H.bound)
    ⟨_,Nat.sub_le _ _,v,act,rfl⟩
  refine ⟨H,x,a,?_⟩
  intro y b
  have := H.le y
  have := H.le x
  exact Nat.le_of_not_gt fun h => no (H.bound - H.depth y) (by omega) ⟨y,b,rfl⟩

theorem impossible {G : Graph V} (tree : Rooted G.Adj) (finite : Listed V)
    (ho : Poly G.arc o) (w : Special o) {r v : V} (H : Root G.Adj r)
    (act : Active G.arc v) (maximal : ∀ y, Active G.arc y → H.depth y ≤ H.depth v) : False := by
  obtain ⟨M,D,d,minimal,side⟩ := act
  obtain ⟨n,⟨W⟩⟩ := Marks.exists_marks D finite
  obtain ⟨S,L⟩ := W.lift G.arc finite
  obtain ⟨m,p,start,step,all,active⟩ := L.route d minimal finite
  obtain ⟨s,t,hs,ht,ne,rig⟩ := L.rigidPair d finite ho w
  let a : Bool → MapN V n := fun b => if b then s else t
  have ass (b) : S (a b) := by cases b; exact ht; exact hs
  let q : Nat → Bool → V
    | 0, _ => v
    | i+1, b => a b (p i)
  have rise (i) (l : i < m+1) :
      (∀ b, G.arc (q i b) (q (i+1) b)) ∨ (∀ b, G.arc (q (i+1) b) (q i b)) := by
    cases i with
    | zero =>
      have good (b) : D.B (q 1 b) := by
        change D.B (a b (p 0))
        rw [start]
        exact (W.sum d _ (L.solution _ (ass b))).1
      exact side.imp (fun h b => h _ (good b)) (fun h b => h _ (good b))
    | succ i =>
      exact (step i (by omega)).imp (fun h b => (L.solution _ (ass b)).2 _ _ h)
        (fun h b => (L.solution _ (ass b)).2 _ _ h)
  apply outer (v:=v) tree ho w H (m+1) (by omega) q (fun _ => rfl)
  · intro i l b
    exact (rise i l).imp (fun h => h b) (fun h => h b)
  · intro i l u e
    cases i with
    | zero => omega
    | succ i => exact ne (L.keepsFirst d (all i (by omega)) hs ht e)
  · intro i l b
    induction i with
    | zero => rfl
    | succ i ih =>
      have g := ih (by omega)
      rcases rise i l with h|h
      · rw [G.rise (h b),G.rise (h false),g]
      have := G.rise (h b)
      have := G.rise (h false)
      omega
  · intro i _
    cases i with
    | zero => exact Rigid.same w v
    | succ i =>
      obtain ⟨U,u,v,g⟩ := rig (p i)
      exact ⟨U,v,u,fun P c h => g P c (h.imp And.symm id)⟩
  exact fun b => maximal _ (active _ (ass b))

/-- No bound on the number of leaves. The two arguments supplied
    externally are exactly the two arguments of the triad theorem. -/
theorem p18 (divisor : FiniteDivisorTheorem V) (wnu : SpecialWNUTheorem V)
    (finite : Listed V) (E : V → V → Prop) (direction : ∀ x y, E x y → ¬ E y x)
    (tree : Rooted (undirected E))
    (tay : ∃ o, Poly E o ∧ Taylor o) : MeetSD (Poly E) := by
  obtain ⟨z,rise⟩ := levels E direction tree
  let G : Graph V := ⟨E,z,fun e => rise e⟩
  obtain ⟨o,ho,⟨w⟩⟩ := wnu finite E tay
  apply Classical.byContradiction
  intro failure
  obtain ⟨M,D,n,W,S,d,minimal,L,_⟩ := minimalLift divisor finite E tay failure
  obtain ⟨_,_,_,_,_,a⟩ := L.route d minimal finite
  obtain ⟨s,h,_⟩ := L.onto D.g.origin
  obtain ⟨H,x,hx,hi⟩ := deepest (G:=G) tree (a s h)
  exact impossible (G:=G) tree finite ho w H hx hi

#check p18
#print axioms p18
end Triad.Affine

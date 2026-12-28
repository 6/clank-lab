import Speed.Bridge

namespace Forest
open T

variable {a b c d e u : Board} {i j m n x y : Nat} {t : T} {f : Bool}

theorem At.flip (g : At b c d x i j) : At b d c x j i := by
  obtain ⟨g,l,r,h,k⟩ := g
  exact ⟨⟨fun s => (g.cover s).trans or_comm,fun _ v w => g.disjoint _ w v,
    g.right,g.left,fun _ _ _ v w p q => g.apart _ _ _ w v q p,g.rt,g.lt⟩,h,k,l,r⟩

theorem At.unique (g : At b c d x i j) (l : c.live m) (r : b.row m x) : m = i := by
  obtain ⟨s,_,_,v⟩ := g.1.lt
  exact (v m l r).trans (v i g.2.1 g.2.2.1).symm

theorem At.left (g : At b c d x i j) (l : c.live m) :
    c.row m y ↔ b.row m y ∧ y ≠ x := (g.1.left m l).2 y

theorem At.up (g : At b c d x i j) (l : c.live m) : b.live m := (g.1.left m l).1

theorem At.mk (v : ∀ r, b.live r ↔ c.live r ∨ d.live r)
    (dis : ∀ r, c.live r → d.live r → False)
    (l : Incl c (b.take x)) (r : Incl d (b.take x)) (s : Apart c d)
    (li : c.live i) (ri : b.row i x) (lj : d.live j) (rj : b.row j x)
    (ui : ∀ z, c.live z → b.row z x → z = i)
    (uj : ∀ z, d.live z → b.row z x → z = j) : At b c d x i j :=
  ⟨⟨v,dis,l,r,s,⟨i,li,ri,ui⟩,⟨j,lj,rj,uj⟩⟩,li,ri,lj,rj⟩

def unionIn (b c d : Board) : Board := ⟨fun i => c.live i ∨ d.live i,b.row⟩

-- Slide the outer attachment past the inner cut, keeping its endpoints.
theorem At.rotate (g : At b c d x i j) (h : At c e u y m n) (l : e.live i) :
    ∃ a, At b a u y m n ∧ At a e d x i j := by
  have em := h.2.1
  have un := h.flip.2.1
  have cm := h.up em
  have dj := g.flip.2.1
  have ry := g.left cm |>.mp h.2.2.1
  have noY : ∀ r, d.live r → ¬b.row r y := by
    intro r v w
    exact g.1.apart _ _ _ cm v h.2.2.1 (g.flip.left v |>.mpr ⟨w,ry.2⟩)
  have noX : ∀ r, u.live r → ¬b.row r x := by
    intro r v w
    have eq := g.unique (h.flip.up v) w
    subst r
    exact h.1.disjoint _ l v
  let a := unionIn (b.take y) e d
  have le : Incl e (a.take x) := by
    intro r v
    refine ⟨.inl v,fun z => ?_⟩
    change e.row r z ↔ (b.row r z ∧ z ≠ y) ∧ z ≠ x
    rw [h.left v,g.left (h.up v)]
    exact ⟨fun ⟨⟨r,s⟩,t⟩ => ⟨⟨r,t⟩,s⟩,fun ⟨⟨r,s⟩,t⟩ => ⟨⟨r,t⟩,s⟩⟩
  have ld : Incl d (a.take x) := by
    intro r v
    refine ⟨.inr v,fun z => ?_⟩
    change d.row r z ↔ (b.row r z ∧ z ≠ y) ∧ z ≠ x
    rw [g.flip.left v]
    refine ⟨fun w => ⟨⟨w.1,?_⟩,w.2⟩,fun w => ⟨w.1.1,w.2⟩⟩
    rintro rfl
    exact noY r v w.1
  refine ⟨a,At.mk ?_ ?_ ?_ ?_ ?_ (.inl em) ry.1 un
    ((g.left (h.flip.up un)).mp h.flip.2.2.1).1 ?_ ?_,
    At.mk (fun _ => Iff.rfl) (fun _ v w => g.1.disjoint _ (h.up v) w) le ld ?_
      l ⟨g.2.2.1,Ne.symm ry.2⟩ dj ⟨g.flip.2.2.1,Ne.symm ry.2⟩
      (fun _ v w => g.unique (h.up v) w.1) (fun _ v w => g.flip.unique v w.1)⟩
  · intro r
    change b.live r ↔ (e.live r ∨ d.live r) ∨ u.live r
    rw [g.1.cover,h.1.cover,or_assoc,or_assoc,or_comm (a := u.live r)]
  · rintro r (v|v) w
    · exact h.1.disjoint _ v w
    · exact g.1.disjoint _ (h.flip.up w) v
  · rintro r (v|v)
    · exact ⟨g.up (h.up v),fun _ => Iff.rfl⟩
    · exact ⟨g.flip.up v,fun _ => Iff.rfl⟩
  · intro r v
    refine ⟨g.up (h.flip.up v),fun z => ?_⟩
    change u.row r z ↔ b.row r z ∧ z ≠ y
    rw [h.flip.left v,g.left (h.flip.up v)]
    refine ⟨fun w => ⟨w.1.1,w.2⟩,fun w => ⟨⟨w.1,?_⟩,w.2⟩⟩
    rintro rfl
    exact noX r v w.1
  · rintro r s z (v|v) w r1 r2
    · have zx := (g.left (h.flip.up w) |>.mp ((h.flip.left w).mp r2).1).2
      exact h.1.apart _ _ _ v w ((le r v).2 z |>.mpr ⟨r1,zx⟩) r2
    · have cu := ((h.flip.left w).mp r2).1
      exact g.1.apart _ _ _ (h.flip.up w) v cu
        ((g.flip.left v).mpr ⟨r1.1,((g.left (h.flip.up w)).mp cu).2⟩)
  · rintro r (v|v) w
    · exact h.unique v ((g.left (h.up v)).mpr ⟨w,ry.2⟩)
    · exact (noY r v w).elim
  · exact fun _ v w => h.flip.unique v ((g.left (h.flip.up v)).mpr ⟨w,ry.2⟩)
  · exact fun _ _ _ v w p q => g.1.apart _ _ _ (h.up v) w ((h.left v).mp p).1 q

theorem Piece.live (p : Piece b i f t) : b.live i := by
  cases p with
  | tip s => exact (s.1 i).mpr rfl
  | add g _ _ => exact g.up g.2.1

def Positioned (b c d : Board) (i : Nat) (s t : T) :=
  ∃ x m n, At b c d x m n ∧ Piece c i true s ∧ Piece d n true t

theorem splitPiece {r s t : T} (cut : Cut r s t) (p : Piece b i true r) :
    ∃ c d, Positioned b c d i s t := by
  induction cut generalizing b i with
  | here =>
    cases p with
    | add g l r => exact ⟨_,_,_,_,_,g,l,r⟩
  | left _ ih =>
    cases p with
    | add g l r =>
      obtain ⟨e,u,x,m,n,h,v,w⟩ := ih l
      obtain ⟨a,g',h'⟩ := g.rotate h v.live
      exact ⟨a,u,_,m,n,g',.add h' v r,w⟩
  | right _ ih =>
    cases p with
    | add g l r =>
      obtain ⟨e,u,x,m,n,h,v,w⟩ := ih r
      obtain ⟨a,g',h'⟩ := g.flip.rotate h v.live
      exact ⟨a,u,_,m,n,g',.add h'.flip l v,w⟩

theorem assembleOK : Assemble := by
  intro b i t k p h
  induction h generalizing b i with
  | tip =>
    cases p with
    | tip s =>
      obtain ⟨x,r⟩ := s.2
      exact .leaf i x s.1 r
  | idle _ ih => exact (ih _ _ p).wait
  | join cut _ _ l r =>
    obtain ⟨_,_,_,_,_,g,v,w⟩ := splitPiece cut p
    exact .join g.1 (l _ _ v) (r _ _ w)

inductive Outer : Board → Nat → Board → (T → T) → Prop where
  | base {b : Board} {i : Nat} : Outer b i b id
  | step {a b c d : Board} {x i j : Nat} {t : T} {F : T → T} :
      At d b c x i j → Piece c j true t → Outer d i a F →
      Outer b i a (fun r => F (add r t))

variable {F : T → T} {s : T}

theorem Outer.close (o : Outer b i a F) (v : Piece b i true s) : Piece a i true (F s) := by
  induction o generalizing s with
  | base => exact v
  | step g p _ ih => exact ih (.add g v p)

theorem Outer.rotate (o : Outer b i a F) (l : Piece c i true s) (h : At b c d x i j) :
    ∃ z, At a z d x i j ∧ Piece z i true (F s) := by
  induction o generalizing c s with
  | base => exact ⟨_,h,l⟩
  | step g p _ ih =>
    obtain ⟨z,r,q⟩ := g.rotate h l.live
    exact ih (.add q l p) r

theorem position (v : Piece b i true t) (o : Outer b i a F) (e : Exterior F)
    (l : b.live m) : ∃ s, Piece a m true s ∧ Same (F t) s := by
  generalize eq : true = f' at v
  induction v generalizing a F with
  | @tip b i f s =>
    subst f
    obtain rfl := (s.1 m).mp l
    exact ⟨_,o.close (.tip s),fun _ => Iff.rfl⟩
  | @add b c d x i j f r t g p q il ir =>
    subst f
    rcases (g.1.cover m).mp l with v|v
    · exact il (.step g q o) (e.attach t) v rfl
    · obtain ⟨z,h,w⟩ := o.rotate p g
      obtain ⟨s,u,v⟩ := ir (.step h.flip w .base) (emptyExterior.attach (F r)) v rfl
      exact ⟨s,u,fun k => (e.move r t k).trans (v k)⟩

theorem orientOK : Orient := by
  intro b k h
  induction h with
  | leaf i x l r => exact ⟨i,tip,.tip ⟨l,⟨x,r⟩⟩,(enough tip).mono (Nat.zero_le _)⟩
  | @join b c d x k g _ _ il ir =>
    obtain ⟨i,l,v,_⟩ := g.lt
    obtain ⟨j,r,w,_⟩ := g.rt
    obtain ⟨_,_,p,u⟩ := il
    obtain ⟨_,_,q,t⟩ := ir
    obtain ⟨a,m,s⟩ := position p .base emptyExterior l
    obtain ⟨d,n,z⟩ := position q .base emptyExterior r
    exact ⟨i,add a d,.add ⟨g,l,v,r,w⟩ m n,.join .here ((s k).mp u) ((z k).mp t)⟩

end Forest

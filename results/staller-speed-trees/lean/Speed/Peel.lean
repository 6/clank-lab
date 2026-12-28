import Speed.Rotate
namespace Forest
open T

variable {a b c d : Board} {x y i j : Nat} {f : Bool} {s t : T}

def Only (b : Board) (i x : Nat) := ∀ r, b.live r → b.row r x → r = i

structure Toggle (b a : Board) (i x : Nat) (f : Bool) : Prop where
  live : ∀ r, b.live r ↔ a.live r
  rest : ∀ r, b.live r → ∀ z, z ≠ x → (b.row r z ↔ a.row r z)
  src : ∀ r, b.live r → (b.row r x ↔ r = i ∧ f = true)
  dst : ∀ r, a.live r → (a.row r x ↔ r = i ∧ (!f) = true)

theorem Toggle.slide (g : At b c d y i j) (q : Toggle b a i x f) :
    ∃ e, At a e d y i j ∧ Toggle c e i x f := by
  have li := g.2.1
  have lj := g.flip.2.1
  have ne (r) (l : d.live r) : r ≠ i := by
    rintro rfl
    exact g.1.disjoint _ li l
  have yx : y ≠ x := by
    rintro rfl
    exact ne j lj (((q.src j (g.flip.up lj)).mp g.flip.2.2.1).1)
  have rest (r) (v : d.live r) (z) : b.row r z ↔ a.row r z := by
    by_cases zx : z = x
    · subst z
      rw [q.src r (g.flip.up v),q.dst r ((q.live r).mp (g.flip.up v))]
      simp [ne r v]
    · exact q.rest r (g.flip.up v) z zx
  let e : Board := ⟨c.live,(a.take y).row⟩
  refine ⟨e,At.mk (fun r => (q.live r).symm.trans (g.1.cover r)) g.1.disjoint
    (fun r v => ⟨(q.live r).mp (g.up v),fun _ => Iff.rfl⟩) ?_ ?_
    li ((q.rest i (g.up li) y yx).mp g.2.2.1) lj ((rest _ lj _).mp g.flip.2.2.1)
    (fun _ v w => g.unique v ((q.rest _ (g.up v) y yx).mpr w))
    (fun _ v w => g.flip.unique v ((rest _ v _).mpr w)),⟨fun _ => Iff.rfl,?_,?_,?_⟩⟩
  · exact fun r v => ⟨(q.live r).mp (g.flip.up v),fun z =>
      (g.flip.left v).trans (and_congr (rest r v z) Iff.rfl)⟩
  · intro r s z v w l u
    have zx : z ≠ x := by
      rintro rfl
      exact ne s w ((q.src s (g.flip.up w)).mp ((g.flip.left w).mp u).1).1
    exact g.1.apart _ _ _ v w ((g.left v).mpr ⟨(q.rest _ (g.up v) _ zx).mpr l.1,l.2⟩) u
  · exact fun r v z zx => (g.left v).trans (and_congr (q.rest r (g.up v) z zx) Iff.rfl)
  · intro r v
    rw [g.left v,q.src _ (g.up v),and_iff_left (Ne.symm yx)]
  · intro r v
    change a.row r x ∧ x ≠ y ↔ _
    rw [q.dst _ ((q.live _).mp (g.up v)),and_iff_left (Ne.symm yx)]

theorem Piece.toggle (p : Piece b i f t) (q : Toggle b a i x f) :
    Piece a i (!f) t := by
  induction p generalizing a with
  | @tip b i f s =>
    have l := (s.1 i).mpr rfl
    have u := q.dst i ((q.live i).mp l)
    refine .tip ⟨fun r => (q.live r).symm.trans (s.1 r),?_⟩
    cases f
    · refine ⟨x,fun z => ⟨fun h => ?_,?_⟩⟩
      · by_cases zx : z = x
        · exact zx
        · exact (s.2 z ((q.rest _ l _ zx).mpr h)).elim
      · rintro rfl
        exact u.mpr ⟨rfl,rfl⟩
    · obtain ⟨w,v⟩ := s.2
      have eq := (v x).mp ((q.src _ l).mpr ⟨rfl,rfl⟩)
      subst w
      intro z h
      by_cases zx : z = x
      · subst z
        exact Bool.noConfusion (u.mp h).2
      · exact zx ((v z).mp ((q.rest _ l _ zx).mpr h))
  | add g _ r ih _ =>
    obtain ⟨_,h,w⟩ := q.slide g
    exact .add h (ih w) r

theorem Piece.peel (p : Piece b i f t) (r : b.row i x) :
    (f = true ∧ Only b i x) ∨
      ∃ c d j s u, At b c d x i j ∧ Piece c i f s ∧ Piece d j true u ∧
        SameRoot t (T.add s u) := by
  induction p with
  | @tip b i f v =>
    cases f
    · exact (v.2 x r).elim
    · exact .inl ⟨rfl,fun j l _ => (v.1 j).mp l⟩
  | @add b c d y i j f a t g l h ih _ =>
    by_cases eq : x = y
    · subst y
      exact .inr ⟨c,d,j,a,t,g,l,h,fun _ _ => Iff.rfl⟩
    have w := (g.left l.live).mpr ⟨r,eq⟩
    rcases ih w with ⟨v,u⟩|⟨e,o,n,s,z,v,p,q,k⟩
    · refine .inl ⟨v,?_⟩
      intro m lm rm
      rcases (g.1.cover m).mp lm with lc|ld
      · exact u m lc ((g.left lc).mpr ⟨rm,eq⟩)
      · exact (g.1.apart _ _ _ l.live ld w ((g.flip.left ld).mpr ⟨rm,eq⟩)).elim
    · obtain ⟨b',g',h'⟩ := g.rotate v p.live
      exact .inr ⟨b',o,n,T.add s t,z,g',.add h' p h,q,fun k' m =>
        ((k.extend t) k' m).trans (swapBranches s z t k' m)⟩

theorem Piece.constant (w : Piece c i f t) {p : Nat → Nat} (s : Separate c p) :
    ∀ j, c.live j → p j = p i := by
  induction w with
  | tip u =>
    intro j l
    rw [(u.1 j).mp l]
  | @add b c d x i j f a t g _ _ il ir =>
    intro n v
    rcases (g.1.cover n).mp v with l|l
    · exact il (fun _ _ _ u w r z => s _ _ _ (g.up u) (g.up w)
        ((g.left u).mp r).1 ((g.left w).mp z).1) n l
    · have t' := ir (fun _ _ _ u w r z => s _ _ _ (g.flip.up u) (g.flip.up w)
        ((g.flip.left u).mp r).1 ((g.flip.left w).mp z).1) n l
      exact t'.trans (s j i x (g.flip.up g.flip.2.1) (g.up g.2.1) g.flip.2.2.1 g.2.2.1)

variable {p : Nat → Nat}

theorem Piece.inside (w : Piece c i f t) (q : Incl c (b.take x)) (sp : SplitAt b x p) :
    Incl c (b.below p x i) := by
  have u : Separate c p := fun _ _ y v z l r => sp.1 _ _ y (q _ v).1 (q _ z).1
    (((q _ v).2 y).mp l) (((q _ z).2 y).mp r)
  exact fun j l => ⟨⟨(q j l).1,w.constant u j l⟩,(q j l).2⟩

theorem Real.drop (s : SplitAt b x p) (r : b.row i x) (w : Real (b.below p x i) i false t) :
    Real b i true t := by
  obtain ⟨c,q,v⟩ := w
  let a := Board.mk c.live b.row
  have g : Toggle c a i x false := by
    refine ⟨fun _ => Iff.rfl,?_,?_,?_⟩
    · intro j l z ne
      exact ((q j l).2 z).trans (and_iff_left ne)
    · intro j l
      exact ⟨fun h => ((((q j l).2 x).mp h).2 rfl).elim,fun h => Bool.noConfusion h.2⟩
    · intro j l
      exact ⟨fun h => ⟨s.2 j i (q j l).1.1 (q i v.live).1.1 h r (q j l).1.2,rfl⟩,
        fun h => h.1.symm ▸ r⟩
  exact ⟨a,fun j l => ⟨(q j l).1.1,fun _ => Iff.rfl⟩,v.toggle g⟩

theorem Real.join (s : SplitAt b x p) (r : b.row i x) (o : Other b i x j)
    (l : Real (b.below p x i) i f t) (w : Real (b.below p x j) j true u) :
    Real b i f (add t u) := by
  obtain ⟨c,q,v⟩ := l
  obtain ⟨d,z,h⟩ := w
  have ne : p i ≠ p j :=
    fun eq => o.2.2 (s.2 j i o.1 (q i v.live).1.1 o.2.1 r eq.symm)
  refine ⟨unionIn b c d,?_,.add (At.mk (fun _ => Iff.rfl) ?_ ?_ ?_ ?_
    v.live r h.live o.2.1 ?_ ?_) v h⟩
  · rintro m (l|l)
    · exact ⟨(q m l).1.1,fun _ => Iff.rfl⟩
    · exact ⟨(z m l).1.1,fun _ => Iff.rfl⟩
  · exact fun m a b => ne ((q m a).1.2.symm.trans (z m b).1.2)
  · exact fun m a => ⟨.inl a,(q m a).2⟩
  · exact fun m a => ⟨.inr a,(z m a).2⟩
  · intro m n y a e k l
    have eq := s.1 m n y (q m a).1.1 (z n e).1.1 (((q m a).2 y).mp k) (((z n e).2 y).mp l)
    exact ne ((q m a).1.2.symm.trans (eq.trans (z n e).1.2))
  · exact fun m a k => s.2 m i (q m a).1.1 (q i v.live).1.1 k r (q m a).1.2
  · exact fun m a k => s.2 m j (z m a).1.1 o.1 k o.2.1 (z m a).1.2

theorem Real.peel (s : SplitAt b x p) (r : b.row i x) (w : Real b i f t) :
    (f = true ∧ Real (b.below p x i) i false t) ∨
    ∃ j u v, Other b i x j ∧ Real (b.below p x i) i f u ∧
      Real (b.below p x j) j true v ∧ SameRoot t (add u v) := by
  obtain ⟨a,l,h⟩ := w
  have ar := ((l i h.live).2 x).mpr r
  have inc : Incl (a.take x) (b.take x) :=
    fun j v => ⟨(l j v).1,fun z => and_congr ((l j v).2 z) Iff.rfl⟩
  rcases h.peel ar with ⟨rfl,q⟩|⟨c,d,j,u,v,g,w,z,e⟩
  · have flip : Toggle a (a.take x) i x true := by
      refine ⟨fun _ => Iff.rfl,fun _ _ _ ne => (and_iff_left ne).symm,?_,?_⟩
      · exact fun m v => ⟨fun k => ⟨q _ v k,rfl⟩,fun k => k.1.symm ▸ ar⟩
      · exact fun _ _ => ⟨fun k => (k.2 rfl).elim,fun k => Bool.noConfusion k.2⟩
    exact .inl ⟨rfl,a.take x,(h.toggle flip).inside inc s,h.toggle flip⟩
  · have ne : j ≠ i := by
      rintro rfl
      exact g.1.disjoint _ w.live z.live
    exact .inr ⟨j,u,v,⟨(l j (g.flip.up z.live)).1,
      ((l j (g.flip.up z.live)).2 x).mp g.flip.2.2.1,ne⟩,
      ⟨c,w.inside (g.1.left.trans inc) s,w⟩,⟨d,z.inside (g.1.right.trans inc) s,z⟩,e⟩

end Forest

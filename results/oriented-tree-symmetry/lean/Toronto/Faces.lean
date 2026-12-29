import Toronto.Paths
import Toronto.DepthGeom

/-! The two overlapping smaller bands. A face at an interior value
records the depth of the class reached on a specified side. -/
namespace Toronto.Tree.Fold

def lo (s : Bool) (l : ℤ) := if s then l+1 else l
def hi (s : Bool) (h : ℤ) := if s then h else h-1
def side (s : Bool) (l h : ℤ) := if s then h else l
def near (s : Bool) (l h : ℤ) := if s then h-1 else l+1
variable {V : Type} {T : Tree V} {l h : ℤ} {r x y u v : V} {i j : ℕ} {s : Bool}
abbrev C (T : Tree V) (l h : ℤ) (s : Bool) := T.Conn (lo s l) (hi s h)
abbrev P (l h : ℤ) (s : Bool) (p q : Pt T) := Path (lo s l) (hi s h) p q

theorem cWide (g : C T l h s x y) : T.Conn l h x y :=
  g.mono (by cases s <;> simp [lo]) (by cases s <;> simp [hi])
theorem pWide {p q : Pt T} (g : P l h s p q) : Path l h p q :=
  g.mono (by cases s <;> simp [lo]) (by cases s <;> simp [hi])
theorem pSmall {p q : Pt T} (s : Bool) (g : Path (l+1) (h-1) p q) : P l h s p q :=
  g.mono (by cases s <;> simp [lo]) (by cases s <;> simp [hi])
theorem both (g : C T l h s x y) (f : C T l h (!s) x y) : T.Conn (l+1) (h-1) x y := by
  cases s
  · exact interior g f
  · exact interior f g

def Face (D : T.DepthData l h r) (s : Bool) (x : V) (i : ℕ) :=
  ∃ y, C T l h s x y ∧ T.z y = side s l h ∧ D.d y = i

variable {D : T.DepthData l h r}
theorem Face.move (f : Face D s x i) (p : C T l h s x y) : Face D s y i := by
  obtain ⟨u,h,z,d⟩ := f
  exact ⟨_,p.symm.trans h,z,d⟩

theorem Face.depth (f : Face D s x i) (z : T.z x = side s l h) : D.d x = i := by
  obtain ⟨y,p,w,d⟩ := f
  cases s
  · exact (D.bot z w p).trans d
  · exact (D.top z w p).trans d

theorem Face.unique (f : Face D s x i) (g : Face D s x j) : i = j := by
  obtain ⟨y,p,w,d⟩ := g
  exact ((f.move p).depth w).symm.trans d

/-- The last extreme before entering the strict interior. -/
theorem lastStep (p : C T l h s x y) (z : T.z x = side s l h)
    (w : T.InBand (l+1) (h-1) y) :
    ∃ a b, T.z a = side s l h ∧ T.Adj a b ∧ T.Conn (l+1) (h-1) b y := by
  induction p with
  | refl =>
    unfold InBand at w
    cases s <;> simp [side] at z <;> omega
  | @step u v p e hv ih =>
    by_cases eq : T.z u = side s l h
    · exact ⟨u,v,eq,e,.refl w⟩
    have hu := p.right
    obtain ⟨a,b,t,d,c⟩ := ih (by
      cases s <;> simp [InBand,lo,hi,side] at * <;> omega)
    exact ⟨a,b,t,d,c.step e w⟩

def Joined (T : Tree V) (l h : ℤ) (s : Bool) (x y : V) :=
  if s then T.Cross l h y x else T.Cross l h x y

theorem Face.attach (f : Face D s x i) (w : T.InBand (l+1) (h-1) x) :
    ∃ a b, T.z a = side s l h ∧ T.Adj a b ∧ T.Conn (l+1) (h-1) b x ∧
      T.z b = near s l h ∧ C T l h s x a ∧ D.d a = i := by
  obtain ⟨a,b,z,e,c⟩ := lastStep f.choose_spec.1.symm f.choose_spec.2.1 w
  have hb := c.left
  have d := e.delta
  have ca : C T l h s x a := by
    have sub : C T l h s x b :=
      c.symm.mono (by cases s <;> simp [lo]) (by cases s <;> simp [hi])
    exact sub.step e.symm (by cases s <;> simp [side,lo,hi,InBand] at z hb ⊢ <;> omega)
  exact ⟨a,b,z,e,c,by cases s <;> simp [side,near,InBand] at z hb ⊢ <;> omega,
    ca,(f.move ca).depth z⟩

def Gap (T : Tree V) (l h : ℤ) (x y : V) := x = y ∨ h = l+1 ∧ T.Adj x y

theorem Gap.rev (g : Gap T l h x y) : Gap T l h y x :=
  g.imp Eq.symm fun e => ⟨e.1,e.2.symm⟩

theorem spoke (f : Face D s x i) (g : Face D (!s) y j) (e : Gap T l h x y) :
    ∃ a b, C T l h s x a ∧ C T l h (!s) y b ∧ Joined T l h s a b ∧
      D.d a = i ∧ D.d b = j := by
  have hx := f.choose_spec.1.left
  have hy := g.choose_spec.1.left
  rcases e with rfl|⟨eq,e⟩
  · have w : T.InBand (l+1) (h-1) x := by
      cases s <;> simp [InBand,lo,hi] at hx hy ⊢ <;> omega
    obtain ⟨a,b,z,d,c,_,p,t⟩ := f.attach w
    obtain ⟨a',b',z',d',c',_,p',t'⟩ := g.attach w
    refine ⟨_,_,p,p',?_,t,t'⟩
    cases s
    · exact ⟨z,z',.inr ⟨_,_,d,c.trans c'.symm,d'.symm⟩⟩
    · exact ⟨z',z,.inr ⟨_,_,d',c'.trans c.symm,d.symm⟩⟩
  · have z : T.z x = side s l h := by cases s <;> simp [InBand,lo,hi,side] at hx ⊢ <;> omega
    have z' : T.z y = side (!s) l h := by cases s <;> simp [InBand,lo,hi,side] at hy ⊢ <;> omega
    refine ⟨x,y,.refl hx,.refl hy,?_,f.depth z,g.depth z'⟩
    cases s
    · exact ⟨z,z',.inl e⟩
    · exact ⟨z',z,.inl e.symm⟩

theorem gapConn (f : Face D s x i) (g : Face D (!s) y j) (e : Gap T l h x y) :
    T.Conn l h x y := by
  have hx := (cWide f.choose_spec.1).left
  have hy := (cWide g.choose_spec.1).left
  rcases e with rfl|⟨_,a⟩
  · exact .refl hx
  · exact .step (.refl hx) a hy

theorem slope (f : Face D s x i) (g : Face D (!s) y j) (e : Gap T l h x y)
    (k : T.Conn l h r x) : i + 1 = j ∨ j + 1 = i := by
  obtain ⟨a,b,p,q,c,rfl,rfl⟩ := spoke f g e
  cases s
  · exact D.step (k.trans (cWide p)) c
  · exact Or.symm (D.step ((k.trans (gapConn f g e)).trans (cWide q)) c)

theorem parent (f : Face D s x i) (g : Face D (!s) y j) (e : Gap T l h x y)
    (k : T.Conn l h r x) (lt : i < j)
    {i' : ℕ} (f' : Face D s u i') (g' : Face D (!s) v j) (e' : Gap T l h u v)
    (lt' : i' < j) (m : C T l h (!s) y v) : C T l h s x u := by
  obtain ⟨a,b,p,q,c,rfl,rfl⟩ := spoke f g e
  obtain ⟨a',b',p',q',c',rfl,d⟩ := spoke f' g' e'
  have mm := q.symm.trans (m.trans q')
  refine p.trans (Conn.trans ?_ p'.symm)
  cases s
  · exact D.botParents (k.trans (cWide p)) c c' mm lt (by omega)
  · exact D.topParents ((k.trans (gapConn f g e)).trans (cWide q)) c c' mm lt (by omega)

structure Node (D : T.DepthData l h r) where
  s : Bool
  p : Pt T
  k : ℕ
  comp : T.InComp l h r p.A
  face : ∀ ⦃x⦄, x ∈ p.A → Face D s x k

namespace Node
variable (m : Node D)
theorem bound : T.InBand (lo m.s l) (hi m.s h) m.p.x :=
  (m.face m.p.mem).choose_spec.1.left
def Fixed := T.InComp (lo m.s l) (hi m.s h) m.p.x m.p.A
theorem move {q : Pt T} (a : P l h m.s m.p q) :
    ∀ ⦃x⦄, x ∈ q.A → Face D m.s x m.k := by
  intro x hx
  obtain ⟨y,hy,c⟩ := a.sd.2 hx
  exact (m.face hy).move c
end Node

def Same (m n : Node D) := m.s = n.s ∧ P l h m.s m.p n.p

def Gate (l h : ℤ) (p q : Pt T) := p = q ∨ h = l+1 ∧ Ordinary p q

variable {p q : Pt T} {m n t : Node D}
theorem Gate.rev (e : Gate l h p q) : Gate l h q p :=
  e.imp Eq.symm fun a => ⟨a.1,a.2.rev⟩

theorem Gate.gap (e : Gate l h p q) : Gap T l h p.x q.x :=
  e.imp (congrArg Pt.x) fun a => ⟨a.1,a.2.2⟩
theorem Gate.sd (e : Gate l h p q) : SD (Gap T l h) p.A q.A := by
  rcases e with rfl|⟨eq,e⟩
  · exact ⟨fun x hx => ⟨x,hx,.inl rfl⟩,fun x hx => ⟨x,hx,.inl rfl⟩⟩
  constructor
  · intro x hx; obtain ⟨y,hy,d⟩ := e.1.1 hx; exact ⟨y,hy,.inr ⟨eq,d⟩⟩
  · intro y hy; obtain ⟨x,hx,d⟩ := e.1.2 hy; exact ⟨x,hx,.inr ⟨eq,d⟩⟩

def Across (m n : Node D) := n.s = (!m.s) ∧
  ∃ p q, P l h m.s m.p p ∧ Gate l h p q ∧ P l h n.s n.p q

theorem Same.refl (m : Node D) : Same m m := ⟨rfl,.refl m.bound⟩
theorem Same.rev (e : Same m n) : Same n m := ⟨e.1.symm,by rw [← e.1]; exact e.2.rev⟩
theorem Same.trans (e : Same m n) (g : Same n t) : Same m t :=
  ⟨e.1.trans g.1,e.2.trans (by rw [e.1]; exact g.2)⟩
theorem Same.depth (e : Same m n) : m.k = n.k :=
  (m.move e.2 n.p.mem).unique (by rw [e.1]; exact n.face n.p.mem)
theorem Across.rev (e : Across m n) : Across n m := by
  obtain ⟨eq,p,q,u,g,v⟩ := e
  exact ⟨by simp [eq],q,p,v,g.rev,u⟩
theorem Across.pre (e : Across n t) (f : Same m n) : Across m t := by
  obtain ⟨eq,p,q,u,g,v⟩ := e
  exact ⟨by rw [eq,f.1],p,q,f.2.trans (by rw [f.1]; exact u),g,v⟩
theorem Across.post (e : Across m n) (f : Same n t) : Across m t :=
  (e.rev.pre f.rev).rev

def Inc (T : Tree V) (l h : ℤ) (s : Bool) (x y : V) :=
  ∃ a b, C T l h s x a ∧ Gap T l h a b ∧ C T l h (!s) y b
theorem Across.inc (e : Across m n) : Inc T l h m.s m.p.x n.p.x := by
  obtain ⟨eq,p,q,u,g,v⟩ := e
  exact ⟨_,_,u.conn,g.gap,by rw [← eq]; exact v.conn⟩

theorem Across.slope (e : Across m n) : m.k+1 = n.k ∨ n.k+1 = m.k := by
  obtain ⟨a,b,u,g,v⟩ := e.inc
  have w : Face D (!m.s) n.p.x n.k := by rw [← e.1]; exact n.face n.p.mem
  exact Fold.slope ((m.face m.p.mem).move u) (w.move v) g ((m.comp m.p.mem).trans (cWide u))

theorem Across.fixed (e : Across m n) (d : n.k < m.k) (f : m.Fixed) : n.Fixed := by
  intro y hy
  have eq := e.rev.1
  obtain ⟨a,b,u,g,v⟩ := e.rev.inc
  obtain ⟨_,p,q,c,gap,w⟩ := e.rev
  obtain ⟨a',ha',u'⟩ := c.sd.1 hy
  obtain ⟨b',hb',g'⟩ := gap.sd.1 ha'
  have v' := w.carry f hb'
  have z : Face D (!n.s) m.p.x m.k := by rw [← eq]; exact m.face m.p.mem
  have v'' : C T l h (!n.s) m.p.x b' := by rw [← eq]; exact v'
  exact u.trans ((parent ((n.face n.p.mem).move u) (z.move v) g
    ((n.comp n.p.mem).trans (cWide u)) d ((n.face hy).move u') (z.move v'') g' d
    (v.symm.trans v'')).trans u'.symm)

theorem Across.parents {t' : Node D} (e : Across m t) (g : Across n t')
    (st : t.s = t'.s) (ct : C T l h t.s t.p.x t'.p.x)
    (dm : m.k < t.k) (dn : n.k < t.k) : m.s = n.s ∧ C T l h m.s m.p.x n.p.x := by
  have eq := e.1
  have sn : m.s = n.s := by simpa using eq.symm.trans (st.trans g.1)
  obtain ⟨a,b,u,d,v⟩ := e.inc
  have in' : Inc T l h m.s n.p.x t'.p.x := by rw [sn]; exact g.inc
  obtain ⟨a',b',u',d',v'⟩ := in'
  have w : Face D (!m.s) t.p.x t.k := by rw [← eq]; exact t.face t.p.mem
  have ct' : C T l h (!m.s) t.p.x t'.p.x := by rw [← eq]; exact ct
  have w' : Face D m.s n.p.x n.k := by rw [sn]; exact n.face n.p.mem
  exact ⟨sn,u.trans ((parent ((m.face m.p.mem).move u) (w.move v) d
    ((m.comp m.p.mem).trans (cWide u)) dm (w'.move u') ((w.move ct').move v') d' dn
    (v.symm.trans (ct'.trans v'))).trans u'.symm)⟩

end Toronto.Tree.Fold

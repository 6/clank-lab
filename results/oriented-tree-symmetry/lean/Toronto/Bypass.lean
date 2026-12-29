import Toronto.Faces
import Toronto.Access

/-! Removing a backtrack. The middle segment lives in one smaller
band. Its ends meet exactly the same interior components. -/
namespace Toronto.Tree.Fold
variable {V : Type} {T : Tree V} {l h : ℤ} {r x y u v : V} {i j : ℕ} {s : Bool}
  {D : T.DepthData l h r} {p q a b : Pt T} {m n t : Node D}

theorem trim [Finite V] (s : Bool) (e : Path l h p q)
    (hp : T.InBand (lo s l) (hi s h) p.x) :
    P l h s p q ∨ ∃ u v, P l h s p u ∧ Ordinary u v ∧ v.z = side (!s) l h := by
  cases s
  · exact e.trimTop (by change T.z p.x < h; simp [InBand,hi] at hp; omega)
  · exact e.trimBot (by change l < T.z p.x; simp [InBand,lo] at hp; omega)

/-- Height induction hypothesis on the overlap of the two smaller bands. -/
def Shorten (T : Tree V) (l h : ℤ) : Prop :=
  ∀ (s : Bool) (p q : Pt T), P l h (!s) p q →
    (∃ w, T.z w = near s l h ∧ T.InComp (l+1) (h-1) w p.A ∧
      T.InComp (l+1) (h-1) w q.A) → Path (l+1) (h-1) p q

theorem cut [Finite V] (e : P l h (!s) p q) (hp : T.InBand (l+1) (h-1) p.x) :
    Path (l+1) (h-1) p q ∨
      ∃ a, Path (l+1) (h-1) p a ∧ a.z = near (!s) l h := by
  cases s
  · rcases e.trimTop (by change T.z p.x < h; unfold InBand at hp; omega) with f|⟨a,b,g,o,z⟩
    · exact .inl f
    · have d := o.2.delta
      have bnd : T.z a.x ≤ h-1 := g.conn.right.2
      change T.z b.x = h at z
      exact .inr ⟨a,g,by change T.z a.x = h-1; omega⟩
  · rcases e.trimBot (by change l < T.z p.x; unfold InBand at hp; omega) with f|⟨a,b,g,o,z⟩
    · exact .inl f
    · have d := o.2.delta
      have bnd : l+1 ≤ T.z a.x := g.conn.right.1
      change T.z b.x = l at z
      exact .inr ⟨a,g,by change T.z a.x = l+1; omega⟩

theorem sameList (sd : SD (T.Conn l l) p.A q.A) (c : T.Conn l l p.x q.x) : p = q := by
  apply p.eq _ c.flat
  ext x
  constructor
  · intro hx; obtain ⟨y,hy,d⟩ := sd.1 hx; exact d.flat.symm ▸ hy
  · intro hx; obtain ⟨y,hy,d⟩ := sd.2 hx; exact d.flat ▸ hy

theorem joinEnds (sd : SD (T.Conn l h) p.A q.A) (c : T.Conn l h p.x q.x)
    (span : T.Spans l h p.A) (multi : T.Multi l h p.A)
    (eq : p.z = q.z) (endp : p.z = l ∨ p.z = h) : Path l h p q := by
  have w := c.left
  by_cases t : l = h
  · subst h
    rw [sameList sd c]
    exact .refl c.right
  exact (Link.jump le_rfl le_rfl (show Jump l h p q from
    ⟨by unfold InBand at w; omega,endp,eq,sd,span,multi,c⟩)).path

theorem sideFaces (f : Face D s x i) (g : Face D (!s) x j) :
    (∃ u, T.Conn (l+1) (h-1) x u ∧ T.z u = near s l h) ∧
    (∃ v, T.Conn (l+1) (h-1) x v ∧ T.z v = near (!s) l h) := by
  have w := (both (Conn.refl f.choose_spec.1.left) (Conn.refl g.choose_spec.1.left)).left
  obtain ⟨_,u,_,_,c,z,_⟩ := f.attach w
  obtain ⟨_,v,_,_,d,t,_⟩ := g.attach w
  exact ⟨⟨_,c.symm,z⟩,_,d.symm,t⟩

theorem bypass [Finite V] (ih : Shorten T l h)
    (e : P l h (!s) p q) (sd : SD (T.Conn (l+1) (h-1)) p.A q.A)
    (c : T.Conn (l+1) (h-1) p.x q.x)
    (f : ∀ ⦃x⦄, x ∈ p.A → Face D s x i)
    (g : ∀ ⦃x⦄, x ∈ p.A → Face D (!s) x j) : Path (l+1) (h-1) p q := by
  by_cases all : T.InComp (l+1) (h-1) p.x p.A
  · obtain ⟨w,cw,z⟩ := (sideFaces (f p.mem) (g p.mem)).1
    refine ih s p q e ⟨w,z,fun _ hx => cw.symm.trans (all hx),?_⟩
    intro y hy; obtain ⟨x,hx,d⟩ := sd.2 hy
    exact cw.symm.trans ((all hx).trans d)
  rcases cut e c.left with done|⟨a,pa,za⟩
  · exact done
  rcases cut e.rev c.right with done|⟨b,qb,zb⟩
  · exact done.rev
  refine pa.trans (Path.trans ?_ qb.rev)
  apply joinEnds _ (pa.conn.symm.trans (c.trans qb.conn)) _ _ (za.trans zb.symm)
    (by cases s; exact .inr za; exact .inl za)
  · constructor
    · intro x hx
      obtain ⟨u,hu,ux⟩ := pa.sd.2 hx
      obtain ⟨v,hv,uv⟩ := sd.1 hu
      obtain ⟨y,hy,vy⟩ := qb.sd.1 hv
      exact ⟨_,hy,ux.symm.trans (uv.trans vy)⟩
    · intro y hy
      obtain ⟨v,hv,vy⟩ := qb.sd.2 hy
      obtain ⟨u,hu,uv⟩ := sd.2 hv
      obtain ⟨x,hx,ux⟩ := pa.sd.1 hu
      exact ⟨_,hx,ux.symm.trans (uv.trans vy)⟩
  · intro x hx
    obtain ⟨u,hu,ux⟩ := pa.sd.2 hx
    obtain ⟨⟨v,cv,zv⟩,w,cw,zw⟩ := sideFaces (f hu) (g hu)
    cases s
    · exact ⟨⟨v,ux.symm.trans cv,zv⟩,w,ux.symm.trans cw,zw⟩
    · exact ⟨⟨w,ux.symm.trans cw,zw⟩,v,ux.symm.trans cv,zv⟩
  · by_contra no
    apply all
    apply pa.rev.carry
    intro x hx
    exact pa.conn.trans (by by_contra bad; exact no ⟨_,a.mem,x,hx,bad⟩)

theorem smallEq (e : C T l h s x y) (w : h = l+1) : x = y := by
  have d : hi s h = lo s l := by cases s <;> simp [lo,hi,w]
  unfold C at e
  rw [d] at e
  exact e.flat

/-- At height one, paired values agree on the outer side. Otherwise
the two gates are interior positions, so we can use the bypass lemma. -/
theorem gates [Finite V] (ih : Shorten T l h)
    (u : Gate l h p a) (v : Gate l h q b) (e : P l h (!s) a b)
    (f : ∀ ⦃x⦄, x ∈ p.A → Face D s x i) (g : ∀ ⦃y⦄, y ∈ a.A → Face D (!s) y j)
    (pair : ∀ ⦃x y u v⦄, x ∈ p.A → y ∈ q.A → u ∈ a.A → v ∈ b.A →
      Gap T l h x u → Gap T l h y v → C T l h (!s) u v → C T l h s x y) :
    P l h s p q := by
  have c := pair p.mem q.mem a.mem b.mem u.gap v.gap e.conn
  by_cases w : h = l+1
  · have eq : p = q := by
      apply p.eq _ (smallEq c w)
      ext x
      constructor
      · intro hx
        obtain ⟨z,hz,d⟩ := u.sd.1 hx
        obtain ⟨z',hz',r⟩ := e.sd.1 hz
        obtain ⟨y,hy,d'⟩ := v.sd.2 hz'
        exact (smallEq (pair hx hy hz hz' d d' r) w).symm ▸ hy
      · intro hx
        obtain ⟨z',hz',d'⟩ := v.sd.1 hx
        obtain ⟨z,hz,r⟩ := e.sd.2 hz'
        obtain ⟨y,hy,d⟩ := u.sd.2 hz
        exact smallEq (pair hy hx hz hz' d d' r) w ▸ hy
    subst q; exact .refl c.left
  obtain rfl : p = a := u.resolve_right (fun d => w d.1)
  obtain rfl : q = b := v.resolve_right (fun d => w d.1)
  refine pSmall s (bypass ih e ?_ (both c e.conn) f g)
  constructor
  · intro x hx
    obtain ⟨y,hy,d⟩ := e.sd.1 hx
    exact ⟨_,hy,both (pair hx hy hx hy (.inl rfl) (.inl rfl) d) d⟩
  · intro y hy
    obtain ⟨x,hx,d⟩ := e.sd.2 hy
    exact ⟨_,hx,both (pair hx hy hx hy (.inl rfl) (.inl rfl) d) d⟩

theorem cancel [Finite V] (ih : Shorten T l h)
    (e : Across m t) (d : Across n t)
    (why : (m.k < t.k ∧ n.k < t.k) ∨ (m.Fixed ∧ n.Fixed ∧ C T l h m.s m.p.x n.p.x)) :
    Same m n := by
  obtain ⟨eq,p,a,u,pa,f⟩ := e
  obtain ⟨eq',q,b,v,qb,g⟩ := d
  have sn : m.s = n.s := by simpa using eq.symm.trans eq'
  have v' : P l h m.s n.p q := by rw [sn]; exact v
  have ab : P l h (!m.s) a b := by rw [← eq]; exact f.rev.trans g
  have ga : ∀ ⦃y⦄, y ∈ a.A → Face D (!m.s) y t.k := by rw [← eq]; exact t.move f
  have gb : ∀ ⦃y⦄, y ∈ b.A → Face D (!m.s) y t.k := by rw [← eq]; exact t.move g
  refine ⟨sn,u.trans (Path.trans ?_ v'.rev)⟩
  apply gates ih pa qb ab (m.move u) ga
  intro x y w z hx hy hw hz ex ey c
  rcases why with ⟨dm,dn⟩|⟨hm,hn,k⟩
  · have fy : Face D m.s y n.k := by rw [sn]; exact n.move v hy
    exact parent (m.move u hx) (ga hw) ex ((pWide u).carry m.comp hx)
      dm fy (gb hz) ey dn c
  · exact (u.carry hm hx).symm.trans (k.trans (by rw [sn]; exact v.carry hn hy))

end Toronto.Tree.Fold

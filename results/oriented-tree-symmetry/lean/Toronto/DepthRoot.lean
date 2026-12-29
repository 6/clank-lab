import Toronto.DepthPath
import Toronto.Sync

/-!
Boundary products and the absorbing root. The two sides are represented
by their original vertices. Link is saturated under the same-class
relation on both arguments.
-/

namespace Toronto.Tree.D

variable {V : Type} {T : Tree V} {x y u v a b r : V} {l h : ℤ}

theorem Same.mul (pos : l < h) (e : Link T l h x y) (c : T.Conn l h x u)
    (z : T.z x = T.z u) (p : Same T l h x a) (q : Same T l h u b) :
    Same T l h (T.f x u) (T.f a b) := by
  have xy := e.conn pos
  have xx := Conn.refl xy.left
  have xa := p.conn
  have xb := c.trans q.conn
  have za := p.2.1
  have zb := q.2.1
  have pa := p.2.2
  have qb := q.2.2
  rcases e.side with ⟨hx,hy⟩|⟨hx,hy⟩
  · have hu : T.z u = l := by omega
    have ha : T.z a = l := by omega
    have hb : T.z b = l := by omega
    have closed := T.bottom_closed l h x y pos hx hy xy
    have hi := (closed (x := x) (y := u) ⟨xx,hx⟩ ⟨c,hu⟩).2
    have hj := (closed (x := a) (y := b) ⟨xa,ha⟩ ⟨xb,hb⟩).2
    refine ⟨.inl hi,hi.trans hj.symm,?_⟩
    rw [bot hi]
    rw [bot hx] at pa
    rw [bot hu] at qb
    exact T.bottom_compat pos hx hy xy hx hu ha hb xx c pa qb
  · have hu : T.z u = h := by omega
    have ha : T.z a = h := by omega
    have hb : T.z b = h := by omega
    have closed := T.top_closed l h x y pos hx hy xy
    have hi := (closed (x := x) (y := u) ⟨xx,hx⟩ ⟨c,hu⟩).2
    have hj := (closed (x := a) (y := b) ⟨xa,ha⟩ ⟨xb,hb⟩).2
    refine ⟨.inr hi,hi.trans hj.symm,?_⟩
    rw [top pos hi]
    rw [top pos hx] at pa
    rw [top pos hu] at qb
    exact T.top_compat pos hx hy xy hx hu ha hb xx c pa qb

theorem Link.mul (pos : l < h) (e : Link T l h x y) (f : Link T l h u v)
    (c : T.Conn l h x u) (z : T.z x = T.z u) :
    Link T l h (T.f x u) (T.f y v) := by
  have z' : T.z y = T.z v := by have := e.side; have := f.side; omega
  have c' := (e.conn pos).symm.trans (c.trans (f.conn pos))
  obtain ⟨a,b,p,q,g⟩ := id e
  obtain ⟨a',b',p',q',g'⟩ := id f
  refine ⟨_,_,p.mul pos e c z p',q.mul pos e.symm c' z' q',?_⟩
  have ea : T.z a = T.z a' := p.2.1.symm.trans (z.trans p'.2.1)
  have ca := p.conn.symm.trans (c.trans p'.conn)
  have cb := q.conn.symm.trans (c'.trans q'.conn)
  rcases g with g|g <;> rcases g' with g'|g'
  · exact .inl (T.cross_mul pos g.1 g'.1 g.2.1 g'.2.1 ca g g')
  · have := g.1; have := g'.2.1; omega
  · have := g.2.1; have := g'.1; omega
  · exact .inr (T.cross_mul pos g.1 g'.1 g.2.1 g'.2.1 cb g g')

theorem noSquare (pos : l < h) (e : Link T l h x y) (f : Link T l h y u)
    (g : Link T l h x v) (j : Link T l h v u) (ne : ¬Same T l h x u) :
    Same T l h y v := by
  have ylt : rk T l h x y < rk T l h x u := by
    rcases lt_or_gt_of_ne (f.diff x pos) with a|a
    · exact a
    · exact (ne (e.symm.only pos f (e.root pos) a)).elim
  have vlt : rk T l h x v < rk T l h x u := by
    rcases lt_or_gt_of_ne (j.diff x pos) with a|a
    · exact a
    · exact (ne (g.symm.only pos j (g.root pos) a)).elim
  exact f.symm.only pos j.symm ylt vlt

def Mark (T : Tree V) (l h : ℤ) (x y : V) :=
  Link T l h x y ∧ ∃ u, Link T l h y u ∧ ¬Same T l h x (T.f x u)

theorem Mark.opposite (pos : l < h) (m : Mark T l h x y) (m' : Mark T l h y v)
    (p : Same T l h x v) : False := by
  obtain ⟨e,u,f,ne⟩ := m
  obtain ⟨_,b,g,ng⟩ := m'
  have gb := g.rebase p.symm
  have xu := (e.conn pos).trans (f.conn pos)
  have zy := e.symm.align f
  have zb := e.align gb
  have s := e.mul pos f.symm xu zy
  rw [T.idem] at s
  have t := e.mul pos gb (.refl xu.left) rfl
  rw [T.idem] at t
  have a := f.symm.mul pos gb xu.symm zy.symm
  rw [T.comm u x] at a
  exact ng (noSquare pos e s.symm t a.symm ne)

theorem root_exists [Finite V] (pos : l < h) (start : Live T l h r x) :
    ∃ u, Live T l h r u ∧ ∀ v, ¬Mark T l h u v := by
  by_contra! bad
  let S := fun y => Live T l h r y ∧
    ∃ z, Mark T l h y z ∧ rk T l h x y < rk T l h x z
  have s : S x := by
    obtain ⟨z,m⟩ := bad x start
    exact ⟨start,z,m,m.1.root pos⟩
  obtain ⟨y,⟨hy,z,m,lt⟩,max⟩ := maximum s (rk T l h x)
  have hz := m.1.transfer pos hy
  obtain ⟨u,n⟩ := bad z hz
  rcases lt_or_gt_of_ne (n.1.diff x pos) with h|h
  · exact (max z ⟨hz,u,n,h⟩).not_gt lt
  · exact m.opposite pos n (m.1.symm.only pos n.1 lt h)

end Toronto.Tree.D

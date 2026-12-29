import Toronto.Base

/-! Pointing a list selects one value. A path records one lift.
Subdirectness lets us change the selected value at any position. -/
namespace Toronto.Tree
variable {V : Type} {T : Tree V} {l h a b : ℤ} {x y : V}

structure Pt (T : Tree V) where
  A : Set V
  x : V
  good : T.Good A
  mem : x ∈ A

namespace Pt
variable (p : Pt T)
abbrev z := T.z p.x
theorem level : T.AtLevel p.A p.z := by
  obtain ⟨_,e⟩ := p.good.2.2
  exact fun _ h => (e h).trans (e p.mem).symm
def pick (x : V) (hx : x ∈ p.A) : Pt T := ⟨p.A,x,p.good,hx⟩
theorem eq {q : Pt T} (ha : p.A = q.A) (hx : p.x = q.x) : p = q := by
  cases p; cases q; congr
theorem singleton_impossible (e : ∀ x ∈ p.A, x = p.x) : False := by
  obtain ⟨x,hx,y,hy,n⟩ := p.good.2.1
  exact n ((e _ hx).trans (e _ hy).symm)
end Pt

theorem Adj.delta (e : T.Adj x y) : T.z y = T.z x + 1 ∨ T.z x = T.z y + 1 :=
  e.imp T.rise T.rise

theorem Conn.flat (e : T.Conn l l x y) : x = y := by
  cases e with
  | refl => rfl
  | step p a h =>
    have u := p.right
    unfold InBand at u h
    have := a.delta
    omega

variable {p q r : Pt T}
def Ordinary (p q : Pt T) := SD T.Adj p.A q.A ∧ T.Adj p.x q.x

theorem Ordinary.rev (e : Ordinary p q) : Ordinary q p := by
  refine ⟨⟨?_,?_⟩,e.2.symm⟩
  · intro y hy; obtain ⟨x,hx,g⟩ := e.1.2 hy; exact ⟨x,hx,g.symm⟩
  · intro x hx; obtain ⟨y,hy,g⟩ := e.1.1 hx; exact ⟨y,hy,g.symm⟩

def Multi (T : Tree V) (a b : ℤ) (A : Set V) :=
  ∃ x ∈ A, ∃ y ∈ A, ¬T.Conn a b x y

def Spans (T : Tree V) (a b : ℤ) (A : Set V) :=
  ∀ x ∈ A, (∃ u, T.Conn a b x u ∧ T.z u = a) ∧ ∃ v, T.Conn a b x v ∧ T.z v = b

structure Jump (a b : ℤ) (p q : Pt T) : Prop where
  pos : a < b
  side : p.z = a ∨ p.z = b
  level : p.z = q.z
  sd : SD (T.Conn a b) p.A q.A
  span : T.Spans a b p.A
  multi : T.Multi a b p.A
  conn : T.Conn a b p.x q.x

theorem Jump.rev (e : Jump a b p q) : Jump a b q p := by
  refine ⟨e.pos, e.level ▸ e.side, e.level.symm, ⟨?_,?_⟩,?_,?_,e.conn.symm⟩
  · intro y hy; obtain ⟨x,hx,g⟩ := e.sd.2 hy; exact ⟨x,hx,g.symm⟩
  · intro x hx; obtain ⟨y,hy,g⟩ := e.sd.1 hx; exact ⟨y,hy,g.symm⟩
  · intro y hy
    obtain ⟨x,hx,g⟩ := e.sd.2 hy
    obtain ⟨⟨u,eu,hu⟩,v,ev,hv⟩ := e.span x hx
    exact ⟨⟨_,g.symm.trans eu,hu⟩,_,g.symm.trans ev,hv⟩
  · obtain ⟨x,hx,y,hy,n⟩ := e.multi
    obtain ⟨u,hu,f⟩ := e.sd.1 hx
    obtain ⟨v,hv,g⟩ := e.sd.1 hy
    exact ⟨u,hu,v,hv,fun c => n (f.trans (c.trans g.symm))⟩

inductive Link (l h : ℤ) (p q : Pt T) : Prop
  | edge : T.InBand l h p.x → T.InBand l h q.x → Ordinary p q → Link l h p q
  | jump {a b : ℤ} : l ≤ a → b ≤ h → Jump a b p q → Link l h p q

inductive Path (l h : ℤ) (p : Pt T) : Pt T → Prop
  | refl : T.InBand l h p.x → Path l h p p
  | step {q r : Pt T} : Path l h p q → Link l h q r → Path l h p r

namespace Link
theorem rev (e : Link l h p q) : Link l h q p := by
  cases e with
  | edge x y o => exact .edge y x o.rev
  | jump x y j => exact .jump x y j.rev

theorem conn (e : Link l h p q) : T.Conn l h p.x q.x := by
  cases e with
  | edge x y o => exact .step (.refl x) o.2 y
  | jump x y j => exact j.conn.mono x y

theorem path (e : Link l h p q) : Path l h p q := .step (.refl e.conn.left) e

theorem lift (e : Link l h p q) {x : V} (hx : x ∈ p.A) :
    ∃ y : V, ∃ hy : y ∈ q.A, Link l h (p.pick x hx) (q.pick y hy) := by
  cases e with
  | edge u v o =>
    obtain ⟨y,hy,g⟩ := o.1.1 hx
    refine ⟨y,hy,.edge ?_ ?_ ⟨o.1,g⟩⟩
    · change T.InBand l h x; unfold InBand; rw [p.level hx]; exact u
    · change T.InBand l h y; unfold InBand; rw [q.level hy]; exact v
  | jump u v j =>
    obtain ⟨y,hy,g⟩ := j.sd.1 hx
    refine ⟨y,hy,.jump u v ⟨j.pos,?_,?_,j.sd,j.span,j.multi,g⟩⟩
    · change T.z x = _ ∨ T.z x = _; rw [p.level hx]; exact j.side
    · exact (p.level hx).trans (j.level.trans (q.level hy).symm)
end Link

namespace Path
theorem trans (e : Path l h p q) (f : Path l h q r) : Path l h p r := by
  induction f with
  | refl => exact e
  | step _ j ih => exact ih.step j

theorem rev (e : Path l h p q) : Path l h q p := by
  induction e with
  | refl x => exact .refl x
  | step _ j ih => exact j.rev.path.trans ih

theorem conn (e : Path l h p q) : T.Conn l h p.x q.x := by
  induction e with
  | refl x => exact .refl x
  | step _ j ih => exact ih.trans j.conn

theorem mono (e : Path l h p q) (u : a ≤ l) (v : h ≤ b) : Path a b p q := by
  have m : ∀ {x}, T.InBand l h x → T.InBand a b x := fun hx => ⟨u.trans hx.1,hx.2.trans v⟩
  induction e with
  | refl x => exact .refl (m x)
  | step _ j ih =>
    apply ih.step
    cases j with
    | edge x y o => exact .edge (m x) (m y) o
    | jump x y g => exact .jump (u.trans x) (y.trans v) g

theorem lift (e : Path l h p q) (hx : x ∈ p.A) :
    ∃ y : V, ∃ hy : y ∈ q.A, Path l h (p.pick x hx) (q.pick y hy) := by
  induction e with
  | refl c =>
    refine ⟨x,hx,.refl ?_⟩
    change T.InBand l h x; unfold InBand; rw [p.level hx]; exact c
  | step _ j ih =>
    obtain ⟨y,hy,g⟩ := ih
    obtain ⟨z,hz,o⟩ := j.lift hy
    exact ⟨z,hz,g.step o⟩

theorem sd (e : Path l h p q) : SD (T.Conn l h) p.A q.A := by
  constructor
  · intro x hx; obtain ⟨y,hy,g⟩ := e.lift hx; exact ⟨y,hy,g.conn⟩
  · intro x hx; obtain ⟨y,hy,g⟩ := e.rev.lift hx; exact ⟨y,hy,g.conn.symm⟩

theorem flat (e : Path l l p q) : p = q := by
  induction e with
  | refl => rfl
  | step _ j _ =>
    cases j with
    | edge x y o =>
      unfold InBand at x y
      have := o.2.delta
      omega
    | jump x y g => have := g.pos; omega
end Path

def InComp (T : Tree V) (l h : ℤ) (r : V) (A : Set V) :=
  ∀ ⦃x⦄, x ∈ A → T.Conn l h r x

theorem Path.carry (e : Path l h p q) {w} (c : T.InComp l h w p.A) :
    T.InComp l h w q.A := by
  intro y hy
  obtain ⟨x,hx,f⟩ := e.sd.2 hy
  exact (c hx).trans f

end Toronto.Tree

import Std

namespace Forest

structure Board where
  live : Nat → Prop
  row : Nat → Nat → Prop

def Board.take (b : Board) (x : Nat) : Board :=
  ⟨b.live, fun i y => b.row i y ∧ y ≠ x⟩

def Board.block (b : Board) (y : Nat) : Board :=
  ⟨fun i => b.live i ∧ ¬b.row i y, b.row⟩

def Board.part (b : Board) (p : Nat → Nat) (t : Nat) : Board :=
  ⟨fun i => b.live i ∧ p i = t, b.row⟩

def Win (b : Board) : Nat → Prop
  | 0 => ∃ i, b.live i ∧ ∀ x, ¬b.row i x
  | k+1 => ∃ x, ∀ y, Win ((b.take x).block y) k

def Incl (c b : Board) :=
  ∀ i, c.live i → b.live i ∧ ∀ y, c.row i y ↔ b.row i y

variable {b c d : Board} {k : Nat} {p : Nat → Nat}

theorem Incl.trans (h : Incl c b) (g : Incl b d) : Incl c d := by
  intro i l
  obtain ⟨v,e⟩ := h i l
  obtain ⟨w,f⟩ := g i v
  exact ⟨w,fun y => (e y).trans (f y)⟩

theorem Win.lift (h : Win c k) (g : Incl c b) : Win b k := by
  induction k generalizing c b with
  | zero =>
    obtain ⟨i,l,e⟩ := h
    exact ⟨i,(g i l).1,fun y v => e y ((g i l).2 y |>.mpr v)⟩
  | succ k ih =>
    obtain ⟨x,t⟩ := h
    refine ⟨x,fun y => ih (t y) ?_⟩
    intro i l
    obtain ⟨v,e⟩ := g i l.1
    exact ⟨⟨v,fun u => l.2 ⟨(e y).mpr u.1,u.2⟩⟩,fun z => and_congr (e z) Iff.rfl⟩

theorem Win.wait (h : Win b k) : Win b (k+1) := by
  induction k generalizing b with
  | zero =>
    obtain ⟨i,l,e⟩ := h
    exact ⟨0,fun y => ⟨i,⟨l,fun v => e y v.1⟩,fun z v => e z v.1⟩⟩
  | succ k ih =>
    obtain ⟨x,t⟩ := h
    exact ⟨x,fun y => ih (t y)⟩

def Separate (b : Board) (p : Nat → Nat) :=
  ∀ i j y, b.live i → b.live j → b.row i y → b.row j y → p i = p j

theorem component (s : Separate b p) (h : Win b k) :
    ∃ t, Win (b.part p t) k := by
  induction k generalizing b with
  | zero =>
    obtain ⟨i,l,e⟩ := h
    exact ⟨p i,i,⟨l,rfl⟩,e⟩
  | succ k ih =>
    by_cases v : ∃ t, Win (b.part p t) k
    · obtain ⟨t,w⟩ := v
      exact ⟨t,w.wait⟩
    obtain ⟨x,w⟩ := h
    have key : ∃ t, ∀ i, b.live i → b.row i x → p i = t := by
      by_cases q : ∃ i, b.live i ∧ b.row i x
      · obtain ⟨i,l,r⟩ := q
        exact ⟨p i,fun j a z => s j i x a l z r⟩
      · exact ⟨0,fun i a z => False.elim (q ⟨i,a,z⟩)⟩
    obtain ⟨t,u⟩ := key
    refine ⟨t,x,fun y => ?_⟩
    obtain ⟨a,g⟩ := ih (b := (b.take x).block y) (fun i j z l m r o => s i j z l.1 m.1 r.1 o.1) (w y)
    by_cases e : a = t
    · subst a
      exact g.lift fun _ l => ⟨⟨⟨l.1.1,l.2⟩,l.1.2⟩,fun _ => Iff.rfl⟩
    · exfalso
      refine v ⟨a,g.lift ?_⟩
      intro i l
      refine ⟨⟨l.1.1,l.2⟩,fun z => ⟨fun r => r.1,fun r => ⟨r,?_⟩⟩⟩
      rintro rfl
      exact e (l.2.symm.trans (u _ l.1.1 r))

def Acyclic (b : Board) :=
  ∀ x, ∃ p, Separate (b.take x) p ∧
    ∀ i j, b.live i → b.live j → b.row i x → b.row j x → p i = p j → i = j

def Positive (b : Board) := ∀ i, b.live i → ∃ x, b.row i x

theorem Acyclic.sub (h : Acyclic b) (g : Incl c b) : Acyclic c := by
  intro x
  obtain ⟨p,s,e⟩ := h x
  exact ⟨p,fun i j y l m r t => s i j y (g i l).1 (g j m).1
    ⟨((g i l).2 y).mp r.1,r.2⟩ ⟨((g j m).2 y).mp t.1,t.2⟩,
    fun i j l m r t => e i j (g i l).1 (g j m).1
      (((g i l).2 x).mp r) (((g j m).2 x).mp t)⟩

theorem Acyclic.take (h : Acyclic b) (x : Nat) : Acyclic (b.take x) := by
  intro z
  obtain ⟨p,s,e⟩ := h z
  exact ⟨p,fun i j y l m r t => s i j y l m ⟨r.1.1,r.2⟩ ⟨t.1.1,t.2⟩,
    fun i j l m r t => e i j l m r.1 t.1⟩

def Apart (c d : Board) :=
  ∀ i j y, c.live i → d.live j → c.row i y → d.row j y → False

def Touch (b c : Board) (x : Nat) :=
  ∃ i, c.live i ∧ b.row i x ∧ ∀ j, c.live j → b.row j x → j = i

structure Glue (b c d : Board) (x : Nat) : Prop where
  cover : ∀ i, b.live i ↔ c.live i ∨ d.live i
  disjoint : ∀ i, c.live i → d.live i → False
  left : Incl c (b.take x)
  right : Incl d (b.take x)
  apart : Apart c d
  lt : Touch b c x
  rt : Touch b d x

inductive Witness : Board → Nat → Prop where
  | leaf {b : Board} {k : Nat} (i x : Nat) (one : ∀ j, b.live j ↔ j = i)
      (single : ∀ y, b.row i y ↔ y = x) : Witness b k
  | join {b c d : Board} {x k : Nat} (g : Glue b c d x) : Witness c k → Witness d k → Witness b (k+1)

theorem Witness.wait (h : Witness b k) : Witness b (k+1) := by
  induction h with
  | leaf i x a f => exact .leaf i x a f
  | join g _ _ l r => exact .join g l r

theorem Win.extend (h : Win b 1) (n : Nat) : Win b (n+1) := by
  induction n with
  | zero => exact h
  | succ _ ih => exact ih.wait

theorem Witness.play (h : Witness b k) : Win b (k+1) := by
  induction h with
  | @leaf b k i x a f =>
    have v : Win b 1 := ⟨x,fun y => ⟨i,⟨(a i).mpr rfl,
      fun r => r.2 ((f _).mp r.1)⟩,fun z r => r.2 ((f z).mp r.1)⟩⟩
    exact Win.extend v _
  | @join b c d x k g _ _ l r =>
    refine ⟨x,fun y => ?_⟩
    by_cases v : ∃ i, c.live i ∧ c.row i y
    · obtain ⟨i,z,w⟩ := v
      exact r.lift fun j t => ⟨⟨(g.right j t).1,fun u =>
        g.apart i j y z t w (((g.right j t).2 y).mpr u)⟩,(g.right j t).2⟩
    · exact l.lift fun j t => ⟨⟨(g.left j t).1,fun u =>
        v ⟨j,t,((g.left j t).2 y).mpr u⟩⟩,(g.left j t).2⟩

theorem characterization (a : Acyclic b) (z : Positive b) :
    Win b (k+1) ↔ ∃ c, Incl c b ∧ Witness c k := by
  refine ⟨?_,fun ⟨_,l,w⟩ => w.play.lift l⟩
  induction k generalizing b
  all_goals
    intro h
    by_cases sing : ∃ i x, b.live i ∧ ∀ y, b.row i y ↔ y = x
    · obtain ⟨i,x,l,v⟩ := sing
      exact ⟨⟨fun j => j = i,b.row⟩,fun j e => ⟨e.symm ▸ l,fun _ => Iff.rfl⟩,
        .leaf i x (fun _ => Iff.rfl) v⟩
    have pos (x : Nat) : Positive (b.take x) := by
      intro i l
      apply Classical.byContradiction
      intro q
      have eq : ∀ y, b.row i y → y = x := fun y r =>
        Classical.byContradiction fun u => q ⟨y,r,u⟩
      obtain ⟨y,r⟩ := z i l
      exact sing ⟨i,x,l,fun u => ⟨eq u,fun e => (show y = u from
        (eq y r).trans e.symm) ▸ r⟩⟩
  · obtain ⟨x,w⟩ := h
    obtain ⟨i,l,e⟩ := w x
    obtain ⟨y,r⟩ := pos x i l.1
    exact (e y r).elim
  · rename_i k ih
    by_cases prev : Win b (k+1)
    · obtain ⟨c,l,w⟩ := ih a z prev
      exact ⟨c,l,w.wait⟩
    obtain ⟨x,w⟩ := h
    obtain ⟨p,s,u⟩ := a x
    have side (y : Nat) : ∃ c t, Incl c (b.take x) ∧ Witness c k ∧
        (∀ i, c.live i → p i = t ∧ ¬(b.take x).row i y) ∧ Touch b c x := by
      obtain ⟨t,v⟩ := component (b := (b.take x).block y) (p := p)
        (fun i j r l m => s i j r l.1 m.1) (w y)
      have inc : Incl (((b.take x).block y).part p t) (b.take x) :=
        fun _ l => ⟨l.1.1,fun _ => Iff.rfl⟩
      obtain ⟨c,g,f⟩ := ih ((a.take x).sub inc) (fun i l => pos x i l.1.1) v
      have sub := g.trans inc
      have touch : ∃ i, c.live i ∧ b.row i x := by
        apply Classical.byContradiction
        intro q
        apply prev
        refine f.play.lift fun i l => ⟨(sub i l).1,fun r =>
          ((sub i l).2 r).trans ⟨fun z => z.1,fun z => ⟨z,?_⟩⟩⟩
        rintro rfl
        exact q ⟨i,l,z⟩
      obtain ⟨i,l,r⟩ := touch
      exact ⟨c,t,sub,f,fun j m => ⟨(g j m).1.2,(g j m).1.1.2⟩,i,l,r,
        fun j m v => u j i (sub j m).1 (sub i l).1 v r
          ((g j m).1.2.trans (g i l).1.2.symm)⟩
    obtain ⟨c,t,l,f,v,lt⟩ := side x
    obtain ⟨i,hc,r,u1⟩ := lt
    obtain ⟨y,hy⟩ := pos x i (l i hc).1
    obtain ⟨d,q,m,g,o,rt⟩ := side y
    have ne : t ≠ q := by
      intro e
      obtain ⟨j,hd,rj,_⟩ := rt
      have eq := u i j (l i hc).1 (m j hd).1 r rj
        ((v i hc).1.trans (e.trans (o j hd).1.symm))
      subst j
      exact (o i hd).2 hy
    refine ⟨⟨fun j => c.live j ∨ d.live j,b.row⟩,?_,.join (x := x) (c := c) (d := d)
      ⟨fun _ => Iff.rfl,?_,?_,?_,?_,⟨i,hc,r,u1⟩,rt⟩ f g⟩
    · rintro j (h|h)
      · exact ⟨(l j h).1,fun _ => Iff.rfl⟩
      · exact ⟨(m j h).1,fun _ => Iff.rfl⟩
    · exact fun j a b => ne ((v j a).1.symm.trans (o j b).1)
    · exact fun j h => ⟨.inl h,(l j h).2⟩
    · exact fun j h => ⟨.inr h,(m j h).2⟩
    · intro i j y h e r t
      have eq := s i j y (l i h).1 (m j e).1 (((l i h).2 y).mp r) (((m j e).2 y).mp t)
      exact ne ((v i h).1.symm.trans (eq.trans (o j e).1))

end Forest

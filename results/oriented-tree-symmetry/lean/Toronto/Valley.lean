import Toronto.Bypass

/-! Erase peaks to obtain two descending paths to a common node. -/
namespace Toronto.Tree.Fold
variable {V : Type} {T : Tree V} {l h : ℤ} {r x y u v : V} {i j : ℕ} {s : Bool}
  {D : T.DepthData l h r} {p q a b : Pt T} {m n t : Node D}

inductive Down {D : T.DepthData l h r} : Node D → Node D → Prop
  | stop {a b : Node D} : Same a b → Down a b
  | cons {a b c : Node D} : Across a b → b.k < a.k → Down b c → Down a c

theorem Down.pre (g : Down n t) (e : Same m n) : Down m t := by
  cases g with
  | stop f => exact .stop (e.trans f)
  | cons f lt rest => exact .cons (f.pre e) (by rw [e.depth]; exact lt) rest

theorem Down.le (g : Down m n) : n.k ≤ m.k := by
  induction g with
  | stop f => exact f.depth.ge
  | cons _ lt _ ih => exact le_trans ih lt.le

theorem Down.eq (g : Down m n) (h : m.k ≤ n.k) : Same m n := by
  cases g with
  | stop f => exact f
  | cons _ lt rest => exact False.elim (lt.not_ge (h.trans rest.le))

theorem Down.tail (g : Down m n) (e : Across n t) (d : t.k < n.k) : Down m t := by
  induction g with
  | stop f => exact (Down.cons e d (.stop (.refl _))).pre f
  | cons a b _ ih => exact .cons a b (ih e d)

def Valley (i : ℕ) (m n : Node D) := ∃ t, i ≤ t.k ∧ Down m t ∧ Down n t

theorem Valley.post (g : Valley i m n) (e : Same n t) : Valley i m t := by
  obtain ⟨a,b,c,d⟩ := g
  exact ⟨a,b,c,d.pre e.rev⟩

theorem Valley.step [Finite V] (ih : Shorten T l h) (g : Valley i m n)
    (e : Across n t) (bd : i ≤ t.k) : Valley i m t := by
  obtain ⟨a,b,c,d⟩ := g
  rcases e.slope with up|down
  · exact ⟨a,b,c,.cons e.rev (by omega) d⟩
  cases d with
  | stop f => exact ⟨t,bd,c.tail (e.pre f.rev) (by rw [← f.depth]; omega),.stop (.refl _)⟩
  | cons f lt rest =>
    exact ⟨a,b,c,rest.pre (cancel ih e.rev f.rev (.inl ⟨by omega,lt⟩))⟩

theorem Valley.minimum (g : Valley i m n) (a : m.k = i) (b : n.k = i) : Same m n := by
  obtain ⟨t,d,u,v⟩ := g
  exact (u.eq (a.le.trans d)).trans (v.eq (b.le.trans d)).rev

theorem Down.fixed [Finite V] (ih : Shorten T l h)
    (u : Down m t) (v : Down n t) (fm : m.Fixed) (fn : n.Fixed)
    (s : m.s = n.s) (c : C T l h m.s m.p.x n.p.x) : Same m n := by
  have d := ((m.face m.p.mem).move c).unique
    (show Face D m.s n.p.x n.k by rw [s]; exact n.face n.p.mem)
  induction u generalizing n with
  | stop a => exact a.trans (v.eq (d.symm.trans a.depth).le).rev
  | @cons m b t e lt rest rec =>
    cases v with
    | stop a => exact False.elim (lt.not_ge ((d.trans a.depth).le.trans rest.le))
    | @cons _ b' _ g lt' rest' =>
      obtain ⟨sb,cb⟩ := e.rev.parents g.rev s c lt (lt'.trans_eq d.symm)
      have eq := rec rest' (e.fixed lt fm) (g.fixed lt' fn) sb cb
        (by have := e.slope; have := g.slope; omega)
      exact cancel ih (e.post eq) g (.inr ⟨fm,fn,c⟩)

end Toronto.Tree.Fold

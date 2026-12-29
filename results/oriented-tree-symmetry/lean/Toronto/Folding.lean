import Toronto.Project
import Toronto.Depth
import Toronto.ReturnData

/-! Height induction for pointed returns. -/
namespace Toronto.Tree.Fold
variable {V : Type} {T : Tree V} {l h : ℤ} {r x y u v : V} {i j : ℕ} {s : Bool}
  {D : T.DepthData l h r} {p q a b : Pt T} {m n t : Node D}

def Folded (T : Tree V) (l h : ℤ) :=
  ∀ (s : Bool) (p q : Pt T), Path l h p q →
    (∃ w, T.z w = side s l h ∧ T.InComp (lo s l) (hi s h) w p.A ∧
      T.InComp (lo s l) (hi s h) w q.A) → P l h s p q

theorem shorten (bot : Folded T (l+1) h) (top : Folded T l (h-1)) : Shorten T l h := by
  intro s p q e a
  cases s
  · exact bot false _ _ e a
  · exact top true _ _ e a

def fixedNode (D : T.DepthData l h r) (s : Bool) (z : T.z r = side s l h)
    (p : Pt T) (c : T.InComp (lo s l) (hi s h) r p.A) : Node D where
  s := s
  p := p
  k := D.d r
  comp := fun _ hx => cWide (c hx)
  face := fun _ hx => ⟨r,(c hx).symm,z,rfl⟩

theorem foldStep [Finite V] (pos : l < h) (ih : Shorten T l h) : Folded T l h := by
  rintro s p q e ⟨w,z,a,b⟩
  have x := a p.mem
  have y := b q.mem
  rcases reach pos s e x.right with done|⟨v,f,t⟩
  · exact done
  have cw := cWide x
  have cv := cw.trans f.conn
  have data : Nonempty (T.DepthData l h w) := by
    cases s
    · exact T.depth_exists pos (.refl cw.left) cv z t
    · exact T.depth_exists pos cv (.refl cw.left) t z
  obtain ⟨D⟩ := data
  let m := fixedNode D s z p a
  let n := fixedNode D s z q b
  obtain ⟨_,_,u,v⟩ := project (m := m) (n := n) (i := 0) pos ih e
    (Nat.zero_le _) (Nat.zero_le _) (fun _ _ _ => Nat.zero_le _)
  exact (u.fixed ih v (fun _ hx => x.symm.trans (a hx))
    (fun _ hy => y.symm.trans (b hy)) rfl (x.symm.trans y)).2

theorem shorten_all [Finite V] (T : Tree V) (l h : ℤ) : Shorten T l h := by
  suffices f : ∀ k : ℕ, ∀ l h : ℤ, (h-l).toNat ≤ k → Folded T l h from
    shorten (f _ _ _ le_rfl) (f _ _ _ le_rfl)
  intro k
  induction k with
  | zero =>
    rintro l h d s p q _ ⟨w,_,a,_⟩
    have := (a p.mem).left
    cases s <;> simp [lo,hi,InBand] at this <;> omega
  | succ k ih =>
    intro l h d
    by_cases lt : l < h
    · exact foldStep lt (shorten (ih _ _ (by omega)) (ih _ _ (by omega)))
    rintro s p q _ ⟨w,_,a,_⟩
    have := (a p.mem).left
    cases s <;> simp [lo,hi,InBand] at this <;> omega

theorem peel [Finite V] (T : Tree V) : T.Peel := by
  intro l h p pos b
  constructor
  · intro no q e
    have ne : p.z ≠ l := fun z => no ⟨p,.refl b,z⟩
    exact (reach pos true e (by simp [lo,hi,InBand,Pt.z] at *; omega)).resolve_right no
  · intro no q e
    have ne : p.z ≠ h := fun z => no ⟨p,.refl b,z⟩
    exact (reach pos false e (by simp [lo,hi,InBand,Pt.z] at *; omega)).resolve_right no

theorem control [Finite V] (pos : l < h) (c : T.InComp l h r q.A)
    (z : q.z = side s l h) (D : T.DepthData l h r)
    (low : ∀ v, Path l h q v → (v.z = l ∨ v.z = h) → D.d q.x ≤ D.d v.x) :
    T.Control l h (lo s l) (hi s h) q := by
  intro x y hx hy e
  let m := actual D pos s (q.pick x hx) c ((q.level hx).trans z)
  let n := actual D pos s (q.pick y hy) c ((q.level hy).trans z)
  have depth := D.strong q.good.1 q.level (eitherSide z) c
  have dm : m.k = D.d q.x := depth hx q.mem
  have dn : n.k = D.d q.x := depth hy q.mem
  have valley : Valley (D.d q.x) m n := by
    refine project pos (shorten_all T l h) e dm.ge dn.ge ?_
    intro v g endv
    obtain ⟨u,hu,d⟩ := g.lift (show q.x ∈ m.p.A from q.mem)
    have zu := v.level hu
    have le : D.d q.x ≤ D.d u := low (v.pick u hu) d (by
      change T.z u = l ∨ T.z u = h
      rw [zu]; exact endv)
    exact le.trans_eq (D.strong v.good.1 v.level endv (g.carry m.comp) hu v.mem)
  have f := (valley.minimum dm dn).2
  exact ⟨f.conn,fun _ => f⟩

theorem extreme [Finite V] (T : Tree V) : T.Extreme := by
  classical
  rintro l h p pos c ⟨a,pa,za⟩ ⟨b,pb,zb⟩
  obtain ⟨D⟩ := T.depth_exists pos pa.conn pb.conn za zb
  let R (k : ℕ) := ∃ q, Path l h p q ∧ (q.z = l ∨ q.z = h) ∧ D.d q.x = k
  have ex : ∃ k, R k := ⟨_,a,pa,.inl za,rfl⟩
  obtain ⟨q,e,z,k⟩ := Nat.find_spec ex
  have low : ∀ v, Path l h q v → (v.z = l ∨ v.z = h) → D.d q.x ≤ D.d v.x := by
    intro v w t
    rw [k]
    exact Nat.find_min' ex (show R (D.d v.x) from ⟨v,e.trans w,t,rfl⟩)
  refine ⟨q,e,?_⟩
  rcases z with z|z
  · exact .inl ⟨z,control (s := false) pos (e.carry c) z D low⟩
  · exact .inr ⟨z,control (s := true) pos (e.carry c) z D low⟩

end Toronto.Tree.Fold

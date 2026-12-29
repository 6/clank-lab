import Toronto.Valley

/-! Decompose a pointed path into smaller-band segments. Only real
extreme lists are used as new nodes in the projection. -/
namespace Toronto.Tree.Fold
variable {V : Type} {T : Tree V} {l h : ℤ} {r x y u v : V} {i j : ℕ} {s : Bool}
  {D : T.DepthData l h r} {p q a b : Pt T} {m n t : Node D}

theorem eitherSide (e : p.z = side s l h) : p.z = l ∨ p.z = h := by
  cases s
  · exact .inl e
  · exact .inr e

def actual (D : T.DepthData l h r) (pos : l < h) (s : Bool) (p : Pt T)
    (c : T.InComp l h r p.A) (e : p.z = side s l h) : Node D where
  s := s
  p := p
  k := D.d p.x
  comp := c
  face := by
    intro x hx
    have z := (p.level hx).trans e
    exact ⟨x,.refl (by cases s <;> simp [InBand,lo,hi,side] at z ⊢ <;> omega),z,
      D.strong p.good.1 p.level (eitherSide e) c hx p.mem⟩

theorem splitLink (e : Link l h p q) (c : T.InComp l h r p.A)
    (hp : T.InBand (lo s l) (hi s h) p.x) :
    P l h s p q ∨ P l h (!s) p q ∨ Gate l h p q ∧ q.z = side (!s) l h := by
  cases e with
  | edge a b o =>
    have d := o.2.delta
    by_cases hq : T.InBand (lo s l) (hi s h) q.x
    · exact .inl (Link.edge hp hq o).path
    by_cases eq : h = l+1
    · exact .inr (.inr ⟨.inr ⟨eq,o⟩,by
        cases s <;> simp [lo,hi,side,InBand,Pt.z] at * <;> omega⟩)
    right; left
    apply Link.path
    apply Link.edge _ _ o <;> cases s <;> simp [lo,hi,InBand] at * <;> omega
  | @jump a b u v j =>
    have proper : l < a ∨ b < h := by
      by_contra no
      obtain rfl : l = a := by omega
      obtain rfl : h = b := by omega
      obtain ⟨x,hx,y,hy,bad⟩ := j.multi
      exact bad ((c hx).symm.trans (c hy))
    by_cases sub : lo s l ≤ a ∧ b ≤ hi s h
    · exact .inl (Link.jump sub.1 sub.2 j).path
    right; left
    apply Link.path
    apply Link.jump _ _ j <;> cases s <;> simp [lo,hi] at * <;> omega

theorem reach [Finite V] (pos : l < h) (s : Bool) (e : Path l h p q)
    (hp : T.InBand (lo s l) (hi s h) p.x) :
    P l h s p q ∨ ∃ v, Path l h p v ∧ v.z = side (!s) l h := by
  rcases trim s e hp with done|⟨u,v,a,o,z⟩
  · exact .inl done
  have b := pWide a
  exact .inr ⟨v,b.step (.edge b.conn.right (by
    cases s <;> simp [side,InBand,Pt.z] at z ⊢ <;> omega) o),z⟩

theorem overlap [Finite V] (e : P l h (!s) p q) (hp : T.InBand (lo s l) (hi s h) p.x) :
    P l h s p q ∨ ∃ v, P l h (!s) p v ∧ v.z = side (!s) l h := by
  have b := e.conn.left
  have x : T.InBand (l+1) (h-1) p.x := by
    cases s <;> simp [lo,hi,InBand] at hp b ⊢ <;> omega
  cases s
  · change Path (l+1) h p q at e
    rcases reach (by unfold InBand at x; omega) false e x with a|d
    · exact .inl (pSmall false a)
    · exact .inr d
  · change Path l (h-1) p q at e
    rcases reach (by unfold InBand at x; omega) true e x with a|d
    · exact .inl (pSmall true a)
    · exact .inr d

theorem project [Finite V] (pos : l < h) (ih : Shorten T l h)
    (e : Path l h m.p n.p) (hm : i ≤ m.k) (hn : i ≤ n.k)
    (low : ∀ v, Path l h m.p v → (v.z = l ∨ v.z = h) → i ≤ D.d v.x) :
    Valley i m n := by
  have walk : ∀ {q : Pt T}, Path l h m.p q → ∃ t, Valley i m t ∧ P l h t.s t.p q := by
    intro q w
    induction w with
    | refl =>
      exact ⟨m,⟨m,hm,.stop (.refl m),.stop (.refl m)⟩,.refl m.bound⟩
    | @step p q a link rec =>
      obtain ⟨t,g,u⟩ := rec
      rcases splitLink link (a.carry m.comp) u.conn.right with d|d|⟨gate,z⟩
      · exact ⟨t,g,u.trans d⟩
      · rcases overlap d u.conn.right with f|⟨v,f,z⟩
        · exact ⟨t,g,u.trans f⟩
        have av := a.trans (pWide f)
        let b := actual D pos (!t.s) v (av.carry m.comp) z
        have cross : Across t b := ⟨rfl,p,p,u,.inl rfl,f.rev⟩
        exact ⟨b,g.step ih cross (low v av (eitherSide z)),f.rev.trans d⟩
      · have aq := a.step link
        let b := actual D pos (!t.s) q (aq.carry m.comp) z
        have cross : Across t b := ⟨rfl,p,q,u,gate,.refl b.bound⟩
        exact ⟨b,g.step ih cross (low q aq (eitherSide z)),.refl b.bound⟩
  obtain ⟨t,g,u⟩ := walk e
  by_cases eq : t.s = n.s
  · exact g.post ⟨eq,u⟩
  exact g.step ih ⟨by cases a : t.s <;> cases b : n.s <;> simp_all,
    n.p,n.p,u,.inl rfl,.refl n.bound⟩ hn

end Toronto.Tree.Fold

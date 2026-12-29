import Toronto.DepthRoot

/-! A single depth for each strong extreme list. -/
namespace Toronto.Tree

variable {V : Type} {T : Tree V} {x y u v a b r : V} {l h : ℤ} {i j : ℕ}

namespace D

/-- Pair the shorter walk with the tail of the longer one. At the start,
absorption brings the product of the two values back to the root class. -/
theorem Reach.product (pos : l < h) (absorb : ∀ v, ¬Mark T l h r v)
    (p : Reach T l h r i x) (q : Reach T l h r (i + 2) y) :
    T.z x = T.z y ∧ Reach T l h r i (T.f x y) := by
  induction p generalizing y with
  | @zero x a =>
    cases q with
    | @step m _ _ p f =>
      cases p with
      | step p e =>
        cases p with
        | zero b =>
          have g := e.rebase b.symm
          have eq := g.symm.align f
          have same : Same T l h r (T.f r y) := by
            by_contra ne
            exact absorb m ⟨g,y,f,ne⟩
          have cy := (g.conn pos).trans (f.conn pos)
          have hxy := a.mul pos g cy eq (f.ends.2.refl pos)
          exact ⟨a.2.1.symm.trans eq,.zero (same.trans hxy)⟩
  | step p e ih =>
    cases q with
    | step q f =>
      obtain ⟨eq,w⟩ := ih q
      have c := (p.live pos).2.symm.trans (q.live pos).2
      exact ⟨by have := e.side; have := f.side; omega,w.step (e.mul pos f c eq)⟩

theorem Climb.same_parity (pos : l < h) (a : Climb T l h r x i)
    (b : Climb T l h r y j) (eq : T.z x = T.z y) : i % 2 = j % 2 := by
  have := a.parity pos
  have := b.parity pos
  omega

/-- The values strictly below maximum depth would form a proper nonempty
set stable under every move. -/
theorem uniform [Finite V] (pos : l < h) (er : End T l h r)
    (absorb : ∀ v, ¬Mark T l h r v) (nb : ∃ y, Link T l h r y)
    {A : Set V} (strong : T.Strong A) (live : ∀ ⦃x⦄, x ∈ A → Live T l h r x)
    (level : ∀ ⦃x y⦄, x ∈ A → y ∈ A → T.z x = T.z y) (hx : x ∈ A) (hy : y ∈ A) :
    depth T l h r x = depth T l h r y := by
  let d := depth T l h r
  obtain ⟨w,hw,m⟩ := maximum (S := fun v => v ∈ A) hx d
  have paths : ∀ ⦃v⦄, v ∈ A → Climb T l h r v (d v) := fun _ hv => (live hv).path pos er
  have parity : ∀ ⦃v⦄, v ∈ A → d v % 2 = d w % 2 :=
    fun _ hv => (paths hv).same_parity pos (paths hw) (level hv hw)
  let S := {v | v ∈ A ∧ d v + 2 ≤ d w}
  have no : ¬S.Nonempty := by
    intro ne
    have sub : A ⊆ S := by
      refine strong.2 S ne (fun _ h => h.1) ?_
      rintro u v ⟨hu,hs⟩ hv
      have pu := (paths hu).pad (j := d w - 2) nb (by omega) (by have := parity hu; omega)
      have pv : Reach T l h r (d w - 2 + 2) v := by
        rw [show d w - 2 + 2 = d w by omega]
        exact (paths hv).pad nb (m v hv) (parity hv)
      have h := (pu.product pos absorb pv).2.bound pos er
      change d (T.f u v) ≤ d w - 2 at h
      exact ⟨strong.1 hu hv,by omega⟩
    have : d w + 2 ≤ d w := (sub hw).2
    omega
  have all : ∀ ⦃u⦄, u ∈ A → d u = d w := by
    intro u hu
    have := m u hu
    have := parity hu
    by_contra h
    exact no ⟨u,hu,by omega⟩
  exact (all hx).trans (all hy).symm

end D

open D in
theorem depth_exists (T : Tree V) [Finite V] {l h : ℤ} {r x y : V} (pos : l < h)
    (cx : T.Conn l h r x) (cy : T.Conn l h r y) (bx : T.z x = l) (ty : T.z y = h) :
    Nonempty (T.DepthData l h r) := by
  obtain ⟨o,ho,root⟩ := root_exists (x := x) pos (r := r) ⟨.inl bx,cx⟩
  have live : ∀ {u}, T.Conn l h r u → End T l h u → Live T l h o u :=
    fun c e => ⟨e,ho.2.symm.trans c⟩
  have nb : ∃ y, Link T l h o y := by
    rcases ho.1 with e | e
    · exact ((live cy (.inr ty)).path pos ho.1).first (by omega)
    · exact ((live cx (.inl bx)).path pos ho.1).first (by omega)
  refine ⟨⟨depth T l h o,?_,?_,?_,?_,?_,?_⟩⟩
  · intro a b ha hb p
    exact Same.depth_eq o ⟨.inl ha,ha.trans hb.symm,by rw [bot ha]; exact p⟩
  · intro a b ha hb p
    exact Same.depth_eq o ⟨.inr ha,ha.trans hb.symm,by rw [top pos ha]; exact p⟩
  · intro a b ca p
    exact (link pos p).step pos ho.1 (live ca (.inl p.1))
  · intro a b u v ca p q c ab uv
    have e := link pos p
    have sm : Same T l h b v := ⟨.inr p.2.1,p.2.1.trans q.2.1.symm,by rw [top pos p.2.1]; exact c⟩
    have f := (link pos q).symm.rebase sm.symm
    have hv := e.transfer pos (live ca e.ends.1)
    rw [← sm.depth_eq o] at uv
    have s := e.symm.only pos f (e.symm.slope pos ho.1 hv ab) (f.slope pos ho.1 hv uv)
    rw [← bot p.1]; exact s.2.2
  · intro a b u v ca p q c ab uv
    have e := link pos p
    have sm : Same T l h a u := ⟨.inl p.1,p.1.trans q.1.symm,by rw [bot p.1]; exact c⟩
    have f := (link pos q).rebase sm.symm
    have hv := live ca e.ends.1
    rw [← sm.depth_eq o] at uv
    have s := e.only pos f (e.slope pos ho.1 hv ab) (f.slope pos ho.1 hv uv)
    rw [← top pos p.2.1]; exact s.2.2
  · intro A i strong hA hi all a b ha hb
    exact uniform pos ho.1 root nb strong
      (fun _ hx => live (all hx) (by unfold End; rw [hA hx]; exact hi))
      (fun _ _ hx hy => (hA hx).trans (hA hy).symm) ha hb

end Toronto.Tree

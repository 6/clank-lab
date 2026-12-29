import Toronto.ReturnData
import Toronto.Sync

/-! Transfer an invariant block back along a walk, then find one by induction
on the band height. A single proper nonempty block suffices for restriction. -/
namespace Toronto.Tree

variable {V : Type} {T : Tree V} {l h a b : ℤ} {p q : Pt T}

/-- Keep the tag fixed when multiplying two lifts of a link. -/
private theorem Link.witness (e : Link l h p q) :
    ∃ R : V → V → Prop, SD R p.A q.A ∧
      (∀ ⦃x y⦄ (hx : x ∈ p.A) (hy : y ∈ q.A),
        R x y → Path l h (p.pick x hx) (q.pick y hy)) ∧
      ∀ ⦃x y u v⦄, x ∈ p.A → y ∈ p.A → u ∈ q.A → v ∈ q.A →
        R x u → R y v → R (T.f x y) (T.f u v) := by
  cases e with
  | edge hp hq o =>
    refine ⟨T.Adj,o.1,?_,?_⟩
    · intro x y hx hy r
      refine Link.path (.edge ?_ ?_ ⟨o.1,r⟩)
      · change T.InBand l h x
        unfold InBand
        rw [p.level hx]
        exact hp
      change T.InBand l h y
      unfold InBand
      rw [q.level hy]
      exact hq
    intro x y u v hx hy hu hv r s
    exact (paired_step r s ((p.level hx).trans (p.level hy).symm)
      ((q.level hu).trans (q.level hv).symm)).1
  | @jump a b lo hi j =>
    refine ⟨T.Conn a b, j.sd, ?_, ?_⟩
    · intro x y hx hy r
      refine Link.path (.jump lo hi ⟨j.pos,?_,?_,j.sd,j.span,j.multi,r⟩)
      · change T.z x = _ ∨ T.z x = _
        rw [p.level hx]
        exact j.side
      exact (p.level hx).trans (j.level.trans (q.level hy).symm)
    intro x y u v hx hy hu hv r s
    have pin := p.level (p.good.1.1 hx hy)
    have pos := j.pos
    have xu := p.level hx
    have yv := p.level hy
    have up := (q.level hu).trans j.level.symm
    have vp := (q.level hv).trans j.level.symm
    rcases j.side with e|e
    · obtain ⟨i,pi,zi⟩ := (j.span _ hx).2
      obtain ⟨k,pk,zk⟩ := (j.span _ hy).2
      exact T.jump_mul pos (xu.trans e) (yv.trans e) (up.trans e) (vp.trans e)
        zi zk pi pk r s (pin.trans e)
    obtain ⟨i,pi,zi⟩ := (j.span _ hx).1
    obtain ⟨k,pk,zk⟩ := (j.span _ hy).1
    have z := T.flip.jump_mul (l := -b) (h := -a) (a := x) (b := y) (c := u)
      (d := v) (x := i) (y := k) (by omega)
      (by simp [flip,xu,e]) (by simp [flip,yv,e]) (by simp [flip,up,e])
      (by simp [flip,vp,e]) (by simp [flip,zi]) (by simp [flip,zk])
      (by simpa [conn_flip] using pi) (by simpa [conn_flip] using pk)
      (by simpa [conn_flip] using r) (by simpa [conn_flip] using s)
      (by simp [flip,pin,e])
    rw [conn_flip,neg_neg,neg_neg] at z
    exact z

def Split (l h : ℤ) (p : Pt T) :=
  ∃ S : Set V, S.Nonempty ∧ S ⊂ p.A ∧ T.Closed S ∧
    ∀ ⦃x y⦄ (hx : x ∈ p.A) (hy : y ∈ p.A),
      x ∈ S → Path l h (p.pick x hx) (p.pick y hy) → y ∈ S

private theorem Link.transfer (e : Link l h p q) (s : Split l h q) : Split l h p := by
  obtain ⟨S,ne,sub,cl,inv⟩ := s
  obtain ⟨R,sd,path,mul⟩ := e.witness
  let D := {x ∈ p.A | ∃ y ∈ S, R x y}
  have label : ∀ {x y}, x ∈ D → y ∈ q.A → R x y → y ∈ S := by
    rintro x y ⟨hx,z,hz,r⟩ hy t
    exact inv (sub.1 hz) hy hz ((path hx (sub.1 hz) r).rev.trans (path hx hy t))
  refine ⟨D,?_,⟨fun _ hx => hx.1,?_⟩,?_,?_⟩
  · obtain ⟨y,hy⟩ := ne
    obtain ⟨x,hx,r⟩ := sd.2 (sub.1 hy)
    exact ⟨x,hx,y,hy,r⟩
  · intro hD
    apply sub.2
    intro y hy
    obtain ⟨x,hx,r⟩ := sd.2 hy
    exact label (hD hx) hy r
  · rintro x y ⟨hx,u,hu,r⟩ ⟨hy,v,hv,t⟩
    exact ⟨p.good.1.1 hx hy,_,cl hu hv,mul hx hy (sub.1 hu) (sub.1 hv) r t⟩
  rintro x y hx hy ⟨_,u,hu,r⟩ walk
  obtain ⟨v,hv,t⟩ := sd.1 hy
  exact ⟨hy,v,inv (sub.1 hu) hv hu
    ((path hx (sub.1 hu) r).rev.trans (walk.trans (path hy hv t))),t⟩

theorem Path.transfer (e : Path l h p q) : Split l h q → Split l h p := by
  induction e with
  | refl => exact id
  | step _ a ih => exact fun s => ih (a.transfer s)

private theorem split_of_class
    (inside : T.InBand a b p.x)
    (separate : ¬ T.InComp a b p.x p.A)
    (closed : ∀ ⦃x y⦄, x ∈ p.A → y ∈ p.A → T.Conn a b p.x x → T.Conn a b p.x y →
      T.Conn a b p.x (T.f x y))
    (inv : ∀ ⦃x y⦄ (hx : x ∈ p.A) (hy : y ∈ p.A),
      Path l h (p.pick x hx) (p.pick y hy) → T.Conn a b x y) : Split l h p := by
  refine ⟨{x ∈ p.A | T.Conn a b p.x x},⟨p.x,p.mem,.refl inside⟩,
    ⟨fun _ hx => hx.1,fun hsub => separate fun _ hx => (hsub hx).2⟩,?_,?_⟩
  · rintro x y ⟨hx,s⟩ ⟨hy,t⟩
    exact ⟨p.good.1.1 hx hy,closed hx hy s t⟩
  exact fun _ _ hx hy v w => ⟨hy,v.2.trans (inv hx hy w)⟩

private theorem Split.extend (s : Split a b p)
    (ext : ∀ ⦃x y⦄ (hx : x ∈ p.A) (hy : y ∈ p.A),
      Path l h (p.pick x hx) (p.pick y hy) → Path a b (p.pick x hx) (p.pick y hy)) :
    Split l h p := by
  obtain ⟨S,n,u,c,i⟩ := s
  exact ⟨S,n,u,c,fun _ _ hx hy v w => i hx hy v (ext hx hy w)⟩

private theorem Path.repicks {i : ℤ} {x : V} (hx : x ∈ p.A)
    (no : ¬ ∃ q, Path l h p q ∧ q.z = i) :
    ¬ ∃ q, Path l h (p.pick x hx) q ∧ q.z = i := by
  rintro ⟨q,e,z⟩
  obtain ⟨y,hy,f⟩ := e.lift (x := p.x) p.mem
  exact no ⟨q.pick y hy,f,(q.level hy).trans z⟩

private theorem Pt.inside (pin : T.InBand l h p.x) {x : V} (hx : x ∈ p.A) :
    T.InBand l h x := by
  unfold InBand
  rw [p.level hx]
  exact pin

private theorem split_zero (pin : T.InBand l l p.x) : Split l l p := by
  apply split_of_class pin
  · intro c
    exact p.singleton_impossible fun _ hx => (c hx).flat.symm
  · intro x y _ _ cx cy
    rw [← cx.flat,← cy.flat,T.idem]
    exact .refl pin
  exact fun _ _ _ _ e => e.conn

/-- The least extreme in the connected component of lists determines which
side to peel. If all lists stay inside a single class, fold first. -/
theorem split_band (peel : T.Peel) (extreme : T.Extreme)
    (pin : T.InBand l h p.x) : Split l h p := by
  suffices aux : ∀ n : ℕ, ∀ ⦃l h : ℤ⦄ ⦃p : Pt T⦄,
      T.InBand l h p.x → h - l ≤ n → Split l h p from
    aux (h-l).toNat pin (by omega)
  intro n
  induction n with
  | zero =>
    intro l h p hp len
    have : l = h := by unfold InBand at hp; omega
    subst h
    exact split_zero hp
  | succ n ih =>
    intro l h p hp len
    by_cases pos : l < h
    case neg =>
      have : l = h := by unfold InBand at hp; omega
      subst h
      exact split_zero hp
    by_cases lo : ∃ q, Path l h p q ∧ q.z = l
    case neg =>
      have pe := (peel pos hp).1 lo (Path.refl hp)
      apply (ih pe.conn.left (by omega)).extend
      intro x y hx hy w
      exact (peel pos (p := p.pick x hx) (Pt.inside hp hx)).1 (Path.repicks hx lo) w
    by_cases hi : ∃ q, Path l h p q ∧ q.z = h
    case neg =>
      have pe := (peel pos hp).2 hi (Path.refl hp)
      apply (ih pe.conn.left (by omega)).extend
      intro x y hx hy w
      exact (peel pos (p := p.pick x hx) (Pt.inside hp hx)).2 (Path.repicks hx hi) w
    by_cases one : T.InComp l h p.x p.A
    case neg =>
      obtain ⟨u,pu,zu⟩ := lo
      obtain ⟨v,pv,zv⟩ := hi
      apply pu.transfer
      have sep : ¬ T.InComp l h u.x u.A := by
        intro c
        apply one
        intro x hx
        exact pu.conn.trans (pu.rev.carry c hx)
      apply split_of_class pu.conn.right sep
      · intro x y hx hy cx cy
        exact (T.bottom_closed l h u.x v.x pos zu zv (pu.rev.trans pv).conn
          ⟨cx,(u.level hx).trans zu⟩ ⟨cy,(u.level hy).trans zu⟩).1
      exact fun _ _ _ _ e => e.conn
    obtain ⟨q,pq,side⟩ := extreme pos one lo hi
    apply pq.transfer
    rcases side with ⟨z,c⟩ | ⟨z,c⟩
    · have pin' : T.InBand l (h-1) q.x := by
        change l ≤ q.z ∧ q.z ≤ h-1
        omega
      by_cases single : T.InComp l (h-1) q.x q.A
      · apply (ih pin' (by omega)).extend
        exact fun _ _ hx hy e => (c hx hy e).2 single
      obtain ⟨v,pv,zv⟩ := hi
      apply split_of_class pin' single
      · intro x y hx hy cx cy
        have a := T.bottom_compat pos z zv (pq.rev.trans pv).conn z z
          ((q.level hx).trans z) ((q.level hy).trans z)
          (.refl pq.conn.right) (.refl pq.conn.right) cx cy
        rw [T.idem] at a
        exact a
      exact fun _ _ hx hy e => (c hx hy e).1
    · have pin' : T.InBand (l+1) h q.x := by
        change l+1 ≤ q.z ∧ q.z ≤ h
        omega
      by_cases single : T.InComp (l+1) h q.x q.A
      · apply (ih pin' (by omega)).extend
        exact fun _ _ hx hy e => (c hx hy e).2 single
      obtain ⟨u,pu,zu⟩ := lo
      apply split_of_class pin' single
      · intro x y hx hy cx cy
        have a := T.top_compat pos z zu (pq.rev.trans pu).conn z z
          ((q.level hx).trans z) ((q.level hy).trans z)
          (.refl pq.conn.right) (.refl pq.conn.right) cx cy
        rw [T.idem] at a
        exact a
      exact fun _ _ hx hy e => (c hx hy e).1

private theorem Run.path_of_bounds (bounds : ∀ x, T.InBand l h x)
    {A B : Set V} {x y : V} (r : T.Run A x B y) :
    ∃ (g : T.Good A) (hx : x ∈ A) (k : T.Good B) (hy : y ∈ B),
      Path l h (⟨A,x,g,hx⟩ : Pt T) ⟨B,y,k,hy⟩ := by
  induction r with
  | refl g hx => exact ⟨g,hx,g,hx,.refl (bounds _)⟩
  | step _ k sd hz a ih =>
    obtain ⟨g,hx,_,_,e⟩ := ih
    exact ⟨g,hx,k,hz,e.step (.edge (bounds _) (bounds _) ⟨sd,a⟩)⟩

/-- The band containing all levels covers every ordinary return. -/
theorem ret [Finite V] (T : Tree V) (peel : T.Peel) (extreme : T.Extreme)
    (A : Set V) (g : T.Good A) :
    ∃ S : Set V, S.Nonempty ∧ S ⊂ A ∧ T.Closed S ∧
      ∀ ⦃x y⦄, x ∈ S → T.Run A x A y → y ∈ S := by
  obtain ⟨x,hx⟩ := g.2.1.nonempty
  obtain ⟨u,lo⟩ := Set.Finite.exists_minimalFor T.z Set.univ
    (Set.toFinite _) ⟨x,Set.mem_univ x⟩
  obtain ⟨v,hi⟩ := Set.Finite.exists_maximalFor T.z Set.univ
    (Set.toFinite _) ⟨x,Set.mem_univ x⟩
  have bounds : ∀ y, T.InBand (T.z u) (T.z v) y :=
    fun y => ⟨lo.le (Set.mem_univ y), (le_total (T.z y) (T.z v)).elim id
      (hi.2 (Set.mem_univ y))⟩
  obtain ⟨S,ne,sub,cl,inv⟩ := split_band (p := ⟨A,x,g,hx⟩) peel extreme (bounds x)
  refine ⟨S,ne,sub,cl,?_⟩
  intro a b ha r
  obtain ⟨_,h₁,_,h₂,e⟩ := r.path_of_bounds bounds
  exact inv h₁ h₂ ha e

end Toronto.Tree

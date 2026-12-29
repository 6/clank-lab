import Toronto.DepthGeom

/-! Distances on the boundary tree. Ascending paths can be extended along
any incident edge, cancelling the final step if the rank decreases. -/

namespace Toronto.Tree.D
variable {V : Type} {T : Tree V} {x y z r s t : V} {l h : ℤ} {i j : ℕ}

inductive Climb (T : Tree V) (l h : ℤ) (r : V) : V → ℕ → Prop
  | zero {x : V} : Same T l h r x → Climb T l h r x 0
  | succ {x y : V} {n : ℕ} : Climb T l h r x n → Link T l h x y →
      rk T l h r x < rk T l h r y → Climb T l h r y (n+1)

theorem Climb.change (c : Climb T l h r x i) (p : Same T l h x y) : Climb T l h r y i := by
  cases c with
  | zero hx => exact .zero (hx.trans p)
  | succ c e u => exact .succ c (e.symm.rebase p).symm (by rw [← p.rank]; exact u)

theorem Climb.live (pos : l < h) (c : Climb T l h r x i) : Live T l h r x := by
  induction c with
  | zero p => exact ⟨p.right,p.conn⟩
  | succ _ e _ ih => exact e.transfer pos ih

theorem Climb.extend (pos : l < h) (c : Climb T l h r x i) (e : Link T l h x y) :
    ∃ n, Climb T l h r y n ∧ (i + 1 = n ∨ n + 1 = i) := by
  rcases lt_or_gt_of_ne (e.diff r pos) with up|dn
  · exact ⟨_,.succ c e up,.inl rfl⟩
  cases c with
  | zero p =>
    have := (e.rebase p.symm).root pos
    rw [p.rank] at this; omega
  | succ c f u => exact ⟨_,c.change (f.symm.only pos e u dn),.inr rfl⟩

theorem Climb.unique (pos : l < h) (c : Climb T l h r x i) (d : Climb T l h r x j) :
    i = j := by
  induction c generalizing j with
  | zero p =>
    cases d with
    | zero => rfl
    | succ _ e u =>
      have := (e.symm.rebase p.symm).root pos
      rw [p.rank] at this; omega
  | succ c e u ih =>
    cases d with
    | zero p =>
      have := (e.symm.rebase p.symm).root pos
      rw [p.rank] at this; omega
    | succ d f v =>
      exact congrArg Nat.succ (ih (d.change (f.symm.only pos e.symm v u)))

theorem edge_climb (pos : l < h) (c : Climb T l h r x i)
    (ey : End T l h y)
    (path : T.Adj x y ∨ ∃ u v, T.Adj x u ∧ T.Conn (l+1) (h-1) u v ∧ T.Adj v y) :
    ∃ n, Climb T l h r y n := by
  have ex := (c.live pos).1
  by_cases he : T.z x = T.z y
  · refine ⟨i,c.change ⟨ex,he,?_⟩⟩
    rcases path with e|⟨u,v,f,p,g⟩
    · have := edgeHeight e; omega
    rcases ex with hx|hx
    · rw [bot hx]
      have q := p.mono (a := l) (by omega) le_rfl
      exact ((Conn.step (.refl (by unfold InBand; omega)) f q.left).trans q).step g
        (by unfold InBand; omega)
    · rw [top pos hx]
      have q := p.mono (b := h) le_rfl (by omega)
      exact ((Conn.step (.refl (by unfold InBand; omega)) f q.left).trans q).step g
        (by unfold InBand; omega)
  have e : Link T l h x y := by
    refine ⟨x,y,ex.refl pos,ey.refl pos,?_⟩
    rcases ex with hx|hx
    · exact .inl ⟨hx,by unfold End at ey; omega,path⟩
    · refine .inr ⟨by unfold End at ey; omega,hx,?_⟩
      rcases path with p|⟨u,v,f,p,g⟩
      · exact .inl p.symm
      · exact .inr ⟨v,u,g.symm,p.symm,f.symm⟩
  obtain ⟨n,cn,_⟩ := c.extend pos e
  exact ⟨n,cn⟩

/-- While following a band walk, keep a projected path to the last extreme
visited and, when needed, the remaining segment in the strict interior. -/
theorem climb (pos : l < h) (er : End T l h r) (ex : End T l h x) (p : T.Conn l h r x) :
    ∃ n, Climb T l h r x n := by
  suffices (∃ n, Climb T l h r x n) ∨
      (∃ n y u, Climb T l h r y n ∧ T.Adj y u ∧ T.Conn (l+1) (h-1) u x) by
    rcases this with h|⟨_,_,_,_,_,q⟩
    · exact h
    · have := q.right; unfold InBand End at *; omega
  clear ex
  induction p with
  | refl => exact .inl ⟨0,.zero (er.refl pos)⟩
  | @step x z _ e hz ih =>
    by_cases f : End T l h z
    · left
      rcases ih with ⟨n,c⟩|⟨n,y,u,c,g,p⟩
      · exact edge_climb pos c f (.inl e)
      · exact edge_climb pos c f (.inr ⟨_,_,g,p,e⟩)
    · right
      have hz' : T.InBand (l+1) (h-1) z := by unfold End InBand at *; omega
      rcases ih with ⟨n,c⟩|⟨n,y,u,c,g,p⟩
      · exact ⟨n,_,_,c,e,.refl hz'⟩
      · exact ⟨n,_,_,c,g,p.step e hz'⟩

noncomputable def depth (T : Tree V) (l h : ℤ) (r x : V) :=
  sInf {n | Climb T l h r x n}

theorem Climb.depth_eq (pos : l < h) (c : Climb T l h r x i) : depth T l h r x = i :=
  Climb.unique pos (Nat.sInf_mem (s := {n | Climb T l h r x n}) ⟨i,c⟩) c

theorem Live.path (pos : l < h) (er : End T l h r) (e : Live T l h r x) :
    Climb T l h r x (depth T l h r x) := by
  obtain ⟨n,p⟩ := climb pos er e.1 e.2
  rw [p.depth_eq pos]; exact p

theorem Same.depth_eq (r : V) (e : Same T l h x y) : depth T l h r x = depth T l h r y := by
  have h : {n | Climb T l h r x n} = {n | Climb T l h r y n} :=
    Set.ext fun _ => ⟨fun c => c.change e,fun c => c.change e.symm⟩
  unfold depth; rw [h]

theorem Link.step (pos : l < h) (er : End T l h r) (ex : Live T l h r x)
    (e : Link T l h x y) : depth T l h r x + 1 = depth T l h r y ∨
    depth T l h r y + 1 = depth T l h r x := by
  obtain ⟨n,p,eq⟩ := (ex.path pos er).extend pos e
  rw [p.depth_eq pos]; exact eq

theorem Link.slope (pos : l < h) (er : End T l h r) (ex : Live T l h r x)
    (e : Link T l h x y) (hl : depth T l h r y < depth T l h r x) :
    rk T l h r y < rk T l h r x := by
  rcases lt_or_gt_of_ne (e.diff r pos) with u | v
  · have := ((ex.path pos er).succ e u).depth_eq pos; omega
  · exact v

theorem Climb.parity (pos : l < h) (c : Climb T l h r x i) :
    (i % 2 = 0 ↔ T.z r = T.z x) := by
  induction c with
  | zero p => exact iff_of_true rfl p.2.1
  | succ c e _u ih =>
    have sides := e.side
    have b : End T l h r := by
      clear sides ih e _u
      induction c with
      | zero p => exact p.1
      | succ _ _ _ i => exact i
    unfold End at b; omega

theorem Climb.first (c : Climb T l h r x i) (z : T.z r ≠ T.z x) :
    ∃ y, Link T l h r y := by
  have ne : i ≠ 0 := by
    rintro rfl
    cases c with
    | zero p => exact z p.2.1
  clear z
  induction c with
  | zero => exact (ne rfl).elim
  | @succ a b n p q _ ih =>
    cases p with
    | zero s => exact ⟨b,q.rebase s.symm⟩
    | succ => exact ih (Nat.succ_ne_zero _)

/-- Exact walk length allowing backtracking. -/
inductive Reach (T : Tree V) (l h : ℤ) (r : V) : ℕ → V → Prop
  | zero {x : V} : Same T l h r x → Reach T l h r 0 x
  | step {x y : V} {n : ℕ} : Reach T l h r n x → Link T l h x y → Reach T l h r (n+1) y

theorem Reach.live (pos : l < h) (p : Reach T l h r i x) : Live T l h r x := by
  induction p with
  | zero e => exact ⟨e.right,e.conn⟩
  | step _ e ih => exact e.transfer pos ih

theorem Reach.bound (pos : l < h) (er : End T l h r) (p : Reach T l h r i x) :
    depth T l h r x ≤ i := by
  induction p with
  | zero e => exact ((Climb.zero e).depth_eq pos).le
  | step p e ih => have := e.step pos er (p.live pos); omega

theorem Reach.pad (nb : ∃ y, Link T l h r y) (p : Reach T l h r i x) :
    Reach T l h r (i+2) x := by
  obtain ⟨y,e⟩ : ∃ y, Link T l h x y := by
    cases p with
    | zero q => obtain ⟨y,e⟩ := nb; exact ⟨y,e.rebase q⟩
    | step _ e => exact ⟨_,e.symm⟩
  exact (p.step e).step e.symm

theorem Climb.pad (nb : ∃ y, Link T l h r y) (p : Climb T l h r x i)
    (le : i ≤ j) (par : i % 2 = j % 2) : Reach T l h r j x := by
  have q : Reach T l h r i x := by
    clear le par
    induction p with
    | zero e => exact .zero e
    | succ _ e _ ih => exact .step ih e
  obtain ⟨k,rfl⟩ : ∃ k, j = i + 2*k := ⟨(j-i)/2,by omega⟩
  clear le par
  induction k with
  | zero => exact q
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc]; exact ih.pad nb
end Toronto.Tree.D

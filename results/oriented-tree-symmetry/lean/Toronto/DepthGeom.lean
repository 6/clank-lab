import Toronto.DepthData

/-!
The projected tree can be handled without contracting any edges. Regard
a class as the entire component obtained by omitting the far boundary.
At height at least two, opposite classes forming a crossing intersect.
Root the original tree at any extreme vertex. The closest point of the
farther class then belongs to both classes. This gives a ranking with
at most one lower neighbor. Intersections are connected by the same
rooted-path argument.
-/

namespace Toronto.Tree

variable {V : Type} {T : Tree V} {x y z s t : V} {l h a b : ℤ}

namespace D

def graph (T : Tree V) : SimpleGraph V where
  Adj := T.Adj
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by
    intro x hx
    have := T.rise (Or.elim hx id id)
    omega⟩

theorem isTree (T : Tree V) : (graph T).IsTree := T.tree _ (fun _ _ => Iff.rfl)

noncomputable def ht (T : Tree V) (r : V) := (graph T).dist r

variable {r : V}

theorem updown (r : V) (e : T.Adj x y) :
    ht T r x = ht T r y + 1 ∨ ht T r y = ht T r x + 1 :=
  (isTree T).dist_eq_dist_add_one_of_adj r e

theorem parent (eu : T.Adj x y) (ev : T.Adj x z) (hu : ht T r y < ht T r x)
    (hv : ht T r z < ht T r x) : y = z := by
  obtain ⟨p, hp, ep⟩ := (isTree T).connected.exists_path_of_dist r x
  have aux : ∀ {u}, (graph T).Adj x u → ht T r u < ht T r x → u = p.penultimate := by
    intro u e h
    apply (isTree T).isAcyclic.eq_penultimate_of_adj_end hp e
    obtain ⟨q, hq, eq⟩ := (isTree T).connected.exists_path_of_dist r u
    apply (isTree T).isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath hp hq e
    intro hx
    rw [(isTree T).isAcyclic.path_concat hp hq e hx, p.length_concat] at eq
    unfold ht at h
    omega
  exact (aux eu hu).trans (aux ev hv).symm

inductive Down (T : Tree V) (r : V) (l h : ℤ) (x : V) : V → Prop
  | refl : T.InBand l h x → Down T r l h x x
  | push {y z : V} : Down T r l h x y → T.Adj y z → ht T r y < ht T r z →
      T.InBand l h z → Down T r l h x z

theorem Down.conn (p : Down T r l h x y) : T.Conn l h x y := by
  induction p with
  | refl hx => exact .refl hx
  | push _ e _ hz ih => exact ih.step e hz

theorem Down.le (p : Down T r l h x y) : ht T r x ≤ ht T r y := by
  induction p with
  | refl => exact le_rfl
  | push _ _ e _ ih => exact ih.trans e.le

theorem Down.eq (p : Down T r l h x y) (e : ht T r y ≤ ht T r x) : x = y := by
  cases p with
  | refl => rfl
  | push q _ f _ => have := q.le; omega

theorem down_of_min (p : T.Conn l h x y) (m : ∀ u, T.Conn l h x u → ht T r x ≤ ht T r u) :
    Down T r l h x y := by
  induction p with
  | refl hx => exact .refl hx
  | @step y z p e hz ih =>
    rcases updown r e with h | h
    · cases ih with
      | refl => have := m z (p.step e hz); omega
      | push q f g _ =>
        have he := parent e f.symm (by omega : ht T r z < ht T r y) g
        exact he.symm ▸ q
    · exact ih.push e (by omega) hz

theorem Down.compare (p : Down T r l h x z) (q : Down T r a b y z)
    (e : ht T r x ≤ ht T r y) : Down T r l h x y := by
  induction p with
  | refl hx =>
    have := q.eq e
    subst y; exact .refl hx
  | push p f g hz ih =>
    cases q with
    | refl => exact p.push f g hz
    | push q f' g' _ =>
      have := parent f.symm f'.symm g g'
      subst_vars
      exact ih q

theorem Down.inter (p : Down T r l (h-1) x y) (q : Down T r (l+1) h x y) :
    T.Conn (l+1) (h-1) x y := by
  induction p with
  | refl hx => exact .refl ⟨q.conn.left.1,hx.2⟩
  | push p f g hz ih =>
    cases q with
    | refl => have := p.le; omega
    | push q f' g' hz' =>
      have := parent f.symm f'.symm g g'
      subst_vars
      exact (ih q).step f ⟨hz'.1,hz.2⟩

end D

theorem interior (p : T.Conn l (h-1) x y) (q : T.Conn (l+1) h x y) :
    T.Conn (l+1) (h-1) x y := by
  have e : D.ht T x x = 0 := SimpleGraph.dist_self
  exact (D.down_of_min (r := x) p (by intro u _; omega)).inter
    (D.down_of_min q (by intro u _; omega))

namespace D

variable (T) (l h)

def End (x : V) := T.z x = l ∨ T.z x = h
/-- The full component of an extreme vertex after the opposite side is deleted. -/
def C (x : V) := if T.z x = l then T.Conn l (h-1) x else T.Conn (l+1) h x
def Same (x y : V) := End T l h x ∧ T.z x = T.z y ∧ C T l h x y
/-- Incidence on representatives. The crossing endpoints may vary within their classes. -/
def Link (x y : V) := ∃ a b, Same T l h x a ∧ Same T l h y b ∧
    (T.Cross l h a b ∨ T.Cross l h b a)
def Live (r x : V) := End T l h x ∧ T.Conn l h r x

variable {T l h} {r u v : V}

theorem bot (q : T.z x = l) :
    C T l h x = T.Conn l (h-1) x := by simp [C,q]

theorem top (pos : l < h) (q : T.z x = h) :
    C T l h x = T.Conn (l+1) h x := by simp [C,q,ne_of_gt pos]

theorem End.refl (e : End T l h x) (pos : l < h) : Same T l h x x := by
  refine ⟨e,rfl,?_⟩
  rcases e with f | f
  · rw [bot f]; exact .refl (by unfold InBand; omega)
  · rw [top pos f]; exact .refl (by unfold InBand; omega)

theorem Same.right (p : Same T l h x y) : End T l h y := by unfold End; rw [← p.2.1]; exact p.1

theorem Same.class_eq (p : Same T l h x y) : C T l h x = C T l h y := by
  funext z
  have e := p.2.2
  unfold C at *
  rw [← p.2.1]
  by_cases w : T.z x = l <;> simp only [w, ↓reduceIte] at e ⊢ <;> exact propext ⟨e.symm.trans,e.trans⟩

theorem Same.symm (p : Same T l h x y) : Same T l h y x := by
  refine ⟨p.right,p.2.1.symm,?_⟩
  have e := p.2.2
  unfold C at *
  rw [← p.2.1]
  by_cases w : T.z x = l <;> simp only [w, ↓reduceIte] at e ⊢ <;> exact e.symm

theorem Same.trans (p : Same T l h x y) (q : Same T l h y z) : Same T l h x z :=
  ⟨p.1, p.2.1.trans q.2.1, by rw [p.class_eq]; exact q.2.2⟩

theorem Same.conn (p : Same T l h x y) : T.Conn l h x y := by
  have e := p.2.2
  unfold C at e
  split at e <;> exact e.mono (by omega) (by omega)

theorem Same.transfer (p : Same T l h x y) (e : Live T l h r x) : Live T l h r y :=
  ⟨p.right,e.2.trans p.conn⟩

theorem Live.refl (e : Live T l h r x) (pos : l < h) : Same T l h x x := e.1.refl pos

theorem link (pos : l < h) (e : T.Cross l h x y) : Link T l h x y :=
  ⟨x,y,End.refl (.inl e.1) pos,End.refl (.inr e.2.1) pos,.inl e⟩

theorem Link.symm (e : Link T l h x y) : Link T l h y x := by
  obtain ⟨a,b,p,q,f⟩ := e
  exact ⟨b,a,q,p,f.symm⟩

theorem Link.rebase (e : Link T l h x y) (p : Same T l h x u) : Link T l h u y := by
  obtain ⟨a,b,q,s,f⟩ := e
  exact ⟨a,b,p.symm.trans q,s,f⟩

theorem Link.side (e : Link T l h x y) :
    (T.z x = l ∧ T.z y = h) ∨ (T.z x = h ∧ T.z y = l) := by
  obtain ⟨a,b,p,q,f⟩ := e
  rw [p.2.1,q.2.1]
  exact f.elim (fun h => .inl ⟨h.1,h.2.1⟩) (fun h => .inr ⟨h.2.1,h.1⟩)

theorem Link.align (e : Link T l h x y) (f : Link T l h x z) : T.z y = T.z z := by
  have := e.side; have := f.side; omega

theorem Link.conn (pos : l < h) (e : Link T l h x y) : T.Conn l h x y := by
  have aux : ∀ {a b}, T.Cross l h a b → T.Conn l h a b := by
    intro a b c
    rcases c with ⟨ha,hb,e | ⟨u,v,eu,p,ev⟩⟩
    · exact .step (.refl (by unfold InBand; omega)) e (by unfold InBand; omega)
    · have q := p.mono (a := l) (b := h) (by omega) (by omega)
      exact ((Conn.step (.refl (by unfold InBand; omega)) eu q.left).trans q).step ev
        (by unfold InBand; omega)
  obtain ⟨a,b,p,q,f⟩ := e
  exact p.conn.trans ((f.elim aux (fun h => (aux h).symm)).trans q.conn.symm)

theorem Link.transfer (pos : l < h) (p : Link T l h x y) (e : Live T l h r x) : Live T l h r y :=
  ⟨p.side.elim (fun h => .inr h.2) (fun h => .inl h.2),e.2.trans (p.conn pos)⟩

theorem common (p : End T l h x) (eq : T.z x = T.z y)
    (e : C T l h x u) (f : C T l h y u) : Same T l h x y := by
  refine ⟨p,eq,?_⟩
  unfold C at e f ⊢
  rw [← eq] at f
  by_cases w : T.z x = l <;> simp only [w, ↓reduceIte] at e f ⊢ <;> exact e.trans f.symm

theorem edgeHeight (e : T.Adj x y) : T.z x = T.z y + 1 ∨ T.z y = T.z x + 1 :=
  e.elim (fun h => .inr (T.rise h)) (fun h => .inl (T.rise h))

theorem one (p : T.Conn l h x y) (eq : l = h) : x = y := by
  cases p with
  | refl => rfl
  | step p e hz =>
    have := p.right; unfold InBand at *
    have := edgeHeight e; omega

theorem trivialC (pos : h = l + 1) (p : C T l h x y) : x = y := by
  unfold C at p
  split at p <;> exact one p (by omega)

theorem Link.short (e : Link T l h x y) (eq : h = l + 1) : T.Adj x y := by
  obtain ⟨a,b,p,q,f⟩ := e
  rw [trivialC eq p.2.2,trivialC eq q.2.2]
  rcases f with ⟨_,_,h | ⟨_,_,_,c,_⟩⟩ | ⟨_,_,h | ⟨_,_,_,c,_⟩⟩
  · exact h
  · have := c.left; unfold InBand at this; omega
  · exact h.symm
  · have := c.left; unfold InBand at this; omega

theorem Link.meet (e : Link T l h x y) (m : l + 1 < h) :
    ∃ u, C T l h x u ∧ C T l h y u := by
  have aux : ∀ {a b}, T.Cross l h a b → ∃ u, C T l h a u ∧ C T l h b u := by
    rintro a b ⟨ha,hb,e | ⟨u,v,f,g,j⟩⟩
    · have := edgeHeight e; omega
    · rw [bot ha,top (by omega) hb]
      refine ⟨v,(Conn.step (.refl ?_) f ?_).trans (g.mono (by omega) le_rfl),
        Conn.step (.refl ?_) j.symm ?_⟩ <;>
        have := g.left <;> have := g.right <;> unfold InBand at * <;> omega
  obtain ⟨a,b,p,q,f⟩ := e
  rw [p.class_eq,q.class_eq]
  rcases f with h|h
  · exact aux h
  · obtain ⟨u,hu,hv⟩ := aux h; exact ⟨u,hv,hu⟩


theorem maximum [Finite V] {S : V → Prop} {x} (hx : S x) (d : V → ℕ) :
    ∃ y, S y ∧ ∀ u, S u → d u ≤ d y := by
  classical
  let s := {u | S u}.toFinite
  obtain ⟨u,hu,hmax⟩ := s.toFinset.exists_max_image d ⟨x,s.mem_toFinset.mpr hx⟩
  exact ⟨u,s.mem_toFinset.mp hu,fun v hv => hmax v (s.mem_toFinset.mpr hv)⟩

noncomputable def near (T : Tree V) (l h : ℤ) (r x : V) : ℕ :=
  sInf { n | ∃ u, C T l h x u ∧ ht T r u = n }

theorem nearest (r : V) (pos : l < h) (e : End T l h x) :
    ∃ u, C T l h x u ∧ ht T r u = near T l h r x ∧
      ∀ v, C T l h x v → ht T r u ≤ ht T r v := by
  let S := { n | ∃ u, C T l h x u ∧ ht T r u = n }
  have hS : S.Nonempty := ⟨_,x,(e.refl pos).2.2,rfl⟩
  obtain ⟨u,p,q⟩ := (show sInf S ∈ S from Nat.sInf_mem hS)
  exact ⟨u,p,q,fun v hv => q ▸ Nat.sInf_le (show ht T r v ∈ S from ⟨v,hv,rfl⟩)⟩

/-- Break distance ties in favor of the bottom class. This rank orders neighbors
strictly, but its differences need not be one. -/
noncomputable def rk (T : Tree V) (l h : ℤ) (r x : V) : ℕ :=
  2 * near T l h r x + (if T.z x = l then 0 else 1)

theorem Same.rank (r : V) (p : Same T l h x y) : rk T l h r x = rk T l h r y := by
  unfold rk near
  rw [p.class_eq,p.2.1]

theorem Link.diff (r : V) (pos : l < h) (e : Link T l h x y) :
    rk T l h r x ≠ rk T l h r y := by
  have := e.side
  unfold rk
  split_ifs <;> omega

theorem near_le (p : rk T l h r x < rk T l h r y) :
    near T l h r x ≤ near T l h r y := by
  unfold rk at p
  split_ifs at p <;> omega

theorem Link.ends (e : Link T l h x y) : End T l h x ∧ End T l h y :=
  e.side.elim (fun h => ⟨.inl h.1,.inr h.2⟩) (fun h => ⟨.inr h.1,.inl h.2⟩)

/-- Lower neighbors all contain the closest point of the given class when
there is an interior. At unit height use the original tree directly. -/
theorem Link.only (pos : l < h) (e : Link T l h x y) (f : Link T l h x z)
    (hy : rk T l h r y < rk T l h r x) (hz : rk T l h r z < rk T l h r x) :
    Same T l h y z := by
  by_cases he : h = l + 1
  · have eq : ∀ {x}, End T l h x → ht T r x = near T l h r x := by
      intro a ha
      obtain ⟨u,hu,hv,_⟩ := nearest r pos ha
      rw [← trivialC he hu] at hv; exact hv
    have ey := e.short he
    have ez := f.short he
    have iy := updown r ey
    have iz := updown r ez
    have my := near_le hy
    have mz := near_le hz
    rw [← eq e.ends.2,← eq e.ends.1] at my
    rw [← eq f.ends.2,← eq f.ends.1] at mz
    have := parent ey ez (by omega : ht T r y < ht T r x) (by omega)
    rw [← this]
    exact e.ends.2.refl pos
  obtain ⟨u,pu,eu,mu⟩ := nearest r pos e.ends.1
  have aux : ∀ {w}, Link T l h x w → rk T l h r w < rk T l h r x → C T l h w u := by
    intro w g hg
    obtain ⟨v,pv,ev,mv⟩ := nearest r pos g.ends.2
    have le : ht T r v ≤ ht T r u := by rw [ev,eu]; exact near_le hg
    obtain ⟨t,px,pw⟩ := g.meet (by omega)
    unfold C at pu mu pv mv px pw ⊢
    split_ifs at pu mu pv mv px pw ⊢ <;>
      have du := down_of_min (r := r) (pu.symm.trans px)
        (fun z c => mu z (pu.trans c)) <;>
      have dv := down_of_min (r := r) (pv.symm.trans pw)
        (fun z c => mv z (pv.trans c)) <;>
      exact pv.trans (dv.compare du le).conn
  exact common e.ends.2 (e.align f) (aux e hy) (aux f hz)

theorem Link.root (pos : l < h) (e : Link T l h r y) :
    rk T l h r r < rk T l h r y := by
  have rr : near T l h r r = 0 := by
    obtain ⟨u,_,hu,hmin⟩ := nearest r pos e.ends.1
    have := hmin r (e.ends.1.refl pos).2.2
    have : ht T r r = 0 := SimpleGraph.dist_self
    omega
  obtain ⟨v,hv,ev,_⟩ := nearest r pos e.ends.2
  have vn : v ≠ r := by
    rintro rfl
    rcases e.side with ⟨x,y⟩ | ⟨x,y⟩
    · rw [top pos y] at hv
      have := hv.right.1; omega
    · rw [bot y] at hv
      have := hv.right.2; omega
  have nz : ht T r v ≠ 0 := fun h => vn ((isTree T).connected.dist_eq_zero_iff.mp h).symm
  unfold rk; split_ifs <;> omega

end D
end Toronto.Tree

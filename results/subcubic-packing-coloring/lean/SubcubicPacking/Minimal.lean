-- A minimal counterexample is cubic, and meets the triangle theorem's input.
import Mathlib
import SubcubicPacking.PetersenColorings
import SubcubicPacking.Degree

namespace SubcubicPacking
open Classical
set_option linter.all false
variable {V : Type} {G : SimpleGraph V}

def Packable (G : SimpleGraph V) : Prop := ∃ c, Good G c

/-- At most three neighbors, stated for four given neighbors. -/
def Subcubic (G : SimpleGraph V) : Prop :=
  ∀ {x a b c d}, G.Adj x a → G.Adj x b → G.Adj x c → G.Adj x d →
    a ≠ b → a ≠ c → b ≠ c → d = a ∨ d = b ∨ d = c

/-- The theorem for all smaller graphs. -/
def Below (n : Nat) : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W), Fintype.card W < n → H.Connected → Subcubic H →
    ¬ Nonempty (H ≃g petersen) → Packable H

theorem closed_all (h : G.Connected) (S : V → Prop) (ne : ∃ x, S x)
    (cl : ∀ x y, S x → G.Adj x y → S y) : ∀ y, S y := by
  obtain ⟨x,sx⟩ := ne
  intro y
  obtain ⟨p⟩ := h.preconnected x y
  induction p with
  | nil => exact sx
  | cons e _ ih => exact ih (cl _ _ sx e)

theorem conn_of_closed (ne : Nonempty V)
    (h : ∀ S : V → Prop, (∃ x, S x) → (∀ x y, S x → G.Adj x y → S y) → ∀ y, S y) :
    G.Connected := by
  refine ⟨fun x y => ?_⟩
  exact h (G.Reachable x) ⟨x,.refl x⟩ (fun a b r e => r.trans e.reachable) y

def tr (G : SimpleGraph V) (s : Subcubic G) : TriangleRestriction.Graph V where
  E := G.Adj
  sym := fun h => h.symm
  irr := fun h => h.ne
  deg := fun a b c d x y z => s a b c d x y z

/-- Suppress `v`, joining its neighbors. -/
def drop (G : SimpleGraph V) (v : V) : SimpleGraph {x // x ≠ v} where
  Adj x y := G.Adj x y ∨ (x ≠ y ∧ G.Adj v x ∧ G.Adj v y)
  symm := ⟨fun _ _ h => h.elim (fun e => .inl e.symm) fun e => .inr ⟨e.1.symm,e.2.2,e.2.1⟩⟩
  loopless := ⟨fun _ h => h.elim (fun e => e.ne rfl) fun e => e.1 rfl⟩

variable {v : V}

theorem drop_conn (h : G.Connected) (ne : ∃ x, x ≠ v) : (drop G v).Connected := by
  obtain ⟨x0,n0⟩ := ne
  refine conn_of_closed ⟨⟨x0,n0⟩⟩ fun S ⟨s,hs⟩ cl => ?_
  let T : V → Prop := fun x => (∃ n : x ≠ v, S ⟨x,n⟩) ∨ (x = v ∧ ∃ y : {x // x ≠ v}, S y ∧ G.Adj v y)
  have all := closed_all h T ⟨s,.inl ⟨s.2,hs⟩⟩ (by
    rintro x y (⟨n,sx⟩|⟨rfl,z,sz,e⟩) xy
    · by_cases yv : y = v
      · subst y
        exact .inr ⟨rfl,⟨x,n⟩,sx,xy.symm⟩
      · exact .inl ⟨yv,cl _ _ sx (.inl xy)⟩
    · have yv : y ≠ x := xy.ne.symm
      refine .inl ⟨yv,?_⟩
      by_cases zy : z = ⟨y,yv⟩
      · exact zy ▸ sz
      · exact cl _ _ sz (.inr ⟨zy,e,xy⟩))
  intro y
  rcases all y with ⟨_,h⟩|⟨h,_⟩
  · exact h
  · exact absurd h y.2

theorem drop_sub (s : Subcubic G) {a b : V} (low : ∀ z, G.Adj v z → z = a ∨ z = b) :
    Subcubic (drop G v) := by
  intro x p q r t hp hq hr ht pq pr qr
  by_contra no
  push Not at no
  have ne : ∀ {y z : {x // x ≠ v}}, y ≠ z → y.1 ≠ z.1 := fun h k => h (Subtype.ext k)
  have new : ∀ {y z : {x // x ≠ v}}, x ≠ y ∧ G.Adj v x ∧ G.Adj v y → x ≠ z ∧ G.Adj v x ∧ G.Adj v z → y = z := by
    rintro y z ⟨xy,vx,vy⟩ ⟨xz,_,vz⟩
    have := low _ vx; have := low _ vy; have := low _ vz
    have := ne xy; have := ne xz
    apply Subtype.ext
    grind
  have old : ∀ {y z w u : {x // x ≠ v}}, G.Adj v x → G.Adj x y → G.Adj x z → G.Adj x w →
      y ≠ z → y ≠ w → z ≠ w → False := by
    intro y z w u vx xy xz xw yz yw zw
    rcases s xy xz xw vx.symm (ne yz) (ne yw) (ne zw) with h|h|h
    · exact y.2 h.symm
    · exact z.2 h.symm
    · exact w.2 h.symm
  rcases hp with hp|hp <;> rcases hq with hq|hq <;> rcases hr with hr|hr <;> rcases ht with ht|ht
  all_goals first
    | exact absurd (new hp hq) pq
    | exact absurd (new hp hr) pr
    | exact absurd (new hq hr) qr
    | exact absurd (new ht hp) no.1
    | exact absurd (new ht hq) no.2.1
    | exact absurd (new ht hr) no.2.2
    | exact old (u := p) hp.2.1 hq hr ht qr (Ne.symm no.2.1) (Ne.symm no.2.2)
    | exact old (u := p) hq.2.1 hp hr ht pr (Ne.symm no.1) (Ne.symm no.2.2)
    | exact old (u := p) hr.2.1 hp hq ht pq (Ne.symm no.1) (Ne.symm no.2.1)
    | exact old (u := p) ht.2.1 hp hq hr pq pr qr
    | (rcases s hp hq hr ht (ne pq) (ne pr) (ne qr) with h|h|h
       · exact no.1 (Subtype.ext h)
       · exact no.2.1 (Subtype.ext h)
       · exact no.2.2 (Subtype.ext h))

/-- The coloring wanted on the vertices other than `v`. -/
def Around (G : SimpleGraph V) (v : V) (c : {x // x ≠ v} → Fin 6) : Prop :=
  (∀ x y : {x // x ≠ v}, G.Adj x.1 y.1 → c x ≠ c y) ∧
  (∀ x y : {x // x ≠ v}, x ≠ y → G.Adj v x → G.Adj v y → c x ≠ c y) ∧
  ∀ x y z : {x // x ≠ v}, x ≠ z → G.Adj x.1 y.1 → G.Adj y.1 z.1 → c x ≠ 0 → c x ≠ c z

theorem around [Fintype V] (h : G.Connected) (s : Subcubic G) (small : Below (Fintype.card V))
    {a b : V} (low : ∀ z, G.Adj v z → z = a ∨ z = b) (ne : ∃ x, x ≠ v) : ∃ c, Around G v c := by
  have lt : Fintype.card {x // x ≠ v} < Fintype.card V :=
    Fintype.card_subtype_lt (x := v) (by simp)
  by_cases p : Nonempty (drop G v ≃g petersen)
  · obtain ⟨u,vu⟩ : ∃ u, G.Adj v u := by
      by_contra no
      push Not at no
      obtain ⟨x,xv⟩ := ne
      exact xv (closed_all h (· = v) ⟨v,rfl⟩ (fun a b e k => (no b (e ▸ k)).elim) x)
    let u' : {x // x ≠ v} := ⟨u,vu.ne.symm⟩
    obtain ⟨p1,p2,p3,h1,h2,h3,n1,n2,n3⟩ := iso_cubic p u'
    have ne : ∀ {y z : {x // x ≠ v}}, y ≠ z → y.1 ≠ z.1 := fun h k => h (Subtype.ext k)
    have pick : ∃ w : {x // x ≠ v}, u' ≠ w ∧ G.Adj v w ∧ ¬ G.Adj u w := by
      by_contra no
      push Not at no
      have old : ∀ q, (drop G v).Adj u' q → G.Adj u q := fun q e => e.elim id fun k => no q k.1 k.2.2
      rcases s (old _ h1) (old _ h2) (old _ h3) vu.symm (ne n1) (ne n2) (ne n3) with k|k|k
      · exact p1.2 k.symm
      · exact p2.2 k.symm
      · exact p3.2 k.symm
    obtain ⟨w,uw,vw,nuw⟩ := pick
    obtain ⟨c,⟨g1,g2⟩,d⟩ := cutColor1 p (a := u') (b := w) (.inr ⟨uw,vu,vw⟩)
    have edge : ∀ x y : {x // x ≠ v}, G.Adj x.1 y.1 → (cutEdge (drop G v) u' w).Adj x y := by
      refine fun x y e => ⟨.inl e,?_⟩
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact nuw e
      · exact nuw e.symm
    refine ⟨c,fun x y e => g1 _ _ (edge _ _ e),?_,
      fun x y z n e k => g2 _ _ _ n (edge _ _ e) (edge _ _ k)⟩
    intro x y n vx vy
    have k1 := low _ vx; have k2 := low _ vy; have k3 := low _ vu; have k4 := low _ vw
    have := ne n; have := ne uw
    have : (x = u' ∧ y = w) ∨ (x = w ∧ y = u') := by
      simp only [Subtype.ext_iff]
      change (x.1 = u ∧ _) ∨ (_ ∧ y.1 = u)
      have : u ≠ w.1 := ne uw
      grind
    rcases this with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact d
    · exact d.symm
  · obtain ⟨c,g1,g2⟩ := small _ (drop G v) lt (drop_conn h ne) (drop_sub s low) p
    exact ⟨c,fun x y e => g1 _ _ (.inl e),fun x y n a b => g1 _ _ (.inr ⟨n,a,b⟩),
      fun x y z n e k => g2 _ _ _ n (.inl e) (.inl k)⟩

theorem good_of_valid {s : Subcubic G} {k : V → Fin 6}
    (h : TriangleRestriction.Valid (tr G s) (fun _ => True) k) : Good G k :=
  ⟨fun _ _ e => h.edge trivial trivial e,
   fun _ _ _ n e l p => h.two trivial trivial n (.inr ⟨_,e,l⟩) p⟩

theorem extendLow [Fintype V] (h : G.Connected) (s : Subcubic G) (small : Below (Fintype.card V))
    {a b : V} (low : ∀ z, G.Adj v z → z = a ∨ z = b) : Packable G := by
  have out : ∃ f, TriangleRestriction.Valid (tr G s) (· ≠ v) f := by
    by_cases ne : ∃ x, x ≠ v
    · obtain ⟨c,c1,c2,c3⟩ := around h s small low ne
      refine ⟨fun x => if n : x ≠ v then c ⟨x,n⟩ else 0,?_,?_⟩
      · intro x y dx dy e
        simp only [dx,dy,ne_eq,not_false_eq_true,dite_true]
        exact c1 _ _ e
      · intro x y dx dy n near
        simp only [dx,dy,ne_eq,not_false_eq_true,dite_true]
        intro px
        have n' : (⟨x,dx⟩ : {x // x ≠ v}) ≠ ⟨y,dy⟩ := fun k => n (congrArg Subtype.val k)
        rcases near with e|⟨m,e,k⟩
        · exact c1 _ _ e
        by_cases mv : m = v
        · subst m
          exact c2 _ _ n' (G.adj_symm e) k
        · exact c3 _ ⟨m,mv⟩ _ n' e k px
    · push Not at ne
      exact ⟨fun _ => 0,⟨fun dx => (dx (ne _)).elim,fun dx => (dx (ne _)).elim⟩⟩
  have := TriangleRestriction.extendTwo (G := tr G s) (v := v) Finset.univ.toList (by simp) low out
  unfold TriangleRestriction.Bad at this
  push Not at this
  obtain ⟨k,hk⟩ := this
  exact ⟨k,good_of_valid hk⟩

/-- A counterexample all of whose smaller graphs satisfy the theorem. -/
structure Least (G : SimpleGraph V) [Fintype V] : Prop where
  conn : G.Connected
  sub : Subcubic G
  other : ¬ Nonempty (G ≃g petersen)
  bad : ¬ Packable G
  small : Below (Fintype.card V)

structure Nbrs (G : SimpleGraph V) (x a b c : V) : Prop where
  xa : G.Adj x a
  xb : G.Adj x b
  xc : G.Adj x c
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  only : ∀ z, G.Adj x z → z = a ∨ z = b ∨ z = c

variable [Fintype V]

namespace Least

theorem nbrs (h : Least G) (x : V) : ∃ a b c, Nbrs G x a b c := by
  have more : ∀ a b, ∃ z, G.Adj x z ∧ z ≠ a ∧ z ≠ b := by
    intro a b
    by_contra no
    push Not at no
    exact h.bad (extendLow h.conn h.sub h.small (v := x) (a := a) (b := b)
      fun z e => or_iff_not_imp_left.mpr (no z e))
  obtain ⟨a,xa,_⟩ := more x x
  obtain ⟨b,xb,ba,_⟩ := more a a
  obtain ⟨c,xc,ca,cb⟩ := more a b
  exact ⟨a,b,c,xa,xb,xc,ba.symm,ca.symm,cb.symm,
    fun z e => h.sub xa xb xc e ba.symm ca.symm cb.symm⟩

theorem minimal (h : Least G) : TriangleRestriction.Minimal (tr G h.sub) where
  finite := ⟨Finset.univ.toList,by simp⟩
  connected := fun S _ ne cl y _ => closed_all h.conn S ne (fun x y sx e => cl x y sx trivial e) y
  bad := fun k hk => h.bad ⟨k,good_of_valid hk⟩
  smaller := by
    intro S ⟨x,sx⟩ ⟨y,ny⟩ conn nc
    let H : SimpleGraph {x // S x} := G.comap Subtype.val
    have adj : ∀ a b : {x // S x}, H.Adj a b ↔ G.Adj a.1 b.1 := fun _ _ => Iff.rfl
    have hc : H.Connected := by
      refine conn_of_closed ⟨⟨x,sx⟩⟩ fun T ⟨t,ht⟩ cl z => ?_
      obtain ⟨_,k⟩ := conn (fun w => ∃ n : S w, T ⟨w,n⟩) (fun _ k => k.1) ⟨t.1,t.2,ht⟩
        (fun a b ⟨na,ta⟩ sb e => ⟨sb,cl _ _ ta ((adj _ _).mpr e)⟩) z z.2
      exact k
    have hs : Subcubic H := by
      intro x a b c d ha hb hc hd ab ac bc
      have ne : ∀ {y z : {x // S x}}, y ≠ z → y.1 ≠ z.1 := fun h k => h (Subtype.ext k)
      simp only [Subtype.ext_iff]
      exact h.sub ha hb hc hd (ne ab) (ne ac) (ne bc)
    have np : ¬ Nonempty (H ≃g petersen) := by
      intro p
      apply nc
      intro x sx
      obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := iso_cubic p ⟨x,sx⟩
      have ne : ∀ {y z : {x // S x}}, y ≠ z → y.1 ≠ z.1 := fun h k => h (Subtype.ext k)
      exact ⟨a,b,c,a.2,b.2,c.2,ha,hb,hc,ne ab,ne ac,ne bc⟩
    obtain ⟨c,g1,g2⟩ := h.small {x // S x} H (Fintype.card_subtype_lt ny) hc hs np
    refine ⟨fun x => if n : S x then c ⟨x,n⟩ else 0,?_,?_⟩
    · intro x y dx dy e
      simp only [dx,dy,dite_true]
      exact g1 _ _ e
    · intro x y z dx dy dz n e k
      simp only [dx,dz,dite_true]
      exact g2 ⟨x,dx⟩ ⟨y,dy⟩ ⟨z,dz⟩ (fun q => n (congrArg Subtype.val q)) e k

theorem triangles (h : Least G) : TriangleRestriction.Restrictions (tr G h.sub) :=
  TriangleRestriction.triangle_restriction h.minimal

end Least

end SubcubicPacking

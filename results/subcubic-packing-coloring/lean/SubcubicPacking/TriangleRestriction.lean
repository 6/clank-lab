-- Triangles in a minimal counterexample.
import Std

/- The final statement is triangle_restriction near the end. Minimal uses
   connected minimality only for noncubic proper induced subgraphs. The
   degree bound is Graph.deg. Color 0 is independent. The other five
   colors exclude distinct endpoints of edges and two-edge walks.

   Obstruction.exchange does not assume the exterior spoke's positive
   color is fixed. During the exchange only the endpoints are restricted.
   All walks through the temporarily uncolored vertex still count. -/

namespace TriangleRestriction

abbrev Color := Fin 6

theorem free (a b c d : Color) : ∃ i : Color, i ≠ 0 ∧ i ≠ a ∧ i ≠ b ∧ i ≠ c ∧ i ≠ d := by
  apply Classical.byContradiction
  intro h
  have sub : ([0,1,2,3,4,5] : List Color) ⊆ [0,a,b,c,d] := by
    intro i _
    simp only [List.mem_cons, List.not_mem_nil]
    apply Classical.byContradiction
    intro hn
    exact h ⟨i, by grind⟩
  have := List.Nodup.length_le_of_subset (by decide : ([0,1,2,3,4,5] : List Color).Nodup) sub
  contradiction

-- A zero slot s also represents an absent spoke. Then we conservatively
-- disallow white. A positive s has at most one other positive slot.
structure Slots where
  s : Color
  l : Color
  r : Color
  short : s ≠ 0 → r = 0

namespace Slots
variable {A B C : Slots}

def Allows (A B C : Slots) (p : Color) : Prop :=
  (p = 0 → A.s ≠ 0) ∧
  (p ≠ 0 → p ≠ A.s ∧ p ≠ B.s ∧ p ≠ C.s ∧ p ≠ A.l ∧ p ≠ A.r)

def Blocked (A B C : Slots) : Prop :=
  ∀ p q r, Allows A B C p → Allows B C A q → Allows C A B r →
    p ≠ q → q ≠ r → r ≠ p → False

theorem Blocked.rot (h : Blocked A B C) : Blocked B C A := by
  unfold Blocked at *
  grind

theorem Blocked.pos (h : Blocked A B C) : A.s ≠ 0 := by
  intro ha
  by_cases hb : B.s = 0
  · by_cases hc : C.s = 0
    · obtain ⟨p, hp⟩ := free A.l A.r 0 0
      obtain ⟨q, hq⟩ := free B.l B.r p 0
      obtain ⟨r, hr⟩ := free C.l C.r p q
      exact h p q r (by unfold Allows; grind) (by unfold Allows; grind)
        (by unfold Allows; grind) (by grind) (by grind) (by grind)
    · obtain ⟨p, hp⟩ := free C.s A.l A.r 0
      obtain ⟨q, hq⟩ := free C.s B.l B.r p
      exact h p q 0 (by unfold Allows; grind) (by unfold Allows; grind)
        (by unfold Allows; grind) (by grind) (by grind) (by grind)
  · obtain ⟨p, hp⟩ := free B.s C.s A.l A.r
    by_cases hc : C.s = 0
    · obtain ⟨r, hr⟩ := free B.s C.l C.r p
      exact h p 0 r (by unfold Allows; grind) (by unfold Allows; grind)
        (by unfold Allows; grind) (by grind) (by grind) (by grind)
    · have := C.short hc
      obtain ⟨r, hr⟩ := free B.s C.s C.l p
      exact h p 0 r (by unfold Allows; grind) (by unfold Allows; grind)
        (by unfold Allows; grind) (by grind) (by grind) (by grind)

theorem Blocked.distinct (h : Blocked A B C) : A.s ≠ B.s := by
  intro he
  have ha := A.short h.pos
  have hb := B.short h.rot.pos
  have hc := h.rot.rot.pos
  obtain ⟨p, hp⟩ := free B.s C.s A.l 0
  obtain ⟨q, hq⟩ := free B.s C.s B.l p
  exact h p q 0 (by unfold Allows; grind) (by unfold Allows; grind)
    (by unfold Allows; grind) (by grind) (by grind) (by grind)

theorem Blocked.forced (h : Blocked A B C) :
    B.l ≠ 0 ∧ B.l ≠ A.s ∧ B.l ≠ B.s ∧ B.l ≠ C.s ∧ B.l = C.l := by
  have ha := A.short h.pos
  have hb := B.short h.rot.pos
  have hc := C.short h.rot.rot.pos
  have hc' := h.rot.rot.pos
  have hb' := h.rot.pos
  obtain ⟨p, hp⟩ := free A.s B.s C.s A.l
  obtain ⟨q, hq⟩ := free A.s B.s C.s p
  have h₁ : q = B.l := by
    apply Classical.byContradiction
    intro hne
    exact h p q 0 (by unfold Allows; grind) (by unfold Allows; grind)
      (by unfold Allows; grind) (by grind) (by grind) (by grind)
  have h₂ : q = C.l := by
    apply Classical.byContradiction
    intro hne
    exact h p 0 q (by unfold Allows; grind) (by unfold Allows; grind)
      (by unfold Allows; grind) (by grind) (by grind) (by grind)
  grind
end Slots

variable {V : Type}

structure Graph (V : Type) where
  E : V → V → Prop
  sym : ∀ {x y}, E x y → E y x
  irr : ∀ {x y}, E x y → x ≠ y
  deg : ∀ {x a b c d}, E x a → E x b → E x c → E x d →
    a ≠ b → a ≠ c → b ≠ c → d = a ∨ d = b ∨ d = c

variable {A B C : Slots} {G : Graph V} {D : V → Prop} {f : V → Color}
  {a b c x y z u v w : V}

def Near (G : Graph V) (x y : V) := G.E x y ∨ ∃ m, G.E x m ∧ G.E m y

theorem Near.sym (h : Near G x y) : Near G y x := by
  rcases h with h|⟨m,h,k⟩
  · exact .inl (G.sym h)
  · exact .inr ⟨m,G.sym k,G.sym h⟩

-- Endpoints in D, distance always measured in G.
structure Valid (G : Graph V) (D : V → Prop) (f : V → Color) : Prop where
  edge : ∀ {x y}, D x → D y → G.E x y → f x ≠ f y
  two : ∀ {x y}, D x → D y → x ≠ y → Near G x y → f x ≠ 0 → f x ≠ f y

structure Maximal (G : Graph V) (D : V → Prop) (f : V → Color) : Prop
    extends Valid G D f where
  dom : ∀ {x}, D x → f x ≠ 0 → ∃ u, D u ∧ G.E x u ∧ f u = 0

def Bad (G : Graph V) := ∀ k, ¬ Valid G (fun _ => True) k

structure Tri (G : Graph V) (D : V → Prop) (a b c : V) : Prop where
  ab : G.E a b
  bc : G.E b c
  ca : G.E c a
  out : ∀ x, D x ↔ x ≠ a ∧ x ≠ b ∧ x ≠ c

theorem Tri.rot (t : Tri G D a b c) : Tri G D b c a :=
  ⟨t.bc,t.ca,t.ab,fun x => by have := t.out x; grind⟩

theorem Tri.flip (t : Tri G D a b c) : Tri G D a c b :=
  ⟨G.sym t.ca,G.sym t.bc,G.sym t.ab,fun x => by have := t.out x; grind⟩

theorem Tri.uniq (t : Tri G D a b c) (dx : D x) (dy : D y)
    (ax : G.E a x) (ay : G.E a y) : x = y := by
  have X := (t.out x).mp dx
  have Y := (t.out y).mp dy
  have := G.deg t.ab (G.sym t.ca) ax ay (G.irr t.bc) (by grind) (by grind)
  grind

theorem Tri.middle (t : Tri G D a b c) (dx : D x) (dy : D y)
    (xy : x ≠ y) (xm : G.E x z) (my : G.E z y) : D z := by
  rw [t.out]
  exact ⟨fun h => xy (t.uniq dx dy (h ▸ G.sym xm) (h ▸ my)),
    fun h => xy (t.rot.uniq dx dy (h ▸ G.sym xm) (h ▸ my)),
    fun h => xy (t.rot.rot.uniq dx dy (h ▸ G.sym xm) (h ▸ my))⟩

-- One spare slot after two fixed neighbors.
theorem Graph.spare (g : Graph V) (xa : g.E x a) (xb : g.E x b)
    (ab : a ≠ b) (P : V → Prop) (f : V → Color) :
    ∃ p : Color, ∀ y, g.E x y → y ≠ a → y ≠ b → P y → f y = p := by
  by_cases h : ∃ y, g.E x y ∧ y ≠ a ∧ y ≠ b ∧ P y
  · obtain ⟨y,hy,ya,yb,_⟩ := h
    refine ⟨f y, ?_⟩
    intro z hz za zb _
    have := g.deg xa xb hy hz ab (Ne.symm ya) (Ne.symm yb)
    grind
  · exact ⟨0,fun y hy ya yb py => False.elim (h ⟨y,hy,ya,yb,py⟩)⟩

theorem Graph.pair (g : Graph V) (xa : g.E x a) (P : V → Prop) (f : V → Color) :
    ∃ p q : Color, ∀ y, g.E x y → y ≠ a → P y → f y = p ∨ f y = q := by
  by_cases h : ∃ y, g.E x y ∧ y ≠ a ∧ P y
  · obtain ⟨y,hy,ya,_⟩ := h
    obtain ⟨q,hq⟩ := g.spare xa hy (Ne.symm ya) P f
    refine ⟨f y,q,?_⟩
    intro z hz za pz
    by_cases e : z = y
    · exact .inl (congrArg f e)
    · exact .inr (hq z hz za e pz)
  · exact ⟨0,0,fun y hy ya py => False.elim (h ⟨y,hy,ya,py⟩)⟩

-- Greedy white enlargement for an arbitrary finite enumeration.
theorem maximize (h : Valid G D f) (L : List V) (all : ∀ x, D x → x ∈ L) :
    ∃ g, Maximal G D g ∧ ∀ y, f y = 0 → g y = 0 := by
  classical
  suffices ∀ l : List V, ∃ g, Valid G D g ∧ (∀ y, f y = 0 → g y = 0) ∧
      ∀ y, y ∈ l → D y → g y ≠ 0 → ∃ u, D u ∧ G.E y u ∧ g u = 0 by
    obtain ⟨g,hg,keep,dom⟩ := this L
    exact ⟨g,⟨hg,fun {x} dx => dom x (all x dx) dx⟩,keep⟩
  intro l
  induction l with
  | nil => exact ⟨f,h,fun _ e => e,by simp⟩
  | cons x l ih =>
    obtain ⟨g,hg,keep,dg⟩ := ih
    by_cases ok : D x → g x ≠ 0 → ∃ u, D u ∧ G.E x u ∧ g u = 0
    · refine ⟨g,hg,keep,?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|hl
      · exact ok
      · exact dg y hl
    have safe : ∀ y, D y → G.E x y → g y ≠ 0 := by
      exact fun y dy xy gy => ok fun _ _ => ⟨y,dy,xy,gy⟩
    let k := fun y => if y = x then (0 : Color) else g y
    refine ⟨k,⟨?_,?_⟩,fun y e => by simp [k,keep y e],?_⟩
    · intro y z dy dz yz
      have := hg.edge dy dz yz
      have sy := safe y dy
      have sz := safe z dz
      have := G.irr yz
      have := G.sym yz
      unfold k
      grind
    · intro y z dy dz yz near
      have := hg.two dy dz yz near
      unfold k
      grind
    · intro y hy dy py
      have hne : y ≠ x := by intro e; simp [e,k] at py
      obtain ⟨u,du,yu,gu⟩ := dg y ((List.mem_cons.mp hy).resolve_left hne) dy (by simpa [k,hne] using py)
      exact ⟨u,du,yu,by simp [k,gu]⟩

structure Mark (G : Graph V) (D : V → Prop) (f : V → Color) (a : V) (A : Slots) : Prop where
  first : ∀ {x}, D x → G.E a x → f x = A.s
  second : ∀ {x y}, D x → G.E a x → D y → G.E x y → f y ≠ 0 → f y = A.l ∨ f y = A.r
  real : A.s ≠ 0 → ∃ x, D x ∧ G.E a x
  hit : A.l ≠ 0 → A.s ≠ 0 → ∀ {x}, D x → G.E a x → ∃ v, D v ∧ G.E x v ∧ f v = A.l

theorem mark (t : Tri G D a b c) (m : Maximal G D f) : ∃ A, Mark G D f a A := by
  by_cases h : ∃ x, D x ∧ G.E a x
  · obtain ⟨x,dx,ax⟩ := h
    have da : ¬ D a := by simp [t.out]
    have he : ∀ {y}, D y → G.E a y → y = x := fun dy ay => t.uniq dy dx ay ax
    by_cases px : f x = 0
    · obtain ⟨p,q,hpq⟩ := G.pair (G.sym ax) D f
      refine ⟨⟨f x,p,q,by simp [px]⟩, fun dy ay => congrArg f (he dy ay), ?_,
        fun _ => ⟨x,dx,ax⟩, fun _ hn => False.elim (hn px)⟩
      intro z y dz az dy zy _
      have := he dz az
      subst z
      exact hpq y zy (by grind) dy
    obtain ⟨u,du,xu,hu⟩ := m.dom dx px
    by_cases hv : ∃ v, D v ∧ G.E x v ∧ f v ≠ 0
    · obtain ⟨v,dv,xv,pv⟩ := hv
      refine ⟨⟨f x,f v,0,fun _ => rfl⟩, fun dy ay => congrArg f (he dy ay), ?_,
        fun _ => ⟨x,dx,ax⟩, ?_⟩
      · intro z y dz az dy zy py
        have := he dz az
        subst z
        have := G.deg (G.sym ax) xu xv zy (by grind) (by grind) (by grind)
        grind
      · intro _ _ z dz az
        rw [he dz az]
        exact ⟨v,dv,xv,rfl⟩
    exact ⟨⟨f x,0,0,fun _ => rfl⟩, fun dy ay => congrArg f (he dy ay),
      fun dz az dy zy py => False.elim (hv ⟨_,dy,he dz az ▸ zy,py⟩),
      fun _ => ⟨x,dx,ax⟩,fun hn => False.elim (hn rfl)⟩
  · exact ⟨⟨0,0,0,fun _ => rfl⟩, fun dx ax => False.elim (h ⟨_,dx,ax⟩),
      fun dx ax => False.elim (h ⟨_,dx,ax⟩),fun hn => False.elim (hn rfl),
      fun hn => False.elim (hn rfl)⟩

def Safe (G : Graph V) (D : V → Prop) (f : V → Color) (a : V) (p : Color) :=
  ∀ y, D y → Near G a y → (G.E a y ∨ p ≠ 0) → p ≠ f y

theorem safe (t : Tri G D a b c) (ha : Mark G D f a A) (hb : Mark G D f b B)
    (hc : Mark G D f c C) {p : Color} (ok : A.Allows B C p) : Safe G D f a p := by
  intro y dy n k e
  by_cases h : G.E a y
  · have := ha.first dy h
    unfold Slots.Allows at ok
    grind
  have pos := k.resolve_left h
  have hp := ok.2 pos
  obtain ⟨z,az,zy⟩ := n.resolve_left h
  by_cases dz : D z
  · have := ha.second dz az dy zy (by grind)
    grind
  rw [t.out] at dz
  have := G.irr az
  have := hb.first dy
  have := hc.first dy
  grind

theorem blocked (bad : Bad G) (t : Tri G D a b c) (m : Maximal G D f)
    (ha : Mark G D f a A) (hb : Mark G D f b B) (hc : Mark G D f c C) :
    A.Blocked B C := by
  classical
  intro p q r hp hq hr pq qr rp
  let k := fun x => if x = a then p else if x = b then q else if x = c then r else f x
  have ab := G.irr t.ab
  have bc := G.irr t.bc
  have ca := G.irr t.ca
  have ka : k a = p := by simp [k]
  have kb : k b = q := by simp [k,Ne.symm ab]
  have kc : k c = r := by simp [k,ca,Ne.symm bc]
  have out : ∀ {x}, D x → k x = f x := by
    intro x dx
    simp [k,(t.out x).mp dx]
  have inside : ∀ x, ¬ D x → Safe G D f x (k x) := by
    intro x dx
    rw [t.out] at dx
    have sa := safe t ha hb hc hp
    have sb := safe t.rot hb hc ha hq
    have sc := safe t.rot.rot hc ha hb hr
    grind
  have diff : ∀ {x y}, x ≠ y → Near G x y → (G.E x y ∨ k x ≠ 0) → k x ≠ k y := by
    intro x y xy n e eq
    by_cases dx : D x
    · by_cases dy : D y
      · rw [out dx,out dy] at eq
        rw [out dx] at e
        exact e.elim (fun h => m.edge dx dy h eq) (fun h => m.two dx dy xy n h eq)
      · exact inside y dy x dx n.sym (e.imp G.sym (by grind)) (eq.symm.trans (out dx))
    · by_cases dy : D y
      · exact inside x dx y dy n e (eq.trans (out dy))
      · rw [t.out] at dx dy
        grind
  exact bad k ⟨fun _ _ h => diff (G.irr h) (.inl h) (.inl h),
    fun _ _ xy n px => diff xy n (.inr px)⟩

structure Obstruction (G : Graph V) (D : V → Prop) (a b c : V) (f : V → Color) : Prop where
  t : Tri G D a b c
  bad : Bad G
  m : Maximal G D f

namespace Obstruction
variable (o : Obstruction G D a b c f)
include o

theorem rot : Obstruction G D b c a f := ⟨o.t.rot,o.bad,o.m⟩
theorem flip : Obstruction G D a c b f := ⟨o.t.flip,o.bad,o.m⟩

theorem marks : ∃ A B C, Mark G D f a A ∧ Mark G D f b B ∧ Mark G D f c C ∧ A.Blocked B C := by
  obtain ⟨A,ha⟩ := mark o.t o.m
  obtain ⟨B,hb⟩ := mark o.t.rot o.m
  obtain ⟨C,hc⟩ := mark o.t.rot.rot o.m
  exact ⟨A,B,C,ha,hb,hc,blocked o.bad o.t o.m ha hb hc⟩

theorem existsSpoke : ∃ x, D x ∧ G.E a x := by
  obtain ⟨_,_,_,ha,_,_,h⟩ := o.marks
  exact ha.real h.pos

theorem pos (dx : D x) (ax : G.E a x) : f x ≠ 0 := by
  obtain ⟨_,_,_,ha,_,_,h⟩ := o.marks
  rw [ha.first dx ax]
  exact h.pos

theorem disjoint (dx : D x) (ax : G.E a x) (dy : D y) (by' : G.E b y) :
    x ≠ y ∧ ¬ G.E x y := by
  obtain ⟨A,_,_,ha,hb,_,h⟩ := o.marks
  have hx := ha.first dx ax
  have hy := hb.first dy by'
  have n := h.distinct
  have e := h.rot.rot.forced
  have s := A.short h.pos
  refine ⟨by grind,?_⟩
  intro xy
  have := h.rot.pos
  have := ha.second dx ax dy xy (o.rot.pos dy by')
  grind

theorem existsOther (dx : D x) (ax : G.E a x) :
    ∃ v, D v ∧ G.E x v ∧ f v ≠ 0 := by
  obtain ⟨_,_,_,ha,_,_,h⟩ := o.marks
  have p := h.rot.rot.forced.1
  obtain ⟨v,dv,xv,e⟩ := ha.hit p h.pos dx ax
  exact ⟨v,dv,xv,by grind⟩

theorem neighbors (dx : D x) (ax : G.E a x) (xy : G.E x y) : y = a ∨ D y := by
  have n := (o.t.out x).mp dx
  have n₁ : ¬ G.E x b := fun h => (o.disjoint dx ax dx (G.sym h)).1 rfl
  have n₂ : ¬ G.E x c := fun h => (o.flip.disjoint dx ax dx (G.sym h)).1 rfl
  rw [o.t.out]
  grind

theorem outsideNext (dx : D x) (ax : G.E a x) (dy : D y) (xy : G.E x y)
    (yz : G.E y z) : D z := by
  rw [o.t.out]
  have n := G.irr xy
  exact ⟨fun e => n (o.t.uniq dx dy ax (e ▸ G.sym yz)),
    fun e => (o.disjoint dx ax dy (e ▸ G.sym yz)).2 xy,
    fun e => (o.flip.disjoint dx ax dy (e ▸ G.sym yz)).2 xy⟩
end Obstruction

-- A branch at z contributes z itself and vertices one edge beyond z.
def Via (G : Graph V) (D : V → Prop) (f : V → Color) (z y : V) :=
  D y ∧ f y ≠ 0 ∧ (z = y ∨ G.E z y)

-- Maximize white while u is uncolored. Each surviving branch costs
-- at most two colors, counting the branch vertex itself.
theorem pairVia (m : Maximal G D f) (nu : ¬ D u) (uz : G.E u z) (dz : D z) :
    ∃ i j, ∀ y, Via G D f z y → f y = i ∨ f y = j := by
  by_cases pz : f z = 0
  · obtain ⟨i,j,h⟩ := G.pair (G.sym uz) D f
    refine ⟨i,j,?_⟩
    rintro y ⟨dy,py,hy⟩
    exact h y (hy.resolve_left (by grind)) (by grind) dy
  obtain ⟨w,dw,zw,hw⟩ := m.dom dz pz
  obtain ⟨i,h⟩ := G.spare (G.sym uz) zw (by grind) D f
  refine ⟨f z,i,?_⟩
  rintro y ⟨dy,py,hy⟩
  rcases hy with rfl|zy
  · exact .inl rfl
  exact .inr (h y zy (by grind) (by grind) dy)

def Except (D : V → Prop) (u : V) (y : V) := D y ∧ y ≠ u

theorem turnWhite (m : Valid G D f)
    (only : ∀ y, D y → G.E x y → f y = 0 → y = u)
    (L : List V) (all : ∀ y, D y → y ∈ L) :
    ∃ g, Maximal G (Except D u) g ∧ g x = 0 := by
  classical
  let k := fun y => if y = x then 0 else f y
  have valid : Valid G (Except D u) k := by
    constructor
    · rintro y z ⟨dy,ny⟩ ⟨dz,nz⟩ yz
      have := m.edge dy dz yz
      have := only y dy
      have := only z dz
      have := G.sym yz
      have := G.irr yz
      unfold k
      grind
    · rintro y z ⟨dy,_⟩ ⟨dz,_⟩ yz near
      have := m.two dy dz yz near
      unfold k
      grind
  obtain ⟨g,mg,keep⟩ := maximize valid L (fun y hy => all y hy.1)
  exact ⟨g,mg,keep x (by simp [k])⟩

theorem restore (m : Maximal G (Except D u) f)
    (dx : D x) (ux : G.E u x) (hx : f x = 0)
    (p : Color)
    (safe : ∀ y, Except D u y → Near G u y → f y ≠ p) :
    ∃ k, Maximal G D k ∧ k x = 0 := by
  classical
  let k := fun y => if y = u then p else f y
  have diff : ∀ {y z}, D y → D z → y ≠ z → Near G y z → (G.E y z ∨ k y ≠ 0) → k y ≠ k z := by
    intro y z dy dz yz n e
    by_cases hy : y = u
    · subst y
      have := safe z ⟨dz,Ne.symm yz⟩ n
      simp [k,Ne.symm yz,Ne.symm this]
    by_cases hz : z = u
    · subst z
      have := safe y ⟨dy,hy⟩ n.sym
      simp [k,hy,this]
    simp only [k,hy,hz] at e ⊢
    exact e.elim (m.edge ⟨dy,hy⟩ ⟨dz,hz⟩) (m.two ⟨dy,hy⟩ ⟨dz,hz⟩ yz n)
  have kx : k x = 0 := by simp [k,Ne.symm (G.irr ux),hx]
  refine ⟨k,⟨⟨fun dy dz e => diff dy dz (G.irr e) (.inl e) (.inl e),
    fun dy dz yz n py => diff dy dz yz n (.inr py)⟩,?_⟩,kx⟩
  intro y dy py
  by_cases hy : y = u
  · exact ⟨x,dx,hy.symm ▸ ux,kx⟩
  obtain ⟨z,⟨dz,nz⟩,yz,hz⟩ := m.dom ⟨dy,hy⟩ (by simpa [k,hy] using py)
  exact ⟨z,dz,yz,by simp [k,nz,hz]⟩

-- The third branch might be absent.
theorem remaining (m : Maximal G D f) (nu : ¬ D u)
    (ux : G.E u x) (uz : G.E u z) (xz : x ≠ z) :
    ∃ i j, ∀ b, D b → G.E u b → b ≠ x → b ≠ z →
      ∀ y, Via G D f b y → f y = i ∨ f y = j := by
  by_cases h : ∃ b, D b ∧ G.E u b ∧ b ≠ x ∧ b ≠ z
  · obtain ⟨b,db,ub,bx,bz⟩ := h
    obtain ⟨i,j,k⟩ := pairVia m nu ub db
    refine ⟨i,j,?_⟩
    intro w _ uw wx wz
    have := G.deg ux uz ub uw xz (Ne.symm bx) (Ne.symm bz)
    have e : w = b := by grind
    exact e.symm ▸ k
  exact ⟨0,0,fun b db ub bx bz => False.elim (h ⟨b,db,ub,bx,bz⟩)⟩

namespace Obstruction
variable (o : Obstruction G D a b c f)
include o

-- In a triangle x-u-v-x take z=v. In a square x-u-z-v-x
-- use the opposite vertex z. In both cases the contribution via x
-- after whitening is contained in the contribution via z.
theorem exchange (L : List V) (all : ∀ y, D y → y ∈ L)
    (dx : D x) (ax : G.E a x) (du : D u) (xu : G.E x u) (wu : f u = 0)
    (dv : D v) (xv : G.E x v) (pv : f v ≠ 0)
    (uz : G.E u z) (xz : x ≠ z) (link : z = v ∨ G.E z v) : False := by
  have da : ¬ D a := by simp [o.t.out]
  have splitX : ∀ y, D y → G.E x y → y = u ∨ y = v := by
    intro y dy xy
    have := G.deg (G.sym ax) xu xv xy (by grind) (by grind) (by grind)
    grind
  have ux := G.sym xu
  obtain ⟨g,m,hx⟩ := turnWhite (u := u) (x := x) o.m.toValid
    (by intro y dy xy wy; have := splitX y dy xy; grind) L all
  have nu : ¬ Except D u u := fun h => h.2 rfl
  have dz : Except D u z := ⟨o.outsideNext dx ax du xu uz,Ne.symm (G.irr uz)⟩
  obtain ⟨i,j,hz⟩ := pairVia m nu uz dz
  obtain ⟨l,r,hr⟩ := remaining m nu ux uz xz
  obtain ⟨p,pp,hp⟩ := free i j l r
  have safe : ∀ y, Except D u y → Near G u y → g y ≠ p := by
    intro y dy near eq
    have py : g y ≠ 0 := by grind
    have step : ∃ w, G.E u w ∧ Via G (Except D u) g w y := by
      rcases near with uy|⟨w,uw,wy⟩
      · exact ⟨y,uy,dy,py,.inl rfl⟩
      · exact ⟨w,uw,dy,py,.inr wy⟩
    obtain ⟨w,uw,hw⟩ := step
    by_cases wx : w = x
    · subst w
      have xy := hw.2.2.resolve_left (by grind)
      have vy := (splitX y dy.1 xy).resolve_left dy.2
      have := hz y ⟨dy,py,by rw [vy]; exact link⟩
      grind
    by_cases wz : w = z
    · subst w
      have := hz y hw
      grind
    have dw : Except D u w := ⟨o.outsideNext dx ax du xu uw,Ne.symm (G.irr uw)⟩
    have := hr w dw uw wx wz y hw
    grind
  obtain ⟨k,mk,kx⟩ := restore m dx ux hx p safe
  have ok : Obstruction G D a b c k := ⟨o.t,o.bad,mk⟩
  exact ok.pos dx ax kx

end Obstruction

def TriangleAt (G : Graph V) (x : V) : Prop :=
  ∃ y z, G.E x y ∧ G.E y z ∧ G.E z x

def SquareAt (G : Graph V) (x : V) : Prop :=
  ∃ y z w, G.E x y ∧ G.E y z ∧ G.E z w ∧ G.E w x ∧ x ≠ z ∧ y ≠ w

def UniqueAt (G : Graph V) (a b c : V) :=
  ∀ y z, G.E a y → G.E y z → G.E z a → (y = b ∧ z = c) ∨ (y = c ∧ z = b)

namespace Obstruction
variable (o : Obstruction G D a b c f)
include o

theorem noLink (dx : D x) (ax : G.E a x) (ay : G.E a y) (xy : G.E x y) : False := by
  have dy := (o.neighbors dx ax xy).resolve_left (Ne.symm (G.irr ay))
  exact G.irr xy (o.t.uniq dx dy ax ay)

theorem unique : UniqueAt G a b c := by
  intro y z ay yz za
  have ny : ¬ D y := fun dy => o.noLink dy ay (G.sym za) yz
  have nz : ¬ D z := fun dz => o.noLink dz (G.sym za) ay (G.sym yz)
  rw [o.t.out] at ny nz
  have := G.irr ay
  have := G.irr yz
  have := G.irr za
  grind

theorem noPath (dx : D x) (ax : G.E a x) (xy : G.E x y) (yz : G.E y z)
    (za : G.E z a) (ay : a ≠ y) (xz : x ≠ z) : False := by
  have dy := (o.neighbors dx ax xy).resolve_left (Ne.symm ay)
  have dz := o.outsideNext dx ax dy xy yz
  exact xz (o.t.uniq dx dz ax (G.sym za))

theorem noSquare : ¬ SquareAt G a := by
  rintro ⟨x,y,z,ax,xy,yz,za,ay,xz⟩
  have nx : ¬ D x := fun dx => o.noPath dx ax xy yz za ay xz
  have nz : ¬ D z := fun dz => o.noPath dz (G.sym za) (G.sym yz) (G.sym xy)
    (G.sym ax) ay (Ne.symm xz)
  rw [o.t.out] at nx nz
  have := G.irr ax
  have := G.irr za
  have := G.irr xy
  have := G.irr yz
  have dy : D y := by rw [o.t.out]; grind
  have db : G.E b y := by have := G.sym yz; grind
  have dc : G.E c y := by have := G.sym yz; grind
  exact (o.rot.disjoint dy db dy dc).1 rfl

theorem short (L : List V) (all : ∀ y, D y → y ∈ L)
    (dx : D x) (ax : G.E a x) (dy : D y) (xy : G.E x y)
    (dw : D w) (xw : G.E x w) (yw : y ≠ w)
    (yz : G.E y z) (xz : x ≠ z) (link : z = w ∨ G.E z w) : False := by
  obtain ⟨u,du,xu,wu⟩ := o.m.dom dx (o.pos dx ax)
  obtain ⟨v,dv,xv,pv⟩ := o.existsOther dx ax
  have da : ¬ D a := by simp [o.t.out]
  have sy := G.deg (G.sym ax) xu xv xy (by grind) (by grind) (by grind)
  have sw := G.deg (G.sym ax) xu xv xw (by grind) (by grind) (by grind)
  by_cases h : y = u
  · have e : w = v := by grind
    subst y w
    exact o.exchange L all dx ax du xu wu dv xv pv yz xz link
  have e : y = v := by grind
  have e' : w = u := by grind
  subst y w
  rcases link with rfl|zu
  · exact o.exchange L all dx ax du xu wu dv xv pv (G.sym yz) (G.irr xv) (.inl rfl)
  · exact o.exchange L all dx ax du xu wu dv xv pv (G.sym zu) xz (.inr (G.sym yz))

theorem outsideClean (L : List V) (all : ∀ y, D y → y ∈ L) (dx : D x) (ax : G.E a x) :
    ¬ TriangleAt G x ∧ ¬ SquareAt G x := by
  constructor
  · rintro ⟨y,z,xy,yz,zx⟩
    have dy := (o.neighbors dx ax xy).resolve_left (by
      intro h; subst y; exact o.noLink dx ax yz (G.sym zx))
    have dz := o.outsideNext dx ax dy xy yz
    exact o.short L all dx ax dy xy dz (G.sym zx) (G.irr yz) yz (G.irr (G.sym zx)) (.inl rfl)
  · rintro ⟨y,z,w,xy,yz,zw,wx,xz,yw⟩
    have dy := (o.neighbors dx ax xy).resolve_left (by
      intro h; subst y; exact o.noSquare ⟨z,w,x,yz,zw,wx,xy,yw,Ne.symm xz⟩)
    have dw := (o.neighbors dx ax (G.sym wx)).resolve_left (by
      intro h; subst w; exact o.noSquare ⟨x,y,z,wx,xy,yz,zw,Ne.symm yw,xz⟩)
    exact o.short L all dx ax dy xy dw (G.sym wx) yw yz xz (.inr zw)
end Obstruction

-- Use induced distances in the minimality hypothesis.
structure Induced (G : Graph V) (D : V → Prop) (f : V → Color) : Prop where
  edge : ∀ {x y}, D x → D y → G.E x y → f x ≠ f y
  walk : ∀ {x y z}, D x → D y → D z → x ≠ z → G.E x y → G.E y z →
    f x ≠ 0 → f x ≠ f z

def Connected (G : Graph V) (D : V → Prop) :=
  ∀ S : V → Prop, (∀ x, S x → D x) → (∃ x, S x) →
    (∀ x y, S x → D y → G.E x y → S y) → ∀ y, D y → S y

def Cubic (G : Graph V) (D : V → Prop) :=
  ∀ x, D x → ∃ a b c, D a ∧ D b ∧ D c ∧ G.E x a ∧ G.E x b ∧ G.E x c ∧
    a ≠ b ∧ a ≠ c ∧ b ≠ c

-- Only the noncubic part of minimality is needed. Petersen is cubic.
structure Minimal (G : Graph V) : Prop where
  finite : ∃ L : List V, ∀ x, x ∈ L
  connected : Connected G (fun _ => True)
  bad : Bad G
  smaller : ∀ S : V → Prop, (∃ x, S x) → (∃ x, ¬ S x) → Connected G S → ¬ Cubic G S →
    ∃ f, Induced G S f

theorem Minimal.defect (m : Minimal G) (nonempty : ∃ x, D x) (proper : ∃ y, ¬ D y) :
    ¬ Cubic G D := by
  intro h
  obtain ⟨y,ny⟩ := proper
  apply ny
  refine m.connected D (fun _ _ => trivial) nonempty ?_ y trivial
  intro x z dx _ xz
  obtain ⟨a,b,c,da,db,dc,xa,xb,xc,ab,ac,bc⟩ := h x dx
  have := G.deg xa xb xc xz ab ac bc
  grind

theorem component (G : Graph V) (dx : D x) :
    ∃ S : V → Prop, S x ∧ (∀ y, S y → D y) ∧
      (∀ y z, S y → D z → G.E y z → S z) ∧ Connected G S := by
  let S := fun y => ∀ P : V → Prop, P x → (∀ u v, P u → D v → G.E u v → P v) → P y
  have sx : S x := fun _ h _ => h
  have sub : ∀ y, S y → D y := fun _ h => h D dx (fun _ _ _ dv _ => dv)
  have closed : ∀ y z, S y → D z → G.E y z → S z :=
    fun y z sy dz yz P px cl => cl y z (sy P px cl) dz yz
  refine ⟨S,sx,sub,closed,?_⟩
  intro T ts ne cl y sy
  have tx : T x := by
    apply Classical.byContradiction
    intro nx
    obtain ⟨w,tw⟩ := ne
    have sw := ts w tw
    apply (sw (fun r => S r ∧ ¬ T r) ⟨sx,nx⟩ ?_).2 tw
    exact fun u v hu dv uv => ⟨closed u v hu.1 dv uv,fun tv => hu.2 (cl v u tv hu.1 (G.sym uv))⟩
  exact sy T tx (fun u v tu dv uv => cl u v tu (closed u v (ts u tu) dv uv) uv)

theorem merge {S : V → Prop} {g : V → Color}
    (cl : ∀ y z, S y → D z → G.E y z → S z)
    (hs : Induced G S f) (hc : Induced G (fun y => D y ∧ ¬ S y) g) :
    ∃ k, Induced G D k := by
  classical
  refine ⟨fun y => if S y then f y else g y,⟨?_,?_⟩⟩
  · intro x y dx dy xy
    by_cases sx : S x
    · have sy := cl x y sx dy xy
      simp [sx,sy,hs.edge sx sy xy]
    · have ny : ¬ S y := fun sy => sx (cl y x sy dx (G.sym xy))
      simp [sx,ny,hc.edge ⟨dx,sx⟩ ⟨dy,ny⟩ xy]
  · intro x y z dx dy dz xz xy yz
    by_cases sx : S x
    · have sy := cl x y sx dy xy
      have sz := cl y z sy dz yz
      simpa [sx,sz] using hs.walk sx sy sz xz xy yz
    · have ny : ¬ S y := fun sy => sx (cl y x sy dx (G.sym xy))
      have nz : ¬ S z := fun sz => ny (cl z y sz dy (G.sym yz))
      simpa [sx,nz] using hc.walk ⟨dx,sx⟩ ⟨dy,ny⟩ ⟨dz,nz⟩ xz xy yz

theorem Minimal.color (m : Minimal G) (proper : ∃ x, ¬ D x) (L : List V)
    (all : ∀ x, D x → x ∈ L) : ∃ f, Induced G D f := by
  induction L generalizing D with
  | nil =>
    have h : ∀ x, ¬ D x := by simpa using all
    exact ⟨fun _ => 0,⟨fun dx => False.elim (h _ dx),fun dx => False.elim (h _ dx)⟩⟩
  | cons x L ih =>
    by_cases dx : D x
    · obtain ⟨S,sx,sub,cl,conn⟩ := component G dx
      have small : ∃ y, ¬ S y := by
        obtain ⟨y,ny⟩ := proper
        exact ⟨y,fun sy => ny (sub y sy)⟩
      obtain ⟨f,hf⟩ := m.smaller S ⟨x,sx⟩ small conn (m.defect ⟨x,sx⟩ small)
      obtain ⟨g,hg⟩ := ih (D := fun y => D y ∧ ¬ S y) ⟨x,fun h => h.2 sx⟩
        (fun y hy => (List.mem_cons.mp (all y hy.1)).resolve_left (by grind))
      exact merge cl hf hg
    · exact ih proper (fun y dy => (List.mem_cons.mp (all y dy)).resolve_left (by grind))

theorem Minimal.obstruction (m : Minimal G) (t : Tri G D a b c) :
    ∃ f, Obstruction G D a b c f := by
  obtain ⟨L,all⟩ := m.finite
  obtain ⟨f,h⟩ := m.color (D := D) ⟨a,by simp [t.out]⟩ L (fun x _ => all x)
  have valid : Valid G D f := by
    refine ⟨h.edge,?_⟩
    intro x y dx dy xy near px
    rcases near with e|⟨z,xz,zy⟩
    · exact h.edge dx dy e
    · exact h.walk dx (t.middle dx dy xy xz zy) dy xy xz zy px
  obtain ⟨g,mg,_⟩ := maximize valid L (fun x _ => all x)
  exact ⟨g,t,m.bad,mg⟩

-- Quantification over ordered triangles applies to all three vertices.
-- Existence and uniqueness of the exterior neighbor pins their degree at 3.
structure Restrictions (G : Graph V) : Prop where
  spokes : ∀ {a b c}, G.E a b → G.E b c → G.E c a →
    ∃ x y z, G.E a x ∧ G.E b y ∧ G.E c z ∧
      (x ≠ a ∧ x ≠ b ∧ x ≠ c) ∧ (y ≠ a ∧ y ≠ b ∧ y ≠ c) ∧ (z ≠ a ∧ z ≠ b ∧ z ≠ c) ∧
      x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ ¬ G.E x y ∧ ¬ G.E x z ∧ ¬ G.E y z ∧
      ∀ w, G.E a w → w ≠ b → w ≠ c → w = x
  unique : ∀ {a b c}, G.E a b → G.E b c → G.E c a → UniqueAt G a b c
  separated : ∀ {a b c x}, G.E a b → G.E b c → G.E c a → G.E a x →
    x ≠ b → x ≠ c → ¬ TriangleAt G x
  squareFree : ∀ {a}, TriangleAt G a → ¬ SquareAt G a ∧ ∀ x, G.E a x → ¬ SquareAt G x

def Exterior (a b c x : V) := x ≠ a ∧ x ≠ b ∧ x ≠ c

theorem triangle_restriction (m : Minimal G) : Restrictions G := by
  have get : ∀ {a b c}, G.E a b → G.E b c → G.E c a →
      ∃ f, Obstruction G (Exterior a b c) a b c f :=
    fun ab bc ca => m.obstruction ⟨ab,bc,ca,fun _ => Iff.rfl⟩
  obtain ⟨L,all⟩ := m.finite
  constructor
  · intro a b c ab bc ca
    obtain ⟨f,o⟩ := get ab bc ca
    obtain ⟨x,dx,ax⟩ := o.existsSpoke
    obtain ⟨y,dy,by'⟩ := o.rot.existsSpoke
    obtain ⟨z,dz,cz⟩ := o.rot.rot.existsSpoke
    have xy := o.disjoint dx ax dy by'
    have xz := o.flip.disjoint dx ax dz cz
    have yz := o.rot.disjoint dy by' dz cz
    exact ⟨x,y,z,ax,by',cz,dx,dy,dz,xy.1,xz.1,yz.1,xy.2,xz.2,yz.2,
      fun w aw wb wc => o.t.uniq ⟨Ne.symm (G.irr aw),wb,wc⟩ dx aw ax⟩
  · intro a b c ab bc ca
    obtain ⟨_,o⟩ := get ab bc ca
    exact o.unique
  · intro a b c x ab bc ca ax xb xc
    obtain ⟨_,o⟩ := get ab bc ca
    exact (o.outsideClean L (fun y _ => all y) ⟨Ne.symm (G.irr ax),xb,xc⟩ ax).1
  · rintro a ⟨b,c,ab,bc,ca⟩
    obtain ⟨_,o⟩ := get ab bc ca
    refine ⟨o.noSquare,?_⟩
    intro x ax
    by_cases xb : x = b
    · subst x
      exact o.rot.noSquare
    by_cases xc : x = c
    · subst x
      exact o.rot.rot.noSquare
    exact (o.outsideClean L (fun y _ => all y) ⟨Ne.symm (G.irr ax),xb,xc⟩ ax).2

end TriangleRestriction

-- List-coloring steps at a minimal uncolorable set.
import SubcubicPacking.Exchange

namespace Lists

set_option autoImplicit false
open Classical
abbrev Color := Fin 5
abbrev L := Color → Prop

/-- At least n choices, in the form useful for greedy coloring. -/
def Many (n : Nat) (P : L) : Prop :=
  ∀ l : List Color, l.length < n → ∃ a, P a ∧ a ∉ l

variable {P Q R U : L} {n : Nat}

theorem Many.one (m : Many 1 P) : ∃ a, P a := by
  obtain ⟨a, h, _⟩ := m [] (by decide)
  exact ⟨a,h⟩

theorem Many.two (m : Many 2 P) (x : Color) : ∃ a, P a ∧ a ≠ x := by
  simpa using m [x] (by simp)

theorem Many.three (m : Many 3 P) (x y : Color) : ∃ a, P a ∧ a ≠ x ∧ a ≠ y := by
  simpa using m [x,y] (by simp)

theorem Many.cut (m : Many (n+1) P) (x : Color) : Many n (fun a => P a ∧ a ≠ x) := by
  intro l hl
  obtain ⟨a, ha, h⟩ := m (x::l) (by simpa)
  simp at h
  exact ⟨a,⟨ha,h.1⟩,h.2⟩

theorem two_of_pair {a b : Color} (ha : P a) (hb : P b) (ne : a ≠ b) : Many 2 P := by
  intro l hl
  by_cases h : a ∈ l
  · refine ⟨b,hb,fun k => ?_⟩
    have nd : [a,b].Nodup := by simp [ne]
    have := nd.length_le_of_subset (l₂ := l) (by simp [List.cons_subset, h, k])
    simp at this
    omega
  exact ⟨a,ha,h⟩

theorem palette (l : List Color) (h : l.length < 5) : ∃ x : Color, x ∉ l := by
  apply Classical.byContradiction
  intro hn
  have sub : List.finRange 5 ⊆ l := fun x _ => Classical.byContradiction (fun k => hn ⟨x,k⟩)
  have := (List.nodup_finRange 5).length_le_of_subset sub
  rw [List.length_finRange] at this
  omega

def Blocked (P Q R : L) : Prop :=
  ∀ a b c, P a → Q b → R c → a ≠ b → a ≠ c → b ≠ c → False

theorem Blocked.swap (bad : Blocked P Q R) : Blocked Q P R :=
  fun a b c ha hb hc ab ac bc => bad b a c hb ha hc ab.symm bc ac

theorem Blocked.small (bad : Blocked P Q R) (q : Many 2 Q) (r : Many 1 R) :
    ¬Many 3 P := by
  intro p
  obtain ⟨c,hc⟩ := r.one
  obtain ⟨b,hb,bc⟩ := q.two c
  obtain ⟨a,ha,ab,ac⟩ := p.three b c
  exact bad a b c ha hb hc ab ac bc

theorem Blocked.sub (bad : Blocked P Q R) (p : Many 2 P) (q : Many 2 Q)
    (r : Many 1 R) : (∀ a, P a → Q a) ∧ (∀ c, R c → Q c) := by
  have sub : ∀ c, R c → Q c := by
    intro c hc
    apply Classical.byContradiction
    intro notQ
    obtain ⟨a,ha,ac⟩ := p.two c
    obtain ⟨b,hb,ba⟩ := q.two a
    exact bad a b c ha hb hc ba.symm ac (fun e => notQ (e ▸ hb))
  refine ⟨?_,sub⟩
  intro a ha
  obtain ⟨c,hc⟩ := r.one
  obtain ⟨b,hb,bc⟩ := q.two c
  apply Classical.byContradiction
  intro notQ
  exact bad a b c ha hb hc (fun e => notQ (e.symm ▸ hb))
    (fun e => notQ (e.symm ▸ sub c hc)) bc

theorem Blocked.smallThird (bad : Blocked P Q R) (p : Many 2 P) (q : Many 2 Q) :
    ¬Many 3 R := by
  intro r
  obtain ⟨a,ha,_⟩ := p.two 0
  obtain ⟨b,hb,ba⟩ := q.two a
  obtain ⟨c,hc,ca,cb⟩ := r.three a b
  exact bad a b c ha hb hc ba.symm ca.symm cb.symm

variable {V : Type}

/-- Adjacency in the induced square. The witness of a two-step walk is unrestricted. -/
def Edge (G : Exchange.Graph V) (K : V → Prop) (x y : V) : Prop :=
  K x ∧ K y ∧ x ≠ y ∧ (G.A x y = 1 ∨ ∃ w, G.A x w = 1 ∧ G.A y w = 1)

variable {G : Exchange.Graph V} {K : V → Prop} {x y z : V}
variable {t : List V} {f : V → Color}

theorem Edge.rev (e : Edge G K x y) : Edge G K y x := by
  refine ⟨e.2.1,e.1,e.2.2.1.symm,?_⟩
  rcases e.2.2.2 with h | ⟨w,h,k⟩
  · exact .inl ((G.sym y x).trans h)
  exact .inr ⟨w,k,h⟩

def Proper (G : Exchange.Graph V) (K : V → Prop) (t : List V) (f : V → Color) : Prop :=
  ∀ x y, Edge G K x y → x ∉ t → y ∉ t → f x ≠ f y

structure Critical (G : Exchange.Graph V) (K : V → Prop) : Prop where
  bad : ∀ f, ¬Proper G K [] f
  delete : ∀ x, K x → ∃ f, Proper G K [x] f

theorem Critical.rest (cr : Critical G K) (hx : K x) (m : x ∈ t) :
    ∃ f, Proper G K t f := by
  obtain ⟨f,hf⟩ := cr.delete x hx
  refine ⟨f,fun u v e hu hv => hf u v e ?_ ?_⟩
  · simpa using (show u ≠ x from fun eq => hu (eq.symm ▸ m))
  · simpa using (show v ≠ x from fun eq => hv (eq.symm ▸ m))

def Out (G : Exchange.Graph V) (K : V → Prop) (t : List V) (x y : V) : Prop :=
  Edge G K x y ∧ y ∉ t

def Free (G : Exchange.Graph V) (K : V → Prop) (t : List V) (f : V → Color) (x : V) : L :=
  fun a => ∀ y, Out G K t x y → a ≠ f y

def Cover (G : Exchange.Graph V) (K : V → Prop) (t : List V) (x : V) (l : List V) : Prop :=
  ∀ y, Out G K t x y → y ∈ l

def AtMost (G : Exchange.Graph V) (K : V → Prop) (x : V) (n : Nat) : Prop :=
  ∃ l : List V, l.length ≤ n ∧ ∀ y, Edge G K x y → y ∈ l

theorem manyColors {l : List Color} (size : l.length + n ≤ 5)
    (cov : ∀ y, Out G K t x y → f y ∈ l) : Many n (Free G K t f x) := by
  intro s hs
  obtain ⟨a,ha⟩ := palette (l ++ s) (by rw [List.length_append]; omega)
  simp only [List.mem_append, not_or] at ha
  exact ⟨a,fun y e eq => ha.1 (eq.symm ▸ cov y e),ha.2⟩

theorem Cover.many {l : List V} (cov : Cover G K t x l) (size : l.length + n ≤ 5) :
    Many n (Free G K t f x) := by
  apply manyColors (l := l.map f) (by simpa)
  exact fun y e => List.mem_map.mpr ⟨y,cov y e,rfl⟩

theorem AtMost.many {d : Nat} (deg : AtMost G K x d)
    (inside : List V) (nd : inside.Nodup) (sub : inside ⊆ t)
    (adj : ∀ y ∈ inside, Edge G K x y) (size : d + n ≤ 5 + inside.length) :
    Many n (Free G K t f x) := by
  obtain ⟨l,len,cov⟩ := deg
  let p := fun y => decide (y ∈ t)
  have count : inside.length ≤ (l.filter p).length :=
    nd.length_le_of_subset (fun y h => List.mem_filter.mpr ⟨cov y (adj y h),decide_eq_true (sub h)⟩)
  have sum := (List.filter_append_perm p l).length_eq
  rw [List.length_append] at sum
  have rest : Cover G K t x (l.filter (fun y => !p y)) := by
    intro y h
    exact List.mem_filter.mpr ⟨cov y h.1, by simp [p,h.2]⟩
  exact rest.many (by omega)

theorem extend (cr : Critical G K) (ok : Proper G K t f) (g : V → Color)
    (free : ∀ u ∈ t, Free G K t f u (g u))
    (internal : ∀ u ∈ t, ∀ v ∈ t, Edge G K u v → g u ≠ g v) : False := by
  apply cr.bad (fun u => if u ∈ t then g u else f u)
  intro u v e _ _
  by_cases hu : u ∈ t <;> by_cases hv : v ∈ t
  · simpa [hu,hv] using internal u hu v hv e
  · simpa [hu,hv] using free u hu v ⟨e,hv⟩
  · simpa [hu,hv] using (free v hv u ⟨e.rev,hu⟩).symm
  · simpa [hu,hv] using ok u v e hu hv

theorem change (ok : Proper G K t f) {a : Color} (ha : Free G K t f x a) :
    Proper G K t (fun y => if y = x then a else f y) := by
  intro u v e hu hv
  by_cases h : u = x
  · subst u
    simpa [e.2.2.1.symm] using ha v ⟨e,hv⟩
  by_cases k : v = x
  · subst v
    simpa [h] using (ha u ⟨e.rev,hu⟩).symm
  simpa [h,k] using ok u v e hu hv

variable {v h b a d r s j : V}

abbrev tri (v h b : V) := [v,h,b]

structure Share (G : Exchange.Graph V) (K : V → Prop) (v h b a d r s j : V) : Prop where
  vh : Edge G K v h
  vb : Edge G K v b
  hb : Edge G K h b
  cv : Cover G K (tri v h b) v [a,d,r]
  ch : Cover G K (tri v h b) h [r,s,j]
  db : AtMost G K b 6

theorem Share.block (sh : Share G K v h b a d r s j) (cr : Critical G K)
    (ok : Proper G K (tri v h b) f) :
    Blocked (Free G K (tri v h b) f v) (Free G K (tri v h b) f h)
      (Free G K (tri v h b) f b) := by
  intro i k l hi hk hl ik il kl
  let g := fun u => if u = v then i else if u = h then k else l
  have vh := sh.vh.2.2.1
  have vb := sh.vb.2.2.1
  have hb := sh.hb.2.2.1
  have gv : g v = i := by simp [g]
  have gh : g h = k := by simp [g,vh.symm]
  have gb : g b = l := by simp [g,vb.symm,hb.symm]
  apply extend cr ok g
  · simp [tri,gv,gh,gb,hi,hk,hl]
  intro u hu w hw e
  have ne := e.2.2.1
  simp only [tri,List.mem_cons,List.not_mem_nil,or_false] at hu hw
  grind

structure Rigid (G : Exchange.Graph V) (K : V → Prop) (t : List V)
    (f : V → Color) (v h b : V) : Prop where
  same : ∀ i, Free G K t f v i ↔ Free G K t f h i
  sub : ∀ i, Free G K t f b i → Free G K t f v i
  smallV : ¬Many 3 (Free G K t f v)
  smallH : ¬Many 3 (Free G K t f h)
  smallB : ¬Many 3 (Free G K t f b)

theorem Share.rigid (sh : Share G K v h b a d r s j) (cr : Critical G K)
    (ok : Proper G K (tri v h b) f) : Rigid G K (tri v h b) f v h b := by
  have bad := sh.block cr ok
  have vm := sh.cv.many (f := f) (n := 2) (by simp)
  have hm := sh.ch.many (f := f) (n := 2) (by simp)
  have bm : Many 1 (Free G K (tri v h b) f b) :=
    sh.db.many [v,h] (by simp [sh.vh.2.2.1]) (by simp [tri,List.cons_subset])
      (by simp [sh.vb.rev,sh.hb.rev]) (by simp)
  have left := bad.sub vm hm bm
  have right := bad.swap.sub hm vm bm
  exact ⟨fun i => ⟨left.1 i,right.1 i⟩,right.2,
    bad.small hm bm,bad.swap.small vm bm,bad.smallThird vm hm⟩

theorem forced (cov : Cover G K t x [a,d,r]) (small : ¬Many 3 (Free G K t f x)) :
    Out G K t x a ∧ f a ≠ f d ∧ f a ≠ f r := by
  apply Classical.byContradiction
  intro no
  apply small
  apply manyColors (l := [f d,f r]) (by simp)
  intro y e
  have mem := cov y e
  simp at mem ⊢
  rcases mem with eq | eq | eq
  · subst y
    by_cases hd : f a = f d
    · exact .inl hd
    by_cases hr : f a = f r
    · exact .inr hr
    exact False.elim (no ⟨e,hd,hr⟩)
  · exact .inl (congrArg f eq)
  · exact .inr (congrArg f eq)

theorem Cover.rot (cov : Cover G K t x [a,d,r]) : Cover G K t x [d,r,a] := by
  intro y e
  have m := cov y e
  simp at m ⊢
  grind

theorem triple (cov : Cover G K t x [a,d,r]) (small : ¬Many 3 (Free G K t f x)) :
    Out G K t x a ∧ Out G K t x d ∧ Out G K t x r ∧ [f a,f d,f r].Nodup := by
  obtain ⟨ea,ad,ar⟩ := forced cov small
  obtain ⟨ed,dr,_⟩ := forced cov.rot small
  exact ⟨ea,ed,(forced cov.rot.rot small).1, by simp [ad,ar,dr]⟩

theorem Free.mem {i : Color} (cov : Cover G K t x [a,d,r])
    (no : ¬Free G K t f x i) : i ∈ [f a,f d,f r] := by
  apply Classical.byContradiction
  intro out
  apply no
  intro y hy eq
  have h := cov y hy
  simp at out h
  grind

theorem Share.pairs (sh : Share G K v h b a d r s j) (cr : Critical G K)
    (ok : Proper G K (tri v h b) f) :
    ∀ i, i ∈ [f a,f d] ↔ i ∈ [f s,f j] := by
  have m := sh.rigid cr ok
  obtain ⟨ea,ed,_,nd⟩ := triple sh.cv m.smallV
  obtain ⟨_,es,ej,nd'⟩ := triple sh.ch m.smallH
  simp at nd nd'
  intro i
  constructor
  · intro hi
    have no : ¬Free G K (tri v h b) f h i := by
      intro u
      have w := (m.same i).mpr u
      simp [w a ea,w d ed] at hi
    have := Free.mem sh.ch no
    simp at hi this ⊢
    grind
  intro hi
  have no : ¬Free G K (tri v h b) f v i := by
    intro u
    have w := (m.same i).mp u
    simp [w s es,w j ej] at hi
  have := Free.mem sh.cv no
  simp at hi this ⊢
  grind

/-- B must have an exterior neighbor outside A,D,S. -/
theorem Share.extra (sh : Share G K v h b a d r s j) (cr : Critical G K)
    (ok : Proper G K (tri v h b) f) :
    ∃ y, Out G K (tri v h b) b y ∧ y ∉ [a,d,s] := by
  apply Classical.byContradiction
  intro no
  apply (sh.rigid cr ok).smallB
  apply manyColors (l := [f a,f d]) (by simp)
  intro y e
  have m : y ∈ [a,d,s] := Classical.byContradiction (fun k => no ⟨y,e,k⟩)
  have sub := (sh.pairs cr ok (f s)).mpr (by simp)
  simp at m sub ⊢
  grind

theorem twoT (sh : Share G K v h b a d r s j) (cr : Critical G K)
    (noCont : Cover G K (tri v h b) b [a,d,s]) : False := by
  obtain ⟨f,ok⟩ := cr.rest sh.vh.1 (t := tri v h b) (by simp [tri])
  obtain ⟨y,e,out⟩ := sh.extra cr ok
  exact out (noCont y e)

/-- A saturated triple cannot lose a color while its partner keeps that color. -/
theorem fixedSlot (ok : Proper G K t f) (cov : Cover G K t x [a,d,r])
    (other : Cover G K t y [s,j,b]) (disjoint : a ∉ [s,j,b])
    (rule : ∀ g, Proper G K t g →
      (¬Many 3 (Free G K t g x)) ∧ (∀ i, Free G K t g x i ↔ Free G K t g y i))
    (removed : List V) (nd : removed.Nodup) (sub : removed ⊆ t)
    (adj : ∀ u ∈ removed, Edge G K a u) (len : removed.length = 2) :
    ¬AtMost G K a 5 := by
  intro low
  have choices : Many 2 (Free G K t f a) :=
    low.many removed nd sub adj (by omega)
  obtain ⟨i,hi,ne⟩ := choices.two (f a)
  let g := fun u => if u = a then i else f u
  have ok' : Proper G K t g := change ok hi
  obtain ⟨ea,ad,ar⟩ := forced cov (rule f ok).1
  have ga : g a = i := by simp [g]
  have gd : g d = f d := ite_eq_right (fun eq => ad (congrArg f eq.symm))
  have gr : g r = f r := ite_eq_right (fun eq => ar (congrArg f eq.symm))
  have free : Free G K t g x (f a) := by
    intro u e
    have m := cov u e
    simp at m
    rcases m with rfl | rfl | rfl
    · exact ga.symm ▸ ne.symm
    · rw [gd]; exact ad
    · rw [gr]; exact ar
  have old : Free G K t f y (f a) := by
    intro u e
    have h : u ≠ a := fun eq => disjoint (eq ▸ other u e)
    simpa [g,h] using (rule g ok').2 (f a) |>.mp free u e
  exact (rule f ok).2 (f a) |>.mpr old a ea rfl

structure Consequences (G : Exchange.Graph V) (K : V → Prop)
    (v h b a d r s j : V) : Prop where
  retained : K a ∧ K d ∧ K r ∧ K s ∧ K j
  extra : ∃ y, Out G K (tri v h b) b y ∧ y ∉ [a,d,s]
  sHigh : ¬AtMost G K s 5
  dHigh : d = j ∨ ¬AtMost G K d 5

theorem adjacentShares (sh : Share G K v h b a d r s j) (cr : Critical G K)
    (sep : s ∉ [a,d,r]) (sb : K s → Edge G K s b) (db : K d → Edge G K d b) :
    Consequences G K v h b a d r s j := by
  obtain ⟨f,ok⟩ := cr.rest sh.vh.1 (t := tri v h b) (by simp [tri])
  have m := sh.rigid cr ok
  obtain ⟨ea,ed,er,nd⟩ := triple sh.cv m.smallV
  obtain ⟨_,es,ej,_⟩ := triple sh.ch m.smallH
  have sb := sb es.1.2.1
  have db := db ed.1.2.1
  refine ⟨⟨ea.1.2.1,ed.1.2.1,er.1.2.1,es.1.2.1,ej.1.2.1⟩,sh.extra cr ok,?_,?_⟩
  · apply fixedSlot ok sh.ch.rot sh.cv sep
      (fun g hg => ⟨(sh.rigid cr hg).smallH,fun i => ((sh.rigid cr hg).same i).symm⟩)
      [h,b] (by simp [sh.hb.2.2.1]) (by simp [tri])
      (by simp [es.1.rev,sb]) rfl
  by_cases dj : d = j
  · exact .inl dj
  right
  have ds : d ∉ [r,s,j] := by
    simp at nd sep ⊢
    grind
  exact fixedSlot ok sh.cv.rot sh.ch ds
    (fun g hg => ⟨(sh.rigid cr hg).smallV,(sh.rigid cr hg).same⟩)
    [v,b] (by simp [sh.vb.2.2.1]) (by simp [tri,List.cons_subset])
    (by simp [ed.1.rev,db]) rfl

/-- The four-cycle with arbitrary lists of at least two colors. -/
theorem cycle4 (p : Many 2 P) (q : Many 2 Q) (r' : Many 2 R) (u : Many 2 U) :
    ∃ a b c d, P a ∧ Q b ∧ R c ∧ U d ∧ a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ d ≠ a := by
  by_cases overlap : ∃ a, P a ∧ R a
  · obtain ⟨a,ha,hc⟩ := overlap
    obtain ⟨b,hb,ba⟩ := q.two a
    obtain ⟨d,hd,da⟩ := u.two a
    exact ⟨a,b,a,d,ha,hb,hc,hd,ba.symm,ba,da.symm,da⟩
  by_cases sub : ∀ a, P a → U a
  · obtain ⟨a,ha,_⟩ := p.two 0
    obtain ⟨b,hb,ba⟩ := q.two a
    obtain ⟨c,hc,cb⟩ := r'.two b
    obtain ⟨d,hd,da⟩ := p.two a
    have cd : c ≠ d := fun eq => overlap ⟨d,hd,eq ▸ hc⟩
    exact ⟨a,b,c,d,ha,hb,hc,sub d hd,ba.symm,cb.symm,cd,da⟩
  apply Classical.byContradiction
  intro no
  apply sub
  intro a ha
  apply Classical.byContradiction
  intro miss
  obtain ⟨b,hb,ba⟩ := q.two a
  obtain ⟨c,hc,cb⟩ := r'.two b
  obtain ⟨d,hd,dc⟩ := u.two c
  exact no ⟨a,b,c,d,ha,hb,hc,hd,ba.symm,cb.symm,dc.symm,fun e => miss (e ▸ hd)⟩

variable {ZL : L}

def FanColors (closed : Prop) (ZL P Q R U : L) : Prop :=
  ∃ z a b c d, ZL z ∧ P a ∧ Q b ∧ R c ∧ U d ∧
    a ≠ z ∧ b ≠ z ∧ c ≠ z ∧ d ≠ z ∧
    a ≠ b ∧ b ≠ c ∧ c ≠ d ∧ (closed → d ≠ a)

theorem openPath (m : Many 3 ZL) (p : Many 2 P) (q : Many 3 Q)
    (r' : Many 3 R) (u : Many 2 U) : FanColors False ZL P Q R U := by
  obtain ⟨i,hi,_⟩ := p.two 0
  obtain ⟨j,hj,ji⟩ := p.two i
  obtain ⟨z,hz,zi,zj⟩ := m.three i j
  have spare : Many 2 (fun x => P x ∧ x ≠ z) :=
    two_of_pair ⟨hj,zj.symm⟩ ⟨hi,zi.symm⟩ ji
  obtain ⟨d,hd,dz⟩ := u.two z
  obtain ⟨c,hc,cz,cd⟩ := r'.three z d
  obtain ⟨b,hb,bz,bc⟩ := q.three z c
  obtain ⟨a,⟨ha,az⟩,ab⟩ := spare.two b
  exact ⟨z,a,b,c,d,hz,ha,hb,hc,hd,az,bz,cz,dz,ab,bc,cd,False.elim⟩

theorem closedPath (m : Many 3 ZL) (p : Many 3 P) (q : Many 3 Q)
    (r' : Many 3 R) (u : Many 3 U) : FanColors True ZL P Q R U := by
  obtain ⟨z,hz,_⟩ := m.three 0 1
  obtain ⟨a,b,c,d,⟨ha,az⟩,⟨hb,bz⟩,⟨hc,cz⟩,⟨hd,dz⟩,ab,bc,cd,da⟩ :=
    cycle4 (p.cut z) (q.cut z) (r'.cut z) (u.cut z)
  exact ⟨z,a,b,c,d,hz,ha,hb,hc,hd,az,bz,cz,dz,ab,bc,cd,fun _ => da⟩

variable {c : V}

/-- Order z, h, V, V', h'. Both possible endpoint adjacencies are allowed. -/
structure Fan (G : Exchange.Graph V) (K : V → Prop) (z a b c d : V) : Prop where
  distinct : [z,a,b,c,d].Nodup
  za : Edge G K z a
  zb : Edge G K z b
  zc : Edge G K z c
  zd : Edge G K z d
  ab : Edge G K a b
  bc : Edge G K b c
  cd : Edge G K c d
  ac : ¬Edge G K a c
  bd : ¬Edge G K b d
  dz : AtMost G K z 6
  da : AtMost G K a 5
  db : AtMost G K b 5
  dc : AtMost G K c 5
  dd : AtMost G K d 5

theorem Fan.color (w : Fan G K z a b c d) (f : V → Color) :
    let F := Free G K [z,a,b,c,d] f
    FanColors (Edge G K a d) (F z) (F a) (F b) (F c) (F d) := by
  have nd := w.distinct
  simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
  let F := Free G K [z,a,b,c,d] f
  have mz : Many 3 (F z) := w.dz.many [a,b,c,d] (List.nodup_cons.mp w.distinct).2 (by simp)
    (by simp [w.za,w.zb,w.zc,w.zd]) (by simp)
  have mb : Many 3 (F b) := w.db.many [z,a,c] (by simp; grind)
    (by simp [List.cons_subset]) (by simp [w.zb.rev,w.ab.rev,w.bc]) (by simp)
  have mc : Many 3 (F c) := w.dc.many [z,b,d] (by simp; grind)
    (by simp [List.cons_subset]) (by simp [w.zc.rev,w.bc.rev,w.cd]) (by simp)
  by_cases e : Edge G K a d
  · have ma : Many 3 (F a) := w.da.many [z,b,d] (by simp; grind)
      (by simp [List.cons_subset]) (by simp [w.za.rev,w.ab,e]) (by simp)
    have md : Many 3 (F d) := w.dd.many [z,a,c] (by simp; grind)
      (by simp [List.cons_subset]) (by simp [w.zd.rev,e.rev,w.cd.rev]) (by simp)
    rw [eq_true e]
    exact closedPath mz ma mb mc md
  have ma : Many 2 (F a) := w.da.many [z,b] (by simp; grind)
    (by simp [List.cons_subset]) (by simp [w.za.rev,w.ab]) (by simp)
  have md : Many 2 (F d) := w.dd.many [z,c] (by simp; grind)
    (by simp [List.cons_subset]) (by simp [w.zd.rev,w.cd.rev]) (by simp)
  rw [eq_false e]
  exact openPath mz ma mb mc md

theorem zAdjacentT (cr : Critical G K) (w : Fan G K z a b c d) : False := by
  obtain ⟨f,ok⟩ := cr.rest w.za.1 (t := [z,a,b,c,d]) (by simp)
  obtain ⟨i,j',k,l,m,hi,hj,hk,hl,hm,ji,ki,li,mi,jk,kl,lm,close⟩ := w.color f
  let g := fun u => if u = z then i else if u = a then j' else
    if u = b then k else if u = c then l else m
  have nd := w.distinct
  simp at nd
  have gz : g z = i := by simp [g]
  have ga : g a = j' := by simp [g,w.za.2.2.1.symm]
  have gb : g b = k := by simp [g,w.zb.2.2.1.symm,w.ab.2.2.1.symm]
  have gc : g c = l := by
    have ca : c ≠ a := by grind
    simp [g,w.zc.2.2.1.symm,ca,w.bc.2.2.1.symm]
  have gd : g d = m := by
    have da : d ≠ a := by grind
    have db : d ≠ b := by grind
    simp [g,w.zd.2.2.1.symm,da,db,w.cd.2.2.1.symm]
  apply extend cr ok g
  · simp [gz,ga,gb,gc,gd,hi,hj,hk,hl,hm]
  intro u hu v' hv e
  have ne := e.2.2.1
  have rev := e.rev
  have ac := w.ac
  have bd := w.bd
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hu hv
  grind

/-- The classification in the exchange notation. -/
def Bad (G : Exchange.Graph V) (i : V → Int) (K : V → Prop) (s : V) : Prop :=
  G.paint i s = 1 ∧ ∃ p, K p ∧ G.A s p = 1 ∧ G.paint i p = 2 ∧ G.nP i p = 1

def IsX (G : Exchange.Graph V) (i : V → Int) (x : V) : Prop :=
  G.paint i x = 2 ∧ G.nP i x = 2

variable {i : V → Int}

theorem twoNonwhite (geo : G.Geometry) (val : G.Valid i) (e : G.A d b = 1)
    (k : G.A d y = 1) (ne : b ≠ y) (nb : i b = 0) (ny : i y = 0)
    (nd : i d = 0) : G.paint i d = 2 := by
  obtain ⟨p,q,u,t'⟩ := geo.three d
  have bound : G.N i d ≤ 1 := by
    rw [t'.eval]
    have := val p
    have := val q
    have := val u
    rcases t'.casesOf e with rfl | rfl | rfl <;>
      rcases t'.casesOf k with eq | eq | eq <;> first
        | exact False.elim (ne eq.symm)
        | subst y; omega
  have := val d
  unfold Exchange.Graph.paint
  omega

/-- The assumptions here concern only local G-neighborhoods and their
    square degrees. In particular the continuation need not be assumed to exist. -/
structure Local (G : Exchange.Graph V) (i : V → Int) (K : V → Prop)
    (v h b a d r s j : V) : Prop extends Share G K v h b a d r s j where
  sep : s ∉ [a,d,r]
  sb : K s → Edge G K s b
  bd : G.A b d = 1
  vbG : G.A v b = 1
  vd : v ≠ d
  pv : G.paint i v = 2
  pb : G.paint i b = 2
  nd : i d = 0
  cont : ∀ y, Out G K (tri v h b) b y → y ∉ [a,d,s] → G.A d y = 1 ∧ i y = 0
  jKind : G.paint i j = 1 ∨ ∃ p, ¬K p ∧ G.paint i p = 2 ∧ G.A p j = 1
  dLow : K d → G.paint i d = 2 → G.nP i d ≠ 2 → AtMost G K d 5
  sKind : IsX G i b → G.paint i s = 1
  sLow : K s → G.paint i s = 1 → ¬Bad G i K s → AtMost G K s 5

theorem goodAdjacent (geo : G.Geometry) (val : G.Valid i) (cr : Critical G K)
    (loc : Local G i K v h b a d r s j) :
    IsX G i b ∧ K d ∧ IsX G i d ∧ K s ∧ Bad G i K s ∧
      ∃ y, K y ∧ G.A d y = 1 ∧ i y = 0 ∧ y ≠ b := by
  have kb := loc.vb.2.1
  have db : K d → Edge G K d b := fun kd =>
    ⟨kd,kb,(Exchange.Graph.adjNe loc.bd).symm,.inl (Exchange.Graph.rev loc.bd)⟩
  have facts := adjacentShares loc.toShare cr loc.sep loc.sb db
  have kd := facts.retained.2.1
  obtain ⟨y,out,extra⟩ := facts.extra
  obtain ⟨dy,ny⟩ := loc.cont y out extra
  have nb : i b = 0 := by
    have pb := loc.pb
    have := val b
    unfold Exchange.Graph.paint at pb
    omega
  have pd := twoNonwhite geo val (Exchange.Graph.rev loc.bd) dy out.1.2.2.1 nb ny loc.nd
  have xb : IsX G i b := ⟨loc.pb,
    (Exchange.Graph.commonX geo val loc.vd loc.pv pd
      (y := b) ⟨loc.vbG,Exchange.Graph.rev loc.bd,loc.pb⟩).1⟩
  have ks := facts.retained.2.2.2.1
  have bad : Bad G i K s := Classical.byContradiction
    (fun e => facts.sHigh (loc.sLow ks (loc.sKind xb) e))
  refine ⟨xb,kd,⟨pd,?_⟩,ks,bad,y,out.1.2.1,dy,ny,out.1.2.2.1.symm⟩
  rcases facts.dHigh with eq | high
  · subst j
    rcases loc.jKind with e | ⟨p,np,pp,ap⟩
    · omega
    have ne : b ≠ p := fun bp => np (bp ▸ kb)
    exact (Exchange.Graph.commonX geo val ne loc.pb pp (y := d) ⟨loc.bd,ap,pd⟩).1
  exact Classical.byContradiction (fun e => high (loc.dLow kd pd e))

end Lists

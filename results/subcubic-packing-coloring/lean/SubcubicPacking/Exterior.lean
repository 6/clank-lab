-- A maximal coloring outside a 4-cycle.
import SubcubicPacking.Masks
namespace Square
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
set_option linter.unusedVariables false
variable {V : Type}
structure Graph (V : Type) where
  E : V → V → Prop
  sym : ∀ {x y}, E x y → E y x
  irr : ∀ {x}, ¬ E x x
  deg : ∀ x y, E x y → ∃ u v, ∀ t, E y t → t ≠ x → t = u ∨ t = v

namespace Graph
variable (G : Graph V)
def Spot (x : V) := (∃ u v, ∀ t, G.E x t → t = u ∨ t = v) ∧
  ∀ {u v}, G.E x u → G.E x v → ¬ G.E u v
def Thin (x : V) := ∀ {u v}, G.E x u → G.E x v → u = v
def Near (x y : V) := G.E x y ∨ ∃ z, G.E x z ∧ G.E z y
structure Good (c : V → B) : Prop where
  atom : ∀ x, At1 (c x)
  edge : ∀ {x y}, G.E x y → c x ≠ c y
  near : ∀ {x y}, x ≠ y → G.Near x y → Apart (c x) (c y)
noncomputable def N (c : V → B) (x : V) : B := (existsMask (G.E x) c).choose
variable {G}
theorem mem {x t : V} {c : V → B} (h : G.E x t) : Sub (c t) (G.N c x) :=
  (existsMask (G.E x) c).choose_spec.1 t h
theorem cover {x : V} {c : V → B} {k : B} (h : ∀ t, G.E x t → Sub (c t) k) :
    Sub (G.N c x) k := (existsMask (G.E x) c).choose_spec.2 k h

variable {x y z w t : V} {c : V → B}
theorem ne (e : G.E x y) : x ≠ y := by intro h; subst y; exact G.irr e
theorem rev (e : G.Near x y) : G.Near y x := by
  rcases e with h|⟨u,h,i⟩
  · exact .inl (G.sym h)
  · exact .inr ⟨u,G.sym i,G.sym h⟩
theorem third (s : G.Spot x) (h : G.E x y) (i : G.E x z) (j : G.E x w)
    (a : z ≠ y) (b : w ≠ y) : z = w := by
  obtain ⟨u,v,k⟩ := s.1
  rcases k y h with rfl | rfl <;> rcases k z i with rfl | rfl <;>
    rcases k w j with eq|eq <;> grind

theorem cap (s : G.Spot x) (g : G.Good c) : At2 (G.N c x) := by
  obtain ⟨u,v,h⟩ := s.1
  have bound : Sub (G.N c x) (c u ||| c v) := by
    apply cover; intro t ht
    rcases h t ht with rfl|rfl <;> bits
  have a := g.atom u
  have b := g.atom v
  bits

theorem other (s : G.Spot x) (g : G.Good c) (e : G.E x y) :
    ∃ k, At1 k ∧ (∀ u, G.E x u → u ≠ y → Sub (c u) k) ∧ Sub (G.N c x) (c y ||| k) := by
  suffices ∃ k, At1 k ∧ (∀ u, G.E x u → u ≠ y → Sub (c u) k) by
    obtain ⟨k,h,l⟩ := this
    refine ⟨k,h,l,cover ?_⟩
    intro u i
    by_cases a : u = y
    · rw [a]; bits
    · have := l u i a; bits
  by_cases h : ∃ u, G.E x u ∧ u ≠ y
  · obtain ⟨u,i,a⟩ := h
    exact ⟨c u,g.atom u,fun v j b => by rw [third s e j i b a]; exact refl _⟩
  · exact ⟨0, by bits,fun u i a => (h ⟨u,i,a⟩).elim⟩

theorem oneOfZero (s : G.Spot x) (g : G.Good c) (e : G.E x y) (h : c y = 0) :
    At1 (G.N c x) := by
  obtain ⟨k,a,_,b⟩ := other s g e
  bits

theorem dis (g : G.Good c) (x : V) : Apart (c x) (G.N c x) := by
  have b : Sub (G.N c x) (~~~(c x)) := by
    apply cover; intro t h
    have := g.near (ne h) (.inl h)
    bits
  bits

theorem small (g : G.Good c) (s : G.Thin x) : At1 (G.N c x) := by
  by_cases e : ∃ t, G.E x t
  · obtain ⟨t,h⟩ := e
    have b : Sub (G.N c x) (c t) := cover fun u i => by rw [s i h]; exact refl _
    have := g.atom t
    bits
  · have b : Sub (G.N c x) 0 := cover fun u i => (e ⟨u,i⟩).elim
    bits

open Classical in
noncomputable def put (c : V → B) (x : V) (p : B) : V → B :=
  fun u => if u = x then p else c u
@[simp] theorem here {p : B} : put c x p x = p := by simp [put]
theorem away {p : B} (h : y ≠ x) : put c x p y = c y := by simp [put,h]
def Safe (G : Graph V) (c : V → B) (x : V) (p : B) :=
  ∀ t, t ≠ x → G.Near x t → Apart p (c t)
def CanZero (G : Graph V) (c : V → B) (x : V) := ∀ y, G.E x y → c y ≠ 0
theorem recolor (g : G.Good c) {p : B} (a : At1 p) (e : p = 0 → G.CanZero c x)
    (s : G.Safe c x p) : G.Good (put c x p) := by
  constructor
  · intro u; by_cases h : u = x
    · subst u; simpa
    · rw [away h]; exact g.atom u
  · suffices ∀ u, G.E x u → p ≠ c u by
      intro u v i
      by_cases h : u = x
      · subst u; rw [here,away (ne i).symm]; exact this v i
      by_cases k : v = x
      · subst v; rw [here,away h]; exact (this u (G.sym i)).symm
      rw [away h,away k]; exact g.edge i
    intro u i eq
    have := s u (ne i).symm (.inl i)
    have z : p = 0 := by bits
    exact e z u i (eq.symm.trans z)
  · intro u v n r
    by_cases h : u = x
    · subst u; rw [here,away n.symm]; exact s v n.symm r
    by_cases k : v = x
    · subst v; rw [here,away h]; have := s u h (rev r); bits
    rw [away h,away k]; exact g.near n r
theorem white (g : G.Good c) (h : G.CanZero c x) : G.Good (put c x 0) :=
  recolor g (by bits) (fun _ => h) (fun _ _ _ => by bits)
theorem positive (g : G.Good c) {p : B} (a : Pick p) (s : G.Safe c x p) :
    G.Good (put c x p) := recolor g a.1 (fun h => (a.2 h).elim) s

theorem stable {p : B} (e : ¬ G.E y x) : G.N (put c x p) y = G.N c y := by
  have eq : ∀ u, G.E y u → put c x p u = c u := fun u i => away (by rintro rfl; contradiction)
  have a : Sub (G.N (put c x p) y) (G.N c y) :=
    cover fun u i => by rw [eq u i]; exact mem i
  have b : Sub (G.N c y) (G.N (put c x p) y) :=
    cover fun u i => by rw [← eq u i]; exact mem i
  bits
theorem shrinks {f : V → B} (h : ∀ t, Sub (f t) (c t)) (x : V) :
    Sub (G.N f x) (G.N c x) := cover fun t e => mono (h t) (mem e)
theorem erase (c : V → B) (x t : V) : Sub (put c x 0 t) (c t) := by
  by_cases h : t = x
  · subst t; rw [here]; exact zero _
  rw [away h]; exact refl _

-- Two possible other neighbors on each branch of a spoke.
def Branch (G : Graph V) (c : V → B) (x y : V) (k : B) :=
  Sub (c y) k ∧ ∀ u, G.E y u → u ≠ x → Sub (c u) k
theorem combine {k : B} (h : ∀ y, G.E x y → G.Branch c x y k) {p : B} (a : Apart p k) :
    G.Safe c x p := by
  rintro u n (e|⟨v,e,i⟩)
  · exact sep a (h u e).1
  · exact sep a ((h v e).2 u i n)

theorem branch2 (g : G.Good c) (e : G.E x y)
    (h : c y = 0 ∨ ∃ z, G.E y z ∧ z ≠ x ∧ c z = 0) :
    ∃ k, At2 k ∧ G.Branch c x y k := by
  obtain ⟨u,v,b⟩ := G.deg x y e
  have aa := g.atom y
  have ab := g.atom u
  have ac := g.atom v
  refine ⟨c y ||| c u ||| c v, ?_, by bits, ?_⟩
  · rcases h with z|⟨w,i,j,l⟩
    · bits
    · rcases b w i j with rfl|rfl <;> bits
  · intro t i n
    rcases b t i n with rfl|rfl <;> bits

theorem branchPick (s : G.Spot x)
    (h : ∀ y, G.E x y → ∃ k, At2 k ∧ G.Branch c x y k) :
    ∃ p, Pick p ∧ G.Safe c x p := by
  obtain ⟨u,v,b⟩ := s.1
  have any : ∀ y, ∃ k, At2 k ∧ (G.E x y → G.Branch c x y k) := by
    intro y
    by_cases e : G.E x y
    · obtain ⟨k,a,r⟩ := h y e; exact ⟨k,a,fun _ => r⟩
    exact ⟨0,by bits,fun i => (e i).elim⟩
  obtain ⟨k,a,r⟩ := any u
  obtain ⟨l,d,f⟩ := any v
  obtain ⟨p,m,n⟩ := free (x := k ||| l) (by bits)
  refine ⟨p,m,combine ?_ n⟩
  intro y i
  rcases b y i with eq|eq
  · subst y
    exact ⟨mono (r i).1 (by bits),fun t e j => mono ((r i).2 t e j) (by bits)⟩
  · subst y
    exact ⟨mono (f i).1 (by bits),fun t e j => mono ((f i).2 t e j) (by bits)⟩

def Washes (G : Graph V) (c : V → B) (x y : V) :=
  G.E x y ∧ ∀ u, G.E y u → u ≠ x → c u ≠ 0
open Classical in
noncomputable def wash (G : Graph V) (c : V → B) (x : V) : V → B :=
  fun u => if G.Washes c x u then 0 else c u
theorem less (G : Graph V) (c : V → B) (x t : V) : Sub (G.wash c x t) (c t) := by
  unfold wash; split
  · exact zero _
  · exact refl _
theorem dry (e : ¬G.E x y) : G.wash c x y = c y := by simp [wash,Washes,e]
theorem washed (s : G.Spot x) (g : G.Good c) (h : c x = 0) :
    ∃ p, Pick p ∧ G.Good (put (G.wash c x) x p) := by
  have ok : ∀ u v, G.E u v → v ≠ x → G.Washes c x u → G.wash c x v ≠ 0 := by
    intro u v e n b
    rw [dry (fun i => s.2 b.1 i e)]
    exact b.2 v e n
  have atom : ∀ u, At1 (G.wash c x u) := by
    intro u
    have a := g.atom u
    have b := G.less c x u
    bits
  have step : ∀ u v, u ≠ v → G.Near u v → Apart (G.wash c x u) (G.wash c x v) := by
    intro u v n r
    have a := g.near n r
    have b := G.less c x u
    have f := G.less c x v
    bits
  have branch : ∀ y, G.E x y → ∃ k, At2 k ∧ G.Branch (G.wash c x) x y k := by
    intro y e
    obtain ⟨u,v,b⟩ := G.deg x y e
    have m : G.wash c x y = 0 ∨ G.wash c x u = 0 ∨ G.wash c x v = 0 := by
      by_cases j : G.Washes c x y
      · left; simp [wash,j]
      · right
        apply Classical.byContradiction
        intro q
        apply j
        refine ⟨e,?_⟩
        intro t i n ht
        have eq : G.wash c x t = 0 := by have := G.less c x t; bits
        rcases b t i n with rfl|rfl
        · exact q (.inl eq)
        · exact q (.inr eq)
    have a := atom y
    have r := atom u
    have l := atom v
    refine ⟨G.wash c x y ||| G.wash c x u ||| G.wash c x v, by bits, by bits, ?_⟩
    intro t i n; rcases b t i n with rfl|rfl <;> bits
  obtain ⟨p,m,n⟩ := branchPick s branch
  refine ⟨p,m,?_⟩
  constructor
  · intro u; by_cases q : u = x
    · subst u; rw [here]; exact m.1
    rw [away q]; exact atom u
  · intro u v e
    by_cases q : u = x
    · subst u; rw [here,away (ne e).symm]
      have := n v (ne e).symm (.inl e); bits
    by_cases r : v = x
    · subst v; rw [here,away q]
      have := n u q (.inl (G.sym e)); bits
    rw [away q,away r]
    by_cases a : G.Washes c x u
    · have := ok u v e r a
      rw [show G.wash c x u = 0 by simp [wash,a]]; exact Ne.symm this
    by_cases b : G.Washes c x v
    · have := ok v u (G.sym e) q b
      rw [show G.wash c x v = 0 by simp [wash,b]]; exact this
    simpa [wash,a,b] using g.edge e
  · intro u v i e
    by_cases q : u = x
    · subst u; rw [here,away i.symm]; exact n v i.symm e
    by_cases r : v = x
    · subst v; rw [here,away q]; have := n u q (rev e); bits
    rw [away q,away r]; exact step u v i e

-- An original opposite edge at a white spoke. The neighbors of the
-- opposite spoke contribute only colors already seen at the white one.
theorem direct (s : G.Spot x) (g : G.Good c) (e : G.E x z)
    (h : Sub (G.N c z) (G.N c x)) : ∃ p, Pick p ∧ G.Good (put c x p) := by
  by_cases j : ∃ y, G.E x y ∧ y ≠ z
  · obtain ⟨y,i,q⟩ := j
    obtain ⟨u,v,b⟩ := G.deg x y i
    have a := cap s g
    have l := g.atom u
    have m := g.atom v
    obtain ⟨p,d,k⟩ := free (x := G.N c x ||| c u ||| c v) (by bits)
    refine ⟨p,d,positive g d (combine ?_ k)⟩
    intro t f
    refine ⟨mono (mem f) (by bits),?_⟩
    intro r o n
    by_cases j : t = z
    · subst t; exact mono (mem o) (mono h (by bits))
    have eq := third s e f i j q
    subst t; rcases b r o n with rfl|rfl <;> bits
  · have a := cap s g
    obtain ⟨p,d,k⟩ := free (x := G.N c x) (by bits)
    refine ⟨p,d,positive g d (combine ?_ k)⟩
    intro t f
    have eq : t = z := Classical.byContradiction fun n => j ⟨t,f,n⟩
    subst t
    exact ⟨mem f,fun r o _ => mono (mem o) h⟩

structure Link (G : Graph V) (c : V → B) (x z : V) : Prop where
  edge : G.E x z
  left : ∀ u, G.E x u → u ≠ z → c u = 0
  right : ∀ u, G.E z u → u ≠ x → c u = 0
theorem flip (h : G.Link c x z) : G.Link c z x := ⟨G.sym h.edge,h.right,h.left⟩
theorem linkOf (g : G.Good c) (e : G.E x z) (a : c x ≠ 0) (b : c z ≠ 0)
    (i : At1 (G.N c x)) (j : At1 (G.N c z)) : G.Link c x z := by
  have r : ∀ u v, G.E u v → c v ≠ 0 → At1 (G.N c u) →
      ∀ t, G.E u t → t ≠ v → c t = 0 := by
    intro u v l n d t f k
    have a1 := mem (c := c) l
    have a2 := mem (c := c) f
    have a3 := g.near k (.inr ⟨u,G.sym f,l⟩)
    bits
  exact ⟨e,r x z e b i,r z x (G.sym e) a j⟩
theorem Link.bound (h : G.Link c x z) : Sub (G.N c x) (c z) := by
  apply cover; intro t e
  by_cases q : t = z
  · rw [q]; exact refl _
  rw [h.left t e q]; exact zero _

theorem Link.menu (h : G.Link c x z) (s : G.Spot x) (g : G.Good c) :
    ∃ k, At2 k ∧ ∀ p, Apart p (c z ||| k) → G.Safe c x p := by
  by_cases j : ∃ y, G.E x y ∧ y ≠ z
  · obtain ⟨y,i,q⟩ := j
    obtain ⟨k,b,f⟩ := branch2 g i (.inl (h.left y i q))
    refine ⟨k,b,fun p a => combine ?_ a⟩
    intro t e
    by_cases d : t = z
    · subst t
      exact ⟨by bits,fun u l n => by rw [h.right u l n]; exact zero _⟩
    have eq := third s h.edge e i d q
    subst t
    exact ⟨mono f.1 (by bits),fun u l n => mono (f.2 u l n) (by bits)⟩
  · refine ⟨0,by bits,fun p a => combine ?_ a⟩
    intro t e
    have eq : t = z := Classical.byContradiction fun n => j ⟨t,e,n⟩
    subst t
    exact ⟨by bits,fun u l n => by rw [h.right u l n]; exact zero _⟩

-- If a changed neighbor were reachable, its intermediate vertex
-- would be white or it would be the opposite spoke.
theorem undo (h : G.Link c y w) (a : ¬G.E x y) (b : ¬G.E x w)
    (g : G.Good c) (d : c x = 0) {p f : B}
    (m : G.Safe (put (G.wash c x) x f) y p) : G.Safe c y p := by
  intro u n e
  by_cases i : u = x
  · subst u
    rw [d]; bits
  have k := m u n e
  rw [away i] at k
  by_cases r : G.Washes c x u
  · exfalso
    rcases e with l|⟨v,l,o⟩
    · by_cases t : u = w
      · subst u; exact b r.1
      exact g.edge r.1 (d.trans (h.left u l t).symm)
    · by_cases t : v = w
      · subst v
        have eq := h.right u o n
        exact g.edge r.1 (d.trans eq.symm)
      exact r.2 v (G.sym o) (fun ht => by subst v; exact a (G.sym l)) (h.left v l t)
  simpa [wash,r] using k

end Graph
end Square

import Std

open Lean.Grind Std
namespace TriangleSpindle

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] {t a b c d e f g : R}

def Edge (t x y : R) : Prop := x = 0 ∨ y = 0 ∨ x + y ≤ t

theorem Edge.sum (h : Edge t a b) (ha : a ≤ t) (hb : b ≤ t) :
    a+b ≤ t := by unfold Edge at h; grind

theorem Edge.flip (h : Edge t a b) : Edge t b a := by
  unfold Edge at *; grind

theorem Edge.zero (h : Edge t a b) (ht : 0 ≤ t) (ha : ¬ a ≤ t) :
    b = 0 ∨ b < 0 := by unfold Edge at h; grind

theorem clique (ht : 3*t ≤ 2) (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (ab : Edge t a b) (bc : Edge t b c) (ca : Edge t c a) :
    a+b+c ≤ 1 := by unfold Edge at *; grind


set_option maxHeartbeats 750000 in
theorem spindle (ht : 0 ≤ t) (top : 3*t ≤ 2)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1)
    (he : e ≤ 1) (hf : f ≤ 1) (hg : g ≤ 1)
    (ab : Edge t a b) (ac : Edge t a c) (bc : Edge t b c)
    (bd : Edge t b d) (cd : Edge t c d) (ae : Edge t a e)
    (af : Edge t a f) (ef : Edge t e f) (eg : Edge t e g)
    (fg : Edge t f g) (dg : Edge t d g)
    (big : 2 < a+b+c+d+e+f+g) :
    2*(a+b+c+d+e+f+g) ≤ 7*t ∧
      (7*t ≤ 2*(a+b+c+d+e+f+g) →
        2*a = t ∧ 2*b = t ∧ 2*c = t ∧ 2*d = t ∧
        2*e = t ∧ 2*f = t ∧ 2*g = t) := by
  have l := clique top hb hc hd bc cd bd.flip
  have r := clique top he hf hg ef fg eg.flip
  have l' := clique top ha hb hc ab bc ac.flip
  have r' := clique top ha he hf ae ef af.flip
  have A : a ≤ t := by
    by_cases h : a ≤ t
    · exact h
    have := ab.zero ht h
    have := ac.zero ht h
    have := ae.zero ht h
    have := af.zero ht h
    unfold Edge at dg
    grind
  have B : b ≤ t := by
    by_cases h : b ≤ t
    · exact h
    have := ab.flip.zero ht h
    have := bc.zero ht h
    have := bd.zero ht h
    grind
  have C : c ≤ t := by
    by_cases h : c ≤ t
    · exact h
    have := ac.flip.zero ht h
    have := bc.flip.zero ht h
    have := cd.zero ht h
    grind
  have D : d ≤ t := by
    by_cases h : d ≤ t
    · exact h
    have := bd.flip.zero ht h
    have := cd.flip.zero ht h
    have := dg.zero ht h
    grind
  have E : e ≤ t := by
    by_cases h : e ≤ t
    · exact h
    have := ae.flip.zero ht h
    have := ef.zero ht h
    have := eg.zero ht h
    grind
  have F : f ≤ t := by
    by_cases h : f ≤ t
    · exact h
    have := af.flip.zero ht h
    have := ef.flip.zero ht h
    have := fg.zero ht h
    grind
  have G : g ≤ t := by
    by_cases h : g ≤ t
    · exact h
    have := eg.flip.zero ht h
    have := fg.flip.zero ht h
    have := dg.flip.zero ht h
    grind
  have := bc.sum B C
  have := bd.sum B D
  have := cd.sum C D
  have := ae.sum A E
  have := fg.sum F G
  have := ab.sum A B
  have := ef.sum E F
  have := eg.sum E G
  grind

#print axioms spindle
end TriangleSpindle

namespace TriangleSpindle

variable {R : Type} [CommRing R] [LE R] [LT R] [LawfulOrderLT R]
  [IsLinearOrder R] [OrderedRing R] {t a b c d e f g : R} {Ω : Type}

/-- A continuous observable on the support of its law is either constant at
its mean, or it takes values strictly on both sides of its mean. -/
def Balanced (f : Ω → R) (m : R) : Prop :=
  (∀ x, f x = m) ∨ ((∃ x, f x < m) ∧ (∃ x, m < f x))

theorem Balanced.bound [Nonempty Ω] {f : Ω → R} (h : Balanced f a)
    (u : ∀ x, f x ≤ b) : a ≤ b ∧ (b ≤ a → ∀ x, f x = b) := by
  rcases h with h|⟨_,⟨x,hx⟩⟩
  · obtain ⟨x⟩ := ‹Nonempty Ω›
    have h₁ := h x
    have h₂ := u x
    constructor
    · grind
    · intro _ y; rw [h y]; grind
  · have := u x
    grind

theorem Balanced.upper [Nonempty Ω] {f : Ω → R} (h : Balanced f a)
    (u : ∀ x, f x ≤ b) : a ≤ b := (h.bound u).1

theorem Balanced.unique [Nonempty Ω] {f : Ω → R} (h : Balanced f a)
    (u : ∀ x, f x = b) : a = b := by
  rcases h with h|⟨⟨x,hx⟩,⟨y,hy⟩⟩
  · obtain ⟨x⟩ := ‹Nonempty Ω›
    rw [← h x, u x]
  · rw [u x] at hx; rw [u y] at hy; grind

structure Trial (R : Type) where
  a : R
  b : R
  n : R
  m : R
  q : R
  s : R

def Trial.OK (x : Trial R) (t : R) : Prop :=
  5*t = 3 ∧ x.n ≤ x.a ∧ 5*x.q ≥ 2 ∧
  Edge (1 - x.q) x.a x.b ∧ Edge (1 - x.q) x.n x.m ∧
  ∃ c d e f g, x.s = x.a+x.b+c+d+e+f+g ∧ x.a ≤ 1 ∧ x.b ≤ 1 ∧
  c ≤ 1 ∧ d ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1 ∧ g ≤ 1 ∧
  Edge t x.a c ∧ Edge t x.b c ∧ Edge t x.b d ∧ Edge t c d ∧
  Edge t x.a e ∧ Edge t x.a f ∧ Edge t e f ∧ Edge t e g ∧ Edge t f g ∧
  Edge t d g

theorem Trial.law {x : Trial R} (h : x.OK t) :
    10*x.s ≤ 21 ∧ (21 ≤ 10*x.s → 5*x.q = 2 ∧
      (x.a ≤ x.n → 10*x.m ≤ 3)) := by
  obtain ⟨ht, hn, hq, ab, nm, c,d,e,f,g, hs, A,B,C,D,E,F,G,
      ac,bc,bd,cd,ae,af,ef,eg,fg,dg⟩ := h
  by_cases big : 2 < x.s
  · rw [hs] at big
    have ab' : Edge t x.a x.b := by unfold Edge at ab ⊢; grind
    have := spindle (by grind : 0 ≤ t) (by grind) A B C D E F G
      ab' ac bc bd cd ae af ef eg fg dg big
    unfold Edge at ab nm
    grind
  · grind


/-- M,Q are expectations at the current node. N is the next Q and
L is the expected sum of the three slacks. -/
def Step (t M Q N L : R) : Prop :=
  ∃ (Ω : Type) (_ : Nonempty Ω) (x : Ω → Trial R) (r : R),
    (∀ w, (x w).OK t) ∧ r ≤ L ∧
    Balanced (fun w => 10 * (x w).s) (70*M) ∧
    Balanced (fun w => 5 * (x w).q) (5*N) ∧
    Balanced (fun w => 10 * (x w).m) (10*Q) ∧
    Balanced (fun w => (x w).n - (x w).a) (-r)

theorem step {M Q N L : R} (h : Step t M Q N L) :
    10*M ≤ 3 ∧ (3 ≤ 10*M → 5*N = 2 ∧ (L ≤ 0 → 10*Q ≤ 3)) := by
  obtain ⟨Ω, ne, x, r, hx, hr, hs, hq, hm, hn⟩ := h
  have law := fun w => Trial.law (hx w)
  obtain ⟨bound, sharp⟩ := hs.bound (fun w => (law w).1)
  constructor
  · grind
  intro hM
  have sharp' := sharp (by grind)
  have eq := fun w => (law w).2 (by rw [sharp' w]; grind)
  refine ⟨hq.unique (fun w => (eq w).1), ?_⟩
  intro hL
  have hzero := hn.bound (b := 0) (fun w => by
    have : (x w).n ≤ (x w).a := (hx w).2.1
    grind)
  exact hm.upper fun w => (eq w).2 (by have := hzero.2 (by grind) w; grind)

def Stage (t a b c d e f : R) : Prop := ∃ x y z L,
  a+y+z ≥ 1 ∧ b+x+z ≥ 1 ∧ c+x+y ≥ 1 ∧
  L = a+b+c+2*(x+y+z)-3 ∧ Step t x a d L ∧ Step t y b e L ∧ Step t z c f L

theorem first (h : Stage t a b c d e f) (bad : 5*a ≤ 2) :
    5*e = 2 ∧ 5*f = 2 := by
  obtain ⟨x,y,z,L,u,_,_,_,_,Y,Z⟩ := h
  have := step Y
  have := step Z
  grind

theorem second (h : Stage t a b c d e f) (B : 5*b = 2) (C : 5*c = 2) :
    5*d = 2 ∧ 5*e = 2 ∧ 5*f = 2 := by
  obtain ⟨x,y,z,L,_,v,w,_,X,Y,Z⟩ := h
  have := step X
  have := step Y
  have := step Z
  grind

theorem last (h : Stage t a b c d e f) (A : 5*a = 2) (B : 5*b = 2) (C : 5*c = 2) :
    False := by
  obtain ⟨x,y,z,L,u,v,w,r,X,Y,Z⟩ := h
  have := step X
  have := step Y
  have := step Z
  grind

theorem noPath {h i j k l : R} (h₀ : Stage t a b c d e f)
    (h₁ : Stage t d e f g h i) (h₂ : Stage t g h i j k l) (bad : 5*a ≤ 2) :
    False := by
  obtain ⟨E, F⟩ := first h₀ bad
  obtain ⟨G,H,I⟩ := second h₁ E F
  exact last h₂ G H I

#print axioms noPath
end TriangleSpindle

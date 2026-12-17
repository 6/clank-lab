import Main
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
namespace Cage.Interval
variable {K : Type} [Field K]

def ev (a b : K) : List Int → K
  | [] => 0
  | c :: p => (c : K) * a^p.length + b * ev a b p

def pair (l r : Int) (p q : List Int) :=
  (p.zip q).map fun (x,y) => l*x+r*y

theorem pair_len (l r : Int) (p q : List Int) (e : p.length = q.length) :
    (pair l r p q).length = p.length := by simp [pair,e]

theorem ev_pair (a b : K) (l r : Int) (p q : List Int) (e : p.length = q.length) :
    ev a b (pair l r p q) = (l : K)*ev a b p + (r : K)*ev a b q := by
  induction p generalizing q with
  | nil => cases q <;> simp_all [pair,ev] <;> grind
  | cons c p ih =>
    cases q with
    | nil => simp at e
    | cons d q =>
      simp at e
      change ev a b ((l*c+r*d) :: pair l r p q) = _
      simp only [ev,pair_len l r p q e,ih q e,e]
      grind

theorem ev_push (a b : K) (p : List Int) : ev a b (p ++ [0]) = a * ev a b p := by
  induction p with
  | nil => simp [ev]; grind
  | cons c p ih =>
    simp only [List.cons_append,ev,ih,List.length_append]
    simp only [List.length_cons,List.length_nil,Semiring.pow_succ]
    grind

def line (l r : Int) (p : List Int) := pair l r (p ++ [0]) (0::p)

theorem line_len (l r : Int) (p : List Int) : (line l r p).length = p.length + 1 :=
  by simp [line,pair]

theorem ev_line (a b : K) (l r : Int) (p : List Int) :
    ev a b (line l r p) = ((l : K)*a + (r : K)*b)*ev a b p := by
  rw [line,ev_pair _ _ _ _ _ _ (by simp),ev_push]
  simp only [ev]
  grind

-- Return homogeneous numerator and common denominator, padded to
-- degree p.length even for a zero leading coefficient.
def transform (l r : Int) : List Int → List Int × List Int
  | [] => ([0],[1])
  | c :: p =>
    let (u,v) := transform l r p
    let d := line 132 132 v
    (pair 1 c (line l r u) d, d)

theorem balanced (l r : Int) (p : List Int) :
    (transform l r p).1.length = (transform l r p).2.length := by
  induction p with
  | nil => rfl
  | cons c p ih =>
    simp only [transform]
    rw [pair_len _ _ _ _ (by simp only [line_len, ih]),line_len,line_len,ih]

def horner (x : K) : List Int → K
  | [] => 0
  | c :: p => (c : K) + x*horner x p

theorem evaluate (x a b : K) (l r : Int)
    (eq : (l : K)*a + (r : K)*b = x*(132*a+132*b)) (p : List Int) :
    ev a b (transform l r p).1 = horner x p * ev a b (transform l r p).2 := by
  induction p with
  | nil => simp [transform,ev,horner]; grind
  | cons c p ih =>
    simp only [transform,horner]
    rw [ev_pair _ _ _ _ _ _ (by simp only [line_len, balanced]),ev_line,ev_line,ih,eq]
    grind

variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

def ok (p : List Int) := p.all fun c => decide (0 ≤ c)

theorem power (a : K) (ha : 0 ≤ a) (k : Nat) : 0 ≤ a^k := by
  induction k with
  | zero => rw [Semiring.pow_zero]; grind
  | succ k ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_nonneg ih ha

theorem positive_power (a : K) (ha : 0 < a) (k : Nat) : 0 < a^k := by
  induction k with
  | zero => rw [Semiring.pow_zero]; grind
  | succ k ih => rw [Semiring.pow_succ]; exact OrderedRing.mul_pos ih ha

theorem nonnegative {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) (p : List Int)
    (hp : ok p = true) : 0 ≤ ev a b p := by
  induction p with
  | nil => simp [ev]
  | cons c p ih =>
    simp [ok] at hp
    have h : 0 ≤ (c : K) := OrderedRing.nonneg_intCast_of_nonneg c hp.1
    have i := OrderedRing.mul_nonneg h (power a ha p.length)
    have j := OrderedRing.mul_nonneg hb (ih (by simpa [ok] using hp.2))
    rw [ev]; grind

theorem positive_right {a b : K} (ha : 0 ≤ a) (hb : 0 < b) (p : List Int)
    (hp : ok p = true) (hl : 0 < p.getLast?.getD 0) : 0 < ev a b p := by
  induction p with
  | nil => simp at hl
  | cons c p ih =>
    cases p with
    | nil => simp at hl; have := OrderedRing.pos_intCast_of_pos (R := K) c hl; simp [ev]; grind
    | cons d q =>
      simp [ok] at hp
      rw [List.getLast?_cons_cons] at hl
      have h : 0 ≤ (c : K) := OrderedRing.nonneg_intCast_of_nonneg c hp.1
      have i := OrderedRing.mul_nonneg h (power a ha (d::q).length)
      have j := OrderedRing.mul_pos hb (ih (by simpa [ok] using hp.2) hl)
      rw [ev]; grind

theorem positive_left {a b : K} (ha : 0 < a) (hb : 0 ≤ b) (p : List Int)
    (hp : ok p = true) (hl : 0 < p.head?.getD 0) : 0 < ev a b p := by
  cases p with
  | nil => simp at hl
  | cons c p =>
    simp [ok] at hp
    simp at hl
    have h : 0 < (c : K) := OrderedRing.pos_intCast_of_pos c hl
    have i := OrderedRing.mul_pos h (positive_power a ha p.length)
    have j := OrderedRing.mul_nonneg hb (nonnegative (a := a) (by grind) hb p (by simpa [ok] using hp.2))
    rw [ev]; grind

theorem denominator {a b : K} (h : 0 < 132*a+132*b) (l r : Int) (p : List Int) :
    0 < ev a b (transform l r p).2 := by
  induction p with
  | nil => simp [transform,ev]; grind
  | cons c p ih =>
    simp only [transform,ev_line]
    have := OrderedRing.mul_pos h ih; grind

def cert (l r : Int) (p : List Int) := ok (transform l r p).1

def strict (l r : Int) (p : List Int) : Bool :=
  let s := (transform l r p).1
  ok s && decide (0 < s.getLast?.getD 0) &&
    (decide (l = 0) || decide (0 < s.head?.getD 0))

structure Piece (x : K) (l r : Int) : Prop where
  pos : 0 < x
  left : (l : K) ≤ 132*x
  right : 132*x ≤ (r : K)
  width : (l : K) < (r : K)

theorem sign {l r : Int} {x : K} (h : Piece x l r) (p : List Int)
    (c : cert l r p = true) : 0 ≤ horner x p := by
  let a := (r : K)-132*x
  let b := 132*x-(l : K)
  obtain ⟨hx,hl,hr,hw⟩ := h
  have e := evaluate x a b l r (by unfold a b; grind) p
  have pos := denominator (a:=a) (b:=b) (by unfold a b; grind) l r p
  have nn := nonnegative (a:=a) (b:=b) (by unfold a; grind) (by unfold b; grind)
    (transform l r p).1 c
  by_cases hc : 0 ≤ horner x p
  · exact hc
  · have := OrderedRing.mul_pos (show 0 < -horner x p by grind) pos
    grind

theorem strict_sign {l r : Int} {x : K} (h : Piece x l r) (p : List Int)
    (c : strict l r p = true) : 0 < horner x p := by
  simp only [strict,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at c
  have nn := sign h p c.1.1
  let a := (r : K)-132*x
  let b := 132*x-(l : K)
  obtain ⟨hx,hl,hr,hw⟩ := h
  have e := evaluate x a b l r (by unfold a b; grind) p
  have pos : 0 < ev a b (transform l r p).1 := by
    by_cases hb : 0 < b
    · exact positive_right (by unfold a; grind) hb _ c.1.1 c.1.2
    · apply positive_left _ _ _ c.1.1
      · rcases c.2 with h|h
        · subst l; unfold b at hb; grind
        · exact h
      · unfold a; unfold b at hb; grind
      · unfold b; grind
  by_cases hz : horner x p = 0
  · rw [hz] at e; grind
  · grind

end Cage.Interval

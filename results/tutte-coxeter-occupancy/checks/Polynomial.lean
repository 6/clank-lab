import Signs
import Transport
open Std Lean.Grind
attribute [local instance] Semiring.natCast Ring.intCast
namespace Cage.Interval
variable {K : Type} [Field K]

def add : List Int → List Int → List Int
  | [], q => q
  | p, [] => p
  | a::p, b::q => (a+b)::add p q

def times (c : Int) (p : List Int) := p.map (c * ·)
def mul : List Int → List Int → List Int
  | [], _ => []
  | a::p, q => add (times a q) (0::mul p q)

theorem add_eval (x : K) (p q : List Int) :
    horner x (add p q) = horner x p + horner x q := by
  induction p generalizing q with
  | nil => simp [add,horner]; grind
  | cons c p ih => cases q <;> simp [add,horner,ih] <;> grind

theorem times_eval (x : K) (c : Int) (p : List Int) :
    horner x (times c p) = (c : K)*horner x p := by
  induction p with
  | nil => simp [times,horner]; grind
  | cons d p ih =>
    change horner x ((c*d)::times c p) = _
    simp only [horner,ih]; grind

theorem mul_eval (x : K) (p q : List Int) :
    horner x (mul p q) = horner x p * horner x q := by
  induction p with
  | nil => simp [mul,horner]; grind
  | cons c p ih =>
    rw [mul,add_eval,times_eval]
    simp only [horner,ih]; grind

def zPoly := tc.map Int.ofNat
def mPoly := tc.zipIdx.map fun (c,k) => Int.ofNat (k*c)

theorem z_eq (x : K) : horner x zPoly = Transport.cageZ x := by
  simp [zPoly,Transport.cageZ,tc,List.zipIdx,horner,Semiring.pow_succ]
  grind

theorem m_eq (x : K) : horner x mPoly = Transport.cageM x := by
  simp [mPoly,Transport.cageM,tc,List.zipIdx,horner,Semiring.pow_succ]
  grind

def proportional (a b : List Int) : Bool :=
  times 30 (mul zPoly a) == mul mPoly b

theorem ratio (x : K) (a b : List Int) (h : proportional a b = true) :
    30*Transport.cageZ x*horner x a = horner x b*Transport.cageM x := by
  have e := congrArg (horner x) (eq_of_beq h)
  rw [times_eval,mul_eval,mul_eval,z_eq,m_eq] at e
  grind

def debit (g : List Int) := mul [0,0,16,16,4] g
def payment (g s d : List Int) (i j : Int) :=
  add (mul [0,i] s) (add (mul [0,j,j] d) (mul [-3,-6,-3] (debit g)))

theorem pay_eval (x : K) (g s d : List Int) (i j : Int) :
    horner x (payment g s d i j) =
      (i : K)*x*horner x s + (j : K)*x*(1+x)*horner x d -
      3*horner x g*(4*(2*x+x^2)^2)*(1+x)^2 := by
  simp only [payment,debit,add_eval,mul_eval,horner]
  grind

structure Scalars where
  a : List Int
  b : List Int
  g : List Int
  s : List Int
  d : List Int

def tests (l r : Int) (p : Scalars) : Bool :=
  proportional p.a p.b && strict l r p.b && cert l r p.g &&
  cert l r p.s && cert l r p.d && cert l r (payment p.g p.s p.d 3 0) &&
  cert l r (payment p.g p.s p.d 1 1) && cert l r (payment p.g p.s p.d 0 2)

variable [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

theorem pay {l r : Int} {x : K} (h : Piece x l r) (p : Scalars) (i j : Int)
    (check : cert l r (payment p.g p.s p.d i j) = true)
    (u v : K) (hu : (1+x)^2*u = x) (hv : (1+x)*v = x) :
    3*horner x p.g*(4*(2*x+x^2)^2) ≤
      (i : K)*u*horner x p.s + (j : K)*v*horner x p.d := by
  have e := sign h _ check
  rw [pay_eval] at e
  have hx := h.pos
  have pos := positive_power (1+x) (by grind) 2
  have m : 0 ≤ (1+x)^2 * ((i : K)*u*horner x p.s + (j : K)*v*horner x p.d -
      3*horner x p.g*(4*(2*x+x^2)^2)) := by
    have a := congrArg (fun w => (i : K)*w*horner x p.s) hu
    have b := congrArg (fun w => (j : K)*(1+x)*w*horner x p.d) hv
    grind
  by_cases z : 3*horner x p.g*(4*(2*x+x^2)^2) ≤
      (i : K)*u*horner x p.s + (j : K)*v*horner x p.d
  · exact z
  · have := OrderedRing.mul_neg_of_pos_of_neg pos
      (show (i : K)*u*horner x p.s + (j : K)*v*horner x p.d -
        3*horner x p.g*(4*(2*x+x^2)^2) < 0 by grind)
    grind

def correct (x : K) (p : Scalars) : Prop :=
  30*Transport.cageZ x*horner x p.a = horner x p.b*Transport.cageM x ∧
  0 < horner x p.b ∧ 0 ≤ horner x p.g ∧ 0 ≤ horner x p.s ∧ 0 ≤ horner x p.d ∧
  ∀ u v : K, (1+x)^2*u = x → (1+x)*v = x →
    let cost := 3*horner x p.g*(4*(2*x+x^2)^2)
    cost ≤ 3*u*horner x p.s ∧ cost ≤ u*horner x p.s + v*horner x p.d ∧
      cost ≤ 2*v*horner x p.d

theorem sound {l r : Int} {x : K} (h : Piece x l r) (p : Scalars)
    (check : tests l r p = true) : correct x p := by
  simp only [tests,Bool.and_eq_true] at check
  obtain ⟨⟨⟨⟨⟨⟨⟨hc,hb⟩,hg⟩,hs⟩,hd⟩,hi⟩,hj⟩,hk⟩ := check
  refine ⟨ratio x _ _ hc,strict_sign h _ hb,sign h _ hg,sign h _ hs,sign h _ hd,?_⟩
  intro u v hu hv
  have i := pay h p 3 0 hi u v hu hv
  have j := pay h p 1 1 hj u v hu hv
  have k := pay h p 0 2 hk u v hu hv
  grind

theorem cover (x : K) (hx : 0 < x) (hx' : x ≤ 1) :
    Piece x 0 11 ∨ Piece x 11 12 ∨ Piece x 12 132 := by
  by_cases p : 132*x ≤ 11
  · left; constructor <;> grind
  · right
    by_cases q : 132*x ≤ 12
    · left; constructor <;> grind
    · right; constructor <;> grind
end Cage.Interval

namespace Cage.Interval
variable {K : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]

theorem z_positive {x : K} (hx : 0 < x) : 0 < Transport.cageZ x := by
  rw [← z_eq]
  have aux : ∀ p : List Int, ok p = true → 0 ≤ horner x p := by
    intro p
    induction p with
    | nil => simp [horner]
    | cons c p ih =>
      intro hp
      simp [ok] at hp
      have := OrderedRing.nonneg_intCast_of_nonneg (R := K) c hp.1
      have := OrderedRing.mul_nonneg (show 0 ≤ x by grind) (ih (by simpa [ok] using hp.2))
      rw [horner]
      grind
  have head : zPoly = 1 :: zPoly.tail := rfl
  rw [head,horner]
  have := OrderedRing.mul_nonneg (show 0 ≤ x by grind) (aux zPoly.tail (by decide +kernel))
  grind

theorem scaled {x b t : K} (hx : 0 < x) (hb : 0 < b)
    (e : 10*Transport.cageZ x*t = b) : 0 < t := by
  have := z_positive hx
  by_cases h : 0 < t
  · exact h
  · have := OrderedRing.mul_nonneg (show 0 ≤ 10*Transport.cageZ x by grind)
      (show 0 ≤ -t by grind)
    grind

theorem contacts (a b c : Nat) (degrees : a+2*b+3*c = 24) (openRoot : 0 < a+b) :
    3 ≤ a ∨ (1 ≤ a ∧ 1 ≤ b) ∨ 2 ≤ b := by omega

end Cage.Interval

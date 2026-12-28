-- The finite list of type counts, by exact arithmetic in the kernel.
import Mathlib.Tactic.ClearExcept

namespace SubcubicPacking.Rows
set_option autoImplicit false
set_option linter.all false

/-- `[e,t,l,x,z,A,B,C]` for the eighty possible type counts. -/
def rows : List (List Nat) := [
  [6,0,0,0,5,3,6,0],
  [6,0,0,0,5,4,4,1],
  [6,0,0,0,6,3,6,1],
  [6,0,0,3,2,0,3,0],
  [6,0,0,3,2,2,2,0],
  [6,0,0,6,0,0,0,0],
  [6,0,2,1,2,0,3,0],
  [6,0,2,1,2,2,2,0],
  [6,0,2,4,0,0,0,0],
  [6,0,4,2,0,0,0,0],
  [6,0,6,0,0,0,0,0],
  [6,1,1,1,2,1,2,0],
  [6,1,1,1,2,3,1,0],
  [6,1,1,1,3,0,4,0],
  [6,1,1,1,3,3,1,1],
  [6,2,0,1,2,0,2,0],
  [6,2,0,1,2,2,1,0],
  [6,2,0,1,2,4,0,0],
  [6,2,0,1,3,1,3,0],
  [6,2,0,1,3,2,1,1],
  [6,2,0,1,3,4,0,1],
  [8,0,0,2,6,3,6,1],
  [8,0,0,8,0,0,0,0],
  [8,0,2,0,6,3,6,1],
  [8,0,2,3,3,1,4,0],
  [8,0,2,6,0,0,0,0],
  [8,0,4,4,0,0,0,0],
  [8,0,6,2,0,0,0,0],
  [8,0,8,0,0,0,0,0],
  [8,1,1,0,6,4,5,1],
  [8,1,1,3,3,0,4,0],
  [8,1,1,3,3,2,3,0],
  [8,1,1,3,3,3,1,1],
  [8,1,3,1,3,0,4,0],
  [8,1,3,1,3,3,1,1],
  [8,1,3,4,1,0,1,0],
  [8,2,0,0,6,3,5,1],
  [8,2,0,0,6,5,4,1],
  [8,2,0,0,6,6,2,2],
  [8,2,0,3,3,1,3,0],
  [8,2,0,3,3,2,1,1],
  [8,2,0,3,3,4,0,1],
  [8,2,2,1,3,1,3,0],
  [8,2,2,1,3,2,1,1],
  [8,2,2,1,3,4,0,1],
  [8,2,2,4,1,1,0,0],
  [8,3,1,1,3,0,3,0],
  [8,3,1,1,3,2,2,0],
  [8,3,1,1,3,3,0,1],
  [8,3,1,1,4,2,2,1],
  [8,3,1,4,1,0,0,0],
  [8,4,0,1,3,1,2,0],
  [8,4,0,1,3,2,0,1],
  [8,4,0,1,3,3,1,0],
  [8,4,0,1,4,3,1,1],
  [10,1,3,6,1,0,1,0],
  [10,1,5,4,1,0,1,0],
  [10,2,2,3,4,0,5,0],
  [10,2,2,3,4,3,2,1],
  [10,2,2,6,1,1,0,0],
  [10,2,4,4,1,1,0,0],
  [10,3,1,0,7,3,6,1],
  [10,3,1,0,7,6,3,2],
  [10,3,1,3,4,1,4,0],
  [10,3,1,3,4,2,2,1],
  [10,3,1,3,4,4,1,1],
  [10,3,1,6,1,0,0,0],
  [10,3,3,1,4,2,2,1],
  [10,3,3,4,1,0,0,0],
  [10,4,0,0,7,4,5,1],
  [10,4,0,0,7,7,2,2],
  [10,4,0,3,4,3,1,1],
  [10,4,2,1,4,0,4,0],
  [10,4,2,1,4,3,1,1],
  [12,4,2,6,2,0,1,0],
  [12,5,1,3,5,3,2,1],
  [12,6,0,0,8,3,6,1],
  [12,6,0,0,8,6,3,2],
  [12,6,0,3,5,2,2,1],
  [12,6,0,6,2,0,0,0]]

def up (n : Nat) (p : Nat → Bool) : Bool := Nat.rec true (fun k b => p k && b) n
theorem up_of {n : Nat} {p : Nat → Bool} (h : up n p = true) (k : Nat) (hk : k < n) : p k = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    have h' : (p n && up n p) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with q|q
    · exact ih h'.2 q
    · exact q ▸ h'.1

local infixl:65 " +' " => Nat.add
local infixl:65 " -' " => Nat.sub
local infixl:70 " *' " => Nat.mul
local infixl:70 " %' " => Nat.mod
local infixl:70 " /' " => Nat.div

/-- `true` when the lossy case is impossible for these numbers. -/
def lossyAt (e t l x z r m q d : Nat) : Bool :=
  Nat.blt d (e+'2*'m+'q+'2*'r) || Nat.blt (2*'(e+'t+'l+'x+'z+'2*'r)+'8) (5*'d) || Nat.beq (d%'2) 1 ||
  (Nat.beq (r+'m+'q) 0 && Nat.beq d e) ||
  !(Nat.beq ((2*'e+'t+'l+'x+'2*'r+'3*'z)%'3) ((2*'m)%'3)) ||
  ((Nat.beq d (e+'2*'m+'2*'r) || Nat.beq d e) && Nat.beq ((t+'l)%'2) 1) ||
  (Nat.beq d (e+'q) && Nat.beq q 1) ||
  Nat.blt (29*'e+'6*'r+'56*'m) (22*'t+'29*'l+'23*'x+'27*'z) || Nat.blt (10*'e+'2*'r+'7*'m) (11*'t+'10*'l+'8*'x) ||
  Nat.blt (3*'e+'6*'m) (2*'t+'2*'l+'3*'x+'3*'z) || Nat.blt (38*'e+'18*'r+'65*'m) (37*'t+'36*'l+'26*'x+'28*'z)

def lossyE (e : Nat) : Bool :=
  up 2 fun r => up 2 fun m => up 9 fun t => up 9 fun l => Nat.blt e (t+'l) || up 9 fun x =>
    Nat.blt (2*'(29*'e+'6*'r+'56*'m)+'27*'(8+'2*'(e+'t+'l+'x+'2*'r))) (27*'(5*'(e+'2*'m+'2*'r))+'2*'(22*'t+'29*'l+'23*'x)) || up 9 fun z =>
    Nat.blt (29*'e+'6*'r+'56*'m) (22*'t+'29*'l+'23*'x+'27*'z) || Nat.blt (e+'t+'l+'x+'z+'2*'r) 9 ||
    Nat.blt (2*'(e+'t+'l+'x+'z+'2*'r)+'8) (5*'(e+'2*'m+'2*'r)) ||
    up 2 fun q => up 14 fun d => lossyAt e t l x z r m q d

def exactAt (e t l x z A B C : Nat) : Bool :=
  Nat.blt (e+'t+'l+'x+'z) 9 || Nat.blt (2*'(e+'t+'l+'x+'z)+'8) (5*'e) ||
  !(Nat.beq (3*'z) (t+'A+'2*'B+'3*'C)) ||
  !(Nat.beq ((2*'e+'t+'l+'x)%'3) 0) ||
  Nat.blt (9*'e) (9*'t+'9*'l+'7*'x+'A+'6*'B+'15*'C) || Nat.blt (6*'e) (6*'t+'6*'l+'5*'x+'4*'A+'4*'B) || Nat.blt (t+'2*'A) (6*'C) ||
  Nat.blt (6*'e) (9*'t+'6*'l+'2*'x+'2*'A+'2*'B) || Nat.blt (3*'e) (3*'t+'2*'l+'3*'x+'2*'A+'2*'B) || Nat.blt (e+'A) (t+'x+'B+'3*'C) ||
  Nat.blt (e+'x+'A) (2*'t+'l+'3*'C) || Nat.blt e (t+'x+'B) || Nat.blt z (3*'C) ||
  Nat.blt (12*'e) (15*'t+'12*'l+'8*'x+'4*'A+'6*'B+'6*'C) || Nat.blt (x+'A) (3*'C) || rows.contains [e,t,l,x,z,A,B,C]

def exactE (e : Nat) : Bool :=
  Nat.beq (e%'2) 1 || up 9 fun t => up 9 fun l => Nat.blt e (t+'l) || Nat.beq ((t+'l)%'2) 1 || up 9 fun x =>
    Nat.blt (6*'e) (6*'t+'6*'l+'5*'x) || Nat.blt e (t+'x) || up 10 fun A => Nat.blt (6*'e) (6*'t+'6*'l+'5*'x+'4*'A) || up 9 fun B =>
    Nat.blt (6*'e) (6*'t+'6*'l+'5*'x+'4*'A+'4*'B) || Nat.blt (2*'e) (t+'2*'l+'2*'x+'2*'A+'B) || !(Nat.beq ((2*'e-'(t+'2*'l+'2*'x+'2*'A+'B))%'3) 0) || up 4 fun C =>
      !(Nat.beq ((t+'A+'2*'B+'3*'C)%'3) 0) || exactAt e t l x ((t+'A+'2*'B+'3*'C)/'3) A B C

theorem Nat.mod_eq' (a b : Nat) : Nat.mod a b = a % b := rfl
theorem Nat.div_eq' (a b : Nat) : Nat.div a b = a / b := rfl

theorem lossyAll : up 14 lossyE = true := by decide +kernel
theorem exactAll : up 14 exactE = true := by decide +kernel

theorem lossy {e t l x z r m q d : Nat} (he : e < 14) (ht : t < 9) (hl : l < 9) (hx : x < 9) (hz : z < 9)
    (hr : r < 2) (hm : m < 2) (hq : q < 2) (hd : d < 14) (tl : t+l ≤ e) (n9 : 9 ≤ e+t+l+x+z+2*r)
    (c0 : e+2*m+q+2*r ≤ d) (c1 : 5*d ≤ 2*(e+t+l+x+z+2*r)+8) (c2 : d%2 = 0)
    (c3 : (2*e+t+l+x+2*r+3*z)%3 = (2*m)%3) (c4 : d = e+2*m+2*r ∨ d = e → (t+l)%2 = 0) (c5 : ¬ (d = e+q ∧ q = 1))
    (k1 : 22*t+29*l+23*x+27*z ≤ 29*e+6*r+56*m) (k2 : 11*t+10*l+8*x ≤ 10*e+2*r+7*m)
    (k3 : 2*t+2*l+3*x+3*z ≤ 3*e+6*m) (k4 : 37*t+36*l+26*x+28*z ≤ 38*e+18*r+65*m) : r = 0 ∧ m = 0 ∧ q = 0 ∧ d = e := by
  have a := up_of (up_of (up_of (up_of (up_of lossyAll e he) r hr) m hm) t ht) l hl
  simp only [Bool.or_eq_true,Nat.blt_eq,Nat.add_eq,Nat.mul_eq] at a
  have a' := up_of (a.resolve_left (by clear * - tl; omega)) x hx
  simp only [Bool.or_eq_true,Nat.blt_eq,Nat.add_eq,Nat.mul_eq] at a'
  have b := up_of (a'.resolve_left (by clear * - k1 c0 c1; omega)) z hz
  simp only [Bool.or_eq_true,Nat.blt_eq,Nat.add_eq,Nat.mul_eq] at b
  have c := up_of (up_of (b.resolve_left (by clear * - k1 n9 c0 c1; omega)) q hq) d hd
  simp only [lossyAt,Bool.or_eq_true,Bool.and_eq_true,Nat.blt_eq,Nat.beq_eq,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,Nat.mod_eq',Nat.div_eq',Bool.not_eq_true',
    ← Bool.not_eq_true,beq_iff_eq] at c
  rcases c with (((((((((c|c)|c)|c)|c)|c)|c)|c)|c)|c)|c
  all_goals clear a a' b
  · clear * - c c0; omega
  · clear * - c c1; omega
  · clear * - c c2; omega
  · clear * - c; omega
  · exact (c c3).elim
  · have := c4 c.1; clear * - this c; omega
  · exact (c5 c).elim
  · clear * - c k1; omega
  · clear * - c k2; omega
  · clear * - c k3; omega
  · clear * - c k4; omega

theorem exact {e t l x z A B C : Nat} (he : e < 14) (ht : t < 9) (hl : l < 9) (hx : x < 9)
    (hA : A < 10) (hB : B < 9) (hC : C < 4) (e2 : e%2 = 0) (tl : t+l ≤ e) (tl2 : (t+l)%2 = 0) (n9 : 9 ≤ e+t+l+x+z)
    (c1 : 5*e ≤ 2*(e+t+l+x+z)+8) (c3 : (2*e+t+l+x)%3 = 0)
    (sl : t+2*l+2*x+2*A+B ≤ 2*e) (s3 : (2*e-(t+2*l+2*x+2*A+B))%3 = 0) (zz : 3*z = t+A+2*B+3*C)
    (k1 : 9*t+9*l+7*x+A+6*B+15*C ≤ 9*e) (k2 : 6*t+6*l+5*x+4*A+4*B ≤ 6*e) (k3 : 6*C ≤ t+2*A)
    (k4 : 9*t+6*l+2*x+2*A+2*B ≤ 6*e) (k5 : 3*t+2*l+3*x+2*A+2*B ≤ 3*e) (k6 : t+x+B+3*C ≤ e+A)
    (k7 : 2*t+l+3*C ≤ e+x+A) (k8 : t+x+B ≤ e) (k9 : 3*C ≤ z) (k10 : 15*t+12*l+8*x+4*A+6*B+6*C ≤ 12*e)
    (k11 : 3*C ≤ x+A) : [e,t,l,x,z,A,B,C] ∈ rows := by
  have a := up_of exactAll e he
  simp only [exactE,Bool.or_eq_true,Nat.beq_eq,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,Nat.mod_eq',Nat.div_eq'] at a
  have b := up_of (up_of (a.resolve_left (by clear * - e2; omega)) t ht) l hl
  simp only [Bool.or_eq_true,Nat.blt_eq,Nat.beq_eq,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,Nat.mod_eq',Nat.div_eq'] at b
  have b' := up_of (b.resolve_left (by clear * - tl tl2; omega)) x hx
  simp only [Bool.or_eq_true,Nat.blt_eq,Nat.beq_eq,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,Nat.mod_eq',Nat.div_eq'] at b'
  have b2 := up_of (b'.resolve_left (by clear * - k2 k8; omega)) A hA
  simp only [Bool.or_eq_true,Nat.blt_eq,Nat.beq_eq,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,Nat.mod_eq',Nat.div_eq'] at b2
  have c := up_of (b2.resolve_left (by clear * - k2; omega)) B hB
  simp only [Bool.or_eq_true,Nat.blt_eq,Nat.beq_eq,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,Nat.mod_eq',Nat.div_eq',Bool.not_eq_true',← Bool.not_eq_true] at c
  have f := up_of (c.resolve_left (by clear * - k2 sl s3; omega)) C hC
  simp only [Bool.or_eq_true,Nat.beq_eq,Bool.not_eq_true',← Bool.not_eq_true,Nat.beq_eq,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,Nat.mod_eq',Nat.div_eq'] at f
  replace f := f.resolve_left (by clear * - zz; omega)
  have ez : (t+A+2*B+3*C)/3 = z := by clear * - zz; omega
  rw [ez] at f
  simp only [exactAt,Bool.or_eq_true,Nat.blt_eq,Nat.beq_eq,Nat.add_eq,Nat.mul_eq,Nat.sub_eq,Nat.mod_eq',Nat.div_eq',Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem] at f
  refine f.elim (fun f => ?_) id
  exfalso
  rcases f with ((((((((((((((f|f)|f)|f)|f)|f)|f)|f)|f)|f)|f)|f)|f)|f)|f)
  · clear * - f n9; omega
  · clear * - f c1; omega
  · exact f zz
  · exact f c3
  · clear * - f k1; omega
  · clear * - f k2; omega
  · clear * - f k3; omega
  · clear * - f k4; omega
  · clear * - f k5; omega
  · clear * - f k6; omega
  · clear * - f k7; omega
  · clear * - f k8; omega
  · clear * - f k9; omega
  · clear * - f k10; omega
  · clear * - f k11; omega

end SubcubicPacking.Rows

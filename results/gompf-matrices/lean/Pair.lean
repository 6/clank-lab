import Standard
namespace Gompf.Pair

/- Positive integer bounds. Variables u,z stand for the paired |U| and |Z|.
   All error fractions in this file are scaled by 1000. -/

theorem sq_le {a b : Int} (hb : 0 ≤ b) (h : a*a ≤ b*b) : a ≤ b := by
  by_cases e : b < a
  · have p := Int.mul_pos (show 0 < a-b by omega) (show 0 < a+b by omega)
    grind only
  omega

theorem smallU {a b n u d : Int} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hn : 30000 ≤ n) (hd : d ≤ 2*n) (hu : u*u ≤ b*d+a*a)
    {m : Int} (hm : 0 ≤ m) (test : 1000000*(60000*b+a*a) ≤ 900000000*m*m) :
    1000*u ≤ m*n := by
  have hh := Int.mul_le_mul_of_nonneg_left hd (by omega : 0 ≤ b)
  have s := Int.mul_nonneg (by omega : 0 ≤ n-30000) (by omega : 0 ≤ b)
  have t := Int.mul_nonneg (by omega : 0 ≤ n-30000)
    (Int.mul_nonneg (by omega : 0 ≤ a) (by omega : 0 ≤ a))
  have q := Int.mul_le_mul_of_nonneg_right test (by omega : 0 ≤ n)
  have k := Int.mul_nonneg (by omega : 0 ≤ n-30000)
    (Int.mul_nonneg (Int.mul_nonneg hm hm) (by omega : 0 ≤ n))
  apply sq_le (Int.mul_nonneg hm (by omega))
  grind only


theorem scaledU {a b d u l k : Int} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hd : 3000*a*b ≤ d) (hu : u*u ≤ b*d+a*a)
    (hk : 0 ≤ k) (la : 1000*a*a ≤ l*(3000*a*b)) (hl : 0 ≤ l)
    (test : 1000000*a*a*b+1000*a*a*l ≤ k*k*(3000*a*b)) :
    1000*a*u ≤ k*d ∧ 1000*a*a ≤ l*d := by
  have aa := Int.mul_nonneg (by omega : 0 ≤ a) (by omega : 0 ≤ a)
  have dd := Int.mul_pos (show 0 < 3000*a by omega) (show 0 < b by omega)
  have dp : 0 ≤ d := by omega
  have ll := Int.le_trans la (Int.mul_le_mul_of_nonneg_left hd hl)
  refine ⟨sq_le (Int.mul_nonneg hk dp) ?_,ll⟩
  have s := Int.mul_le_mul_of_nonneg_right test dp
  have t := Int.mul_le_mul_of_nonneg_right hd (Int.mul_nonneg (Int.mul_nonneg hk hk) dp)
  have h := Int.mul_le_mul_of_nonneg_right hu aa
  have i := Int.mul_le_mul_of_nonneg_right ll aa
  grind only

theorem rhoU {a n u m x : Int} (hn : 30000 ≤ n)
    (hu : 1000*u ≤ m*n) (ha : 1 ≤ a)
    (test : m*30+a*(2*a+6) ≤ 30*x*a) :
    1000*(u+a*(2*a+6)) ≤ x*a*n := by
  have p := Int.mul_le_mul_of_nonneg_right test (by omega : 0 ≤ n)
  have s := Int.mul_nonneg (by omega : 0 ≤ n-30000)
    (Int.mul_nonneg (by omega : 0 ≤ a) (by omega : 0 ≤ 2*a+6))
  grind only

theorem boundZ {a b n d u z t x : Int} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hn : 30000 ≤ n) (hd : 0 < d) (hu : 0 < u)
    (prod : u*z ≤ t+a*b)
    (high : 1000*d*t ≤ (1000+x)*a*u*(u+a)*n)
    {l k : Int} (cs : 1000*a*u ≤ k*d ∧ 1000*a*a ≤ l*d)
    (hx : 0 ≤ x) :
    1000000*z ≤ (k+l)*(1000+x)*n+1000000*(a*b) := by
  have p := Int.mul_le_mul_of_nonneg_right (Int.add_le_add cs.1 cs.2)
    (Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ 1000+x)
     (by omega : 0 ≤ n)) (by omega : 0 ≤ u))
  have r := Int.mul_pos hd hu
  have h := Int.mul_nonneg (by omega : 0 ≤ u-1) (Int.mul_nonneg
    (Int.mul_nonneg (by omega : 0 ≤ a) (by omega : 0 ≤ b)) (by omega : 0 ≤ d))
  have q := Int.mul_le_mul_of_nonneg_right prod (show 0 ≤ d by omega)
  apply Int.le_of_mul_le_mul_left _ r
  grind only

theorem rhoZ {a b n z k l x y : Int} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hn : 30000 ≤ n)
    (hz : 1000000*z ≤ (k+l)*(1000+x)*n+1000000*(a*b))
    (test : (k+l)*(1000+x)*30000+1000000*(a*b+b*(2*b+6)) ≤ 1000*y*b*30000) :
    1000*(z+b*(2*b+6)) ≤ y*b*n := by
  have t := Int.mul_le_mul_of_nonneg_right test (show 0 ≤ n by omega)
  have h := Int.mul_nonneg (by omega : 0 ≤ n-30000)
    (Int.add_nonneg (Int.mul_nonneg (by omega : 0 ≤ a) (by omega : 0 ≤ b))
      (Int.mul_nonneg (by omega : 0 ≤ b) (by omega : 0 ≤ 2*b+6)))
  grind only


theorem linearize {a u z t d n c r s : Int} (hn : 0 < n) (hu : 0 < u)
    (ht : 0 ≤ t) (hs : 0 ≤ s) (hr : 0 ≤ r) (step : s*d ≤ r*n)
    (prod : 1000*t ≤ 1002*u*z)
    (low : c*u*(u-a)*n ≤ 1000*d*t) :
    s*c*(u-a) ≤ r*1002*z := by
  have p := Int.mul_le_mul_of_nonneg_right step ht
  have q := Int.mul_le_mul_of_nonneg_right prod (Int.mul_nonneg hr (show 0 ≤ n by omega))
  have h := Int.mul_le_mul_of_nonneg_left low hs
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos hn hu)
  grind only

theorem lower {a u z c m j : Int} (ha : 1 ≤ a) (hz : 0 < z) (hc : 0 < c)
    (hm : 0 ≤ m) (prod : 11982 ≤ u*z) (line : c*(u-a) ≤ m*z)
    (test : (m*(j-1)+a*c)*(j-1) < c*11982) :
    j ≤ z := by
  by_cases h : j ≤ z
  · exact h
  have p := Int.mul_le_mul_of_nonneg_right line (show 0 ≤ z by omega)
  have q := Int.mul_le_mul_of_nonneg_left prod (show 0 ≤ c by omega)
  have t := Int.mul_le_mul_of_nonneg_left (show z ≤ j-1 by omega)
    (Int.mul_nonneg (by omega : 0 ≤ a) (by omega : 0 ≤ c))
  have s := Int.mul_le_mul_of_nonneg_left (Int.mul_self_le_mul_self
    (by omega : 0 ≤ z) (by omega : z ≤ j-1)) hm
  grind only

theorem crossBound {a u z c m i : Int} (ha : 1 ≤ a) (hc : 0 < c) (hi : a < i)
    (hu : i ≤ u) (line : c*(u-a) ≤ m*z) :
    c*(i-a)*u ≤ m*i*z := by
  have h := Int.mul_le_mul_of_nonneg_left line (show 0 ≤ i by omega)
  have p := Int.mul_le_mul_of_nonneg_left hu (Int.mul_nonneg
    (by omega : 0 ≤ a) (by omega : 0 ≤ c))
  grind only

theorem contradict {a b u z c r i j : Int} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 0 < c) (hr : 0 < r) (hi : a < i) (hj : b < j)
    (hu : i ≤ u) (hz : j ≤ z)
    (line : c*(u-a) ≤ 2004*z) (back : r*(z-b) ≤ 218436*u)
    (test : 2004*218436*i*j < c*(i-a)*r*(j-b)) : False := by
  have p := crossBound ha hc hi hu line
  have q := crossBound hb hr hj hz back
  have s := Int.mul_le_mul p q
    (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega))
    (Int.mul_nonneg (by omega : 0 ≤ 2004*i) (by omega))
  have t := Int.mul_lt_mul_of_pos_right test (Int.mul_pos
    (by omega : 0 < u) (by omega : 0 < z))
  grind only


structure Row where
  x : Int
  y : Int
  k : Int
  l : Int
  m : Int
  i : Int
  j : Int

def row (a b : Int) : Row :=
  if a*b = 5 then
    if a = 5 then ⟨3,46,41,2,9,72,150⟩ else ⟨21,15,19,1,19,70,70⟩
  else ⟨38,100,78,6,35,70,70⟩

def valid (a b x y k l m i j : Int) : Prop :=
  0 ≤ x ∧ x < 1000 ∧ 0 ≤ y ∧ y < 1000 ∧ 0 ≤ k ∧ 0 ≤ l ∧ 0 ≤ m ∧ a < i ∧ b < j ∧
  1000000*(60000*b+a*a) ≤ 900000000*m*m ∧
  m*30+a*(2*a+6) ≤ 30*x*a ∧
  1000*a*a ≤ l*(3000*a*b) ∧
  1000000*a*a*b+1000*a*a*l ≤ k*k*(3000*a*b) ∧
  (k+l)*(1000+x)*30000+1000000*(a*b+b*(2*b+6)) ≤ 1000*y*b*30000 ∧
  let c := (1000-x)*a
  let r := 100*((1000-y)*b)
  (2004*(j-1)+a*c)*(j-1) < c*11982 ∧
  (218436*(i-1)+b*r)*(i-1) < r*11982 ∧
  2004*218436*i*j < c*(i-a)*r*(j-b)

instance (a b x y k l m i j : Int) : Decidable (valid a b x y k l m i j) := by
  unfold valid
  dsimp
  infer_instance

def table (a b : Int) : Prop :=
  let f := row a b
  1 ≤ a → 1 ≤ b → 5 ≤ a*b → a*b ≤ 18 → valid a b f.x f.y f.k f.l f.m f.i f.j

instance (a b : Int) : Decidable (table a b) := by
  unfold table
  dsimp only
  infer_instance

theorem testTable : ((List.range 19).all fun a =>
    (List.range 19).all fun b => decide (table a b)) = true := by
  decide +kernel

theorem checked {a b : Int} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (lo : 5 ≤ a*b) (hi : a*b ≤ 18) :
    ∃ x y k l m i j, valid a b x y k l m i j := by
  have hab := Int.mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ b-1 by omega)
  have small : a+b ≤ 19 := by grind only
  have test := testTable
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at test
  have h := test a.toNat (by omega) b.toNat (by omega)
  rw [show (a.toNat : Int) = a by omega,show (b.toNat : Int) = b by omega] at h
  exact ⟨_,_,_,_,_,_,_,h ha hb lo hi⟩


/-- Linear dependence of the signed norm on the trace, in absolute values.
    p is the absolute value of the factor adjacent to u. -/
structure Shape (n a u d t : Int) : Prop where
  bound : ∃ p, 1 ≤ p ∧ u-a ≤ p ∧ p ≤ u+a ∧
    a*u*p*n-p*u*(u+a*(2*a+6)) ≤ d*t ∧ d*t ≤ a*u*p*n+p*u*(u+a*(2*a+6))

theorem useShape {n a u d t x : Int} (hu : 0 < u) (ha : 1 ≤ a)
    (hn : 0 < n) (hx : 0 ≤ x) (hx' : x < 1000) (sh : Shape n a u d t)
    (err : 1000*(u+a*(2*a+6)) ≤ x*a*n) :
    (1000-x)*a*u*(u-a)*n ≤ 1000*d*t ∧ 1000*d*t ≤ (1000+x)*a*u*(u+a)*n := by
  obtain ⟨p,hp,h1,h2,h3,h4⟩ := sh.bound
  have r := Int.mul_le_mul_of_nonneg_left err (Int.mul_nonneg (by omega : 0 ≤ p)
    (by omega : 0 ≤ u))
  have q := Int.mul_nonneg (Int.mul_nonneg (by omega : 0 ≤ a) (by omega : 0 ≤ u))
    (by omega : 0 ≤ n)
  have s := Int.mul_le_mul_of_nonneg_right h1 (Int.mul_nonneg
    (by omega : 0 ≤ 1000-x) q)
  have v := Int.mul_le_mul_of_nonneg_right h2 (Int.mul_nonneg
    (by omega : 0 ≤ 1000+x) q)
  constructor <;> grind only

/-- Integer replacement for the final estimates of section 4. -/
theorem impossible {n a b d e u z t : Int} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (lo : 5 ≤ a*b) (hi : a*b ≤ 18) (hn : 30000 ≤ n)
    (hd : d ≤ 2*n) (he : 100*e ≤ 218*n) (step : 3000*a*b ≤ d)
    (hu : 0 < u) (root : u*u ≤ b*d+a*a) (ht : 12000 ≤ t)
    (diff : t-a*b ≤ u*z ∧ u*z ≤ t+a*b)
    (su : Shape n a u d t) (sz : Shape n b z e t) : False := by
  obtain ⟨x,y,k,l,m,i,j,hx,hx',hy,hy',hk,hl,hm,hi',hj,t1,t2,t3,t4,t5,t6,t7,t8⟩ :=
    checked ha hb lo hi
  have pn : 0 < n := by omega
  have dp : 0 < d := Int.lt_of_lt_of_le
    (Int.mul_pos (show 0 < 3000*a by omega) (show 0 < b by omega)) step
  have hz : 0 < z := by
    by_cases v : 0 < z
    · exact v
    have h := Int.mul_nonneg (show 0 ≤ u by omega) (show 0 ≤ -z by omega)
    grind only
  have small := smallU ha hb hn hd root hm t1
  have f := useShape hu ha pn hx hx' su (rhoU hn small ha t2)
  have r := scaledU ha hb step root hk t3 hl t4
  have zmax := boundZ ha hb hn dp hu diff.2 f.2 r hx
  have g := useShape hz hb pn hy hy' sz (rhoZ ha hb hn zmax t5)
  have diff' : 1000*t ≤ 1002*u*z := by grind only
  have prod : 11982 ≤ u*z := by omega
  have swap : 11982 ≤ z*u := by rwa [Int.mul_comm]
  have line := linearize pn hu (by omega : 0 ≤ t) (by decide : (0:Int) ≤ 1)
    (by decide : (0:Int) ≤ 2) (by omega : 1*d ≤ 2*n) diff' f.1
  have line' : (1000-x)*a*(u-a) ≤ 2004*z := by grind only
  have back := linearize pn hz (by omega : 0 ≤ t) (by decide) (by decide) he
    (show 1000*t ≤ 1002*z*u by grind only) g.1
  have back' : 100*((1000-y)*b)*(z-b) ≤ 218436*u := by grind only
  have pc := Int.mul_pos (by omega : 0 < 1000-x) (by omega : 0 < a)
  have pr := Int.mul_pos (by decide : (0:Int) < 100)
    (Int.mul_pos (by omega : 0 < 1000-y) (by omega : 0 < b))
  exact contradict ha hb pc pr hi' hj (lower hb hu pr (by decide) swap back' t7)
    (lower ha hz pc (by decide) prod line' t6) line' back' t8

#print axioms impossible

end Gompf.Pair

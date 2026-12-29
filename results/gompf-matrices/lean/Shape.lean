import Pair
namespace Gompf

theorem mag_mul (a b : Int) : mag (a*b) = mag a * mag b := by
  have nn : 0 ≤ mag a * mag b := Int.mul_nonneg (by unfold mag; omega) (by unfold mag; omega)
  have ha : mag a = a ∨ mag a = -a := by unfold mag; omega
  have hb : mag b = b ∨ mag b = -b := by unfold mag; omega
  rcases ha with h|h <;> rcases hb with g|g <;>
    rw [h,g] at nn ⊢ <;> unfold mag <;> try simp only [Int.mul_neg,Int.neg_mul,Int.neg_neg] at *
  all_goals omega

theorem mag_ne {a : Int} (h : a ≠ 0) : 1 ≤ mag a := by unfold mag; omega
theorem mag_ge (a : Int) : 0 ≤ mag a := by unfold mag; omega
theorem mag_pos {a : Int} (ha : 0 ≤ a) : mag a = a := by unfold mag; omega
theorem mag_add (a b : Int) : mag (a+b) ≤ mag a + mag b := by unfold mag; omega
theorem mag_sub (a b : Int) : mag (a-b) ≤ mag a + mag b := by unfold mag; omega
theorem mag_square (a : Int) : a*a = mag a * mag a := by
  have h : mag a = a ∨ mag a = -a := by unfold mag; omega
  rcases h with e | e <;> rw [e] <;> grind only

theorem errorSize {a p u l : Int} (ha : 0 ≤ a) (hp : 1 ≤ p) (hu : 1 ≤ u)
    (h : p ≤ u+a) (hl : l ≤ 4) :
    a*p*u*l+p*p*(u+a)+a*a*u ≤ p*u*(u+a*(2*a+6)) := by
  have s := Int.mul_le_mul_of_nonneg_left hl (Int.mul_nonneg
    (Int.mul_nonneg ha (by omega : 0 ≤ p)) (by omega : 0 ≤ u))
  have x := Int.mul_le_mul_of_nonneg_left h
    (Int.mul_nonneg (by omega : 0 ≤ p) (by omega : 0 ≤ u+a))
  have t := Int.mul_nonneg (Int.mul_nonneg ha ha) (by omega : 0 ≤ u)
  have r := Int.mul_le_mul_of_nonneg_left hp t
  have q := Int.mul_le_mul_of_nonneg_right hu (Int.mul_nonneg
    (Int.mul_nonneg ha ha) (by omega : 0 ≤ p))
  grind only

theorem shapeOfNorm {n d t a b y p u l : Int} (hn : 0 ≤ n) (ha : mag a = 1)
    (hb : mag b = 1) (hl : mag l ≤ 4) (hp : p ≠ 0) (hu : u ≠ 0)
    (gap : mag (p-u) = mag y)
    (eq : d*t = a*y*p*u*(n-l)-p*p*(u-y)+b*y*y*u) :
    Pair.Shape n (mag y) (mag u) (mag d) (mag t) := by
  have pp := mag_ne hp
  have uu := mag_ne hu
  have le : mag p ≤ mag u + mag y := by unfold mag at *; omega
  refine ⟨⟨mag p,pp,by unfold mag at *; omega,le,?_⟩⟩
  have err := errorSize (mag_ge y) pp uu le hl
  have x := Int.mul_le_mul_of_nonneg_left (mag_sub u y)
    (Int.mul_nonneg (mag_ge p) (mag_ge p))
  have h0 : mag (d*t-a*y*p*u*n) ≤ mag (a*y*p*u*l)+mag (p*p*(u-y))+mag (b*y*y*u) := by
    rw [show d*t-a*y*p*u*n = b*y*y*u - (a*y*p*u*l+p*p*(u-y)) by grind only]
    unfold mag
    omega
  have diff : mag (d*t-a*y*p*u*n) ≤ mag p*mag u*(mag u+mag y*(2*mag y+6)) := by
    simp only [mag_mul,ha,hb,Int.one_mul] at h0
    grind only
  have q : mag (a*y*p*u*n) = mag y*mag u*mag p*n := by
    simp only [mag_mul,ha,mag_pos hn,Int.one_mul]
    grind only
  rw [← q,← mag_mul d t]
  suffices ∀ x z e : Int, mag (z-x) ≤ e → mag x-e ≤ mag z ∧ mag z ≤ mag x+e from
    this _ _ _ diff
  intro x z e h
  unfold mag at *
  omega


/-- One choice of shear coordinates. The last two equations are
    symmetric under exchanging the flags. -/
structure Shear (n d e a b l y k p q z w : Int) : Prop where
  sa : a = 1 ∨ a = -1
  sb : b = 1 ∨ b = -1
  sl : 1 ≤ l ∧ l ≤ 3
  kd : k*d = p*q+a*b*y*(p+q)
  ye : y*e = z*w+a*b*k*(z+w)
  minor : a*q*z-b*p*w = y*k
  trace : y*k*(n-l) = k*(a*p+b*q)+y*(a*w+b*z)+a*q*z

namespace Shear
variable {n d e a b l y k p q z w : Int}

theorem reverse (s : Shear n d e a b l y k p q z w) :
    Shear n e d a b l k y w z q p := by
  obtain ⟨ha,hb,hl,h1,h2,h3,h4⟩ := s
  exact ⟨ha,hb,hl,by grind only,by grind only,by grind only,by grind only⟩

theorem left (s : Shear n d e a b l y k p q z w) (hk : k ≠ 0) :
    d*(z+a*b*k) = a*y*p*(n-l)-p*p+y*(p+q)+b*y*y := by
  obtain ⟨ha,hb,sl,h1,ye,h3,h4⟩ := s
  apply Int.eq_of_mul_eq_mul_left hk
  have tr : y*k*(n-l) = k*(a*p+b*q)+y*(a*w+b*z)+a*q*z := by grind only
  rw [show k*(d*(z+a*b*k)) = (k*d)*(z+a*b*k) by grind only,h1]
  rw [show k*(a*y*p*(n-l)-p*p+y*(p+q)+b*y*y) =
    a*p*(y*k*(n-l))+k*(-p*p+y*(p+q)+b*y*y) by grind only,tr]
  rw [show k*(-p*p+y*(p+q)+b*y*y) = k*(-p*p+y*(p+q))+b*y*(y*k) by grind only,← h3]
  clear h1 h3 h4 ye sl hk tr
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> subst a <;> subst b <;> grind only

theorem right (s : Shear n d e a b l y k p q z w) (hk : k ≠ 0) :
    d*(w+a*b*k) = b*y*q*(n-(l+1))-q*q+y*(p+q)-a*y*y := by
  obtain ⟨ha,hb,sl,h1,ye,h3,h4⟩ := s
  apply Int.eq_of_mul_eq_mul_left hk
  have tr : y*k*(n-(l+1)) = k*(a*p+b*q)+y*(a*w+b*z)+b*p*w := by grind only
  rw [show k*(d*(w+a*b*k)) = (k*d)*(w+a*b*k) by grind only,h1]
  rw [show k*(b*y*q*(n-(l+1))-q*q+y*(p+q)-a*y*y) =
    b*q*(y*k*(n-(l+1)))+k*(-q*q+y*(p+q)+(-a)*y*y) by grind only,tr]
  rw [show k*(-q*q+y*(p+q)+(-a)*y*y) = k*(-q*q+y*(p+q))+(-a)*y*(y*k) by grind only,← h3]
  clear h1 h3 h4 ye sl hk tr
  rcases ha with ha|ha <;> rcases hb with hb|hb <;> subst a <;> subst b <;> grind only
end Shear


namespace Shear
variable {n d e a b l y k p q z w : Int}

theorem shapeLeft (s : Shear n d e a b l y k p q z w) (hn : 0 ≤ n) (hk : k ≠ 0)
    (hp : p ≠ 0) (hu : p+a*b*y ≠ 0) :
    Pair.Shape n (mag y) (mag (p+a*b*y)) (mag d)
      (mag ((p+a*b*y)*(z+a*b*k)-y*k)) := by
  have hs := s.left hk
  obtain ⟨ha,hb,hl,kd,_⟩ := s
  apply shapeOfNorm (a:=a) (b:=b) (l:=l) hn (by unfold mag; omega)
    (by unfold mag; omega) (by unfold mag; omega) hp hu
  · rw [show p-(p+a*b*y) = -(a*b*y) by grind only]
    have hh : ∀ v, mag (-v) = mag v := by intro v; unfold mag; omega
    rw [hh,mag_mul,mag_mul,show mag a = 1 by unfold mag; omega,
        show mag b = 1 by unfold mag; omega,Int.one_mul,Int.one_mul]
  · rw [show d*((p+a*b*y)*(z+a*b*k)-y*k) =
        (p+a*b*y)*(d*(z+a*b*k))-y*(k*d) by grind only,hs,kd]
    grind only

theorem shapeRight (s : Shear n d e a b l y k p q z w) (hn : 0 ≤ n) (hk : k ≠ 0)
    (hq : q ≠ 0) (hv : q+a*b*y ≠ 0) :
    Pair.Shape n (mag y) (mag (q+a*b*y)) (mag d)
      (mag ((q+a*b*y)*(w+a*b*k)-y*k)) := by
  have hs := s.right hk
  obtain ⟨ha,hb,hl,kd,_⟩ := s
  apply shapeOfNorm (a:=b) (b:=-a) (l:=l+1) hn (by unfold mag; omega)
    (by unfold mag; omega) (by unfold mag; omega) hq hv
  · rw [show q-(q+a*b*y) = -(a*b*y) by grind only]
    have hh : ∀ v, mag (-v) = mag v := by intro v; unfold mag; omega
    rw [hh,mag_mul,mag_mul,show mag a = 1 by unfold mag; omega,
        show mag b = 1 by unfold mag; omega,Int.one_mul,Int.one_mul]
  · rw [show d*((q+a*b*y)*(w+a*b*k)-y*k) =
        (q+a*b*y)*(d*(w+a*b*k))-y*(k*d) by grind only,hs,kd]
    grind only

theorem uv (s : Shear n d e a b l y k p q z w) :
    (p+a*b*y)*(q+a*b*y) = k*d+y*y := by
  rw [s.kd]
  rcases s.sa with aa|aa <;> rcases s.sb with bb|bb <;> subst a <;> subst b <;> grind only
end Shear


theorem nonzeroRev {u z y k r p w b : Int} (low : 5 ≤ mag (y*k)) (hi : mag (y*k) ≤ 18)
    (t : 12000 ≤ mag (u*(z+r*k)-y*k)) (hr : mag r = 1) (hb : mag b = 1)
    (link : z = 0 → mag (b*p*w) = mag (y*k)) (gap : u = p+r*y) :
    z ≠ 0 ∧ z+r*k ≠ 0 := by
  have big := mag_sub (u*(z+r*k)) (y*k)
  rw [mag_mul u] at big
  have huge : 11982 ≤ mag u * mag (z+r*k) := by omega
  constructor
  · intro h
    have eq := link h
    rw [mag_mul,mag_mul,hb,Int.one_mul] at eq
    have wp : w ≠ 0 := by
      intro hw
      rw [hw,show mag 0 = 0 by decide,Int.mul_zero] at eq
      omega
    have bound := Int.mul_le_mul_of_nonneg_left (mag_ne wp) (mag_ge p)
    rw [Int.mul_one] at bound
    have hy : y ≠ 0 := by intro yy; rw [yy,Int.zero_mul] at low; contradiction
    have hk : k ≠ 0 := by intro kk; rw [kk,Int.mul_zero] at low; contradiction
    have h1 := Int.mul_le_mul_of_nonneg_left (mag_ne hk) (mag_ge y)
    have h2 := Int.mul_le_mul_of_nonneg_right (mag_ne hy) (mag_ge k)
    rw [Int.mul_one,← mag_mul] at h1
    rw [Int.one_mul,← mag_mul] at h2
    have u0 := mag_add p (r*y)
    rw [← gap,mag_mul,hr,Int.one_mul] at u0
    rw [h,Int.zero_add,mag_mul r k,hr,Int.one_mul] at huge
    have bad := Int.mul_le_mul (by omega : mag u ≤ 36) h2 (mag_ge k) (by decide)
    omega
  · intro h
    rw [h,show mag 0 = 0 by decide,Int.mul_zero] at huge
    omega

theorem pairBranch {n d e y k u v z : Int} (hn : 30000 ≤ n)
    (hd : mag d ≤ 2*n) (he : 100*mag e ≤ 218*n)
    (lo : 5 ≤ mag (y*k)) (hi : mag (y*k) ≤ 18) (step : 3000*mag (y*k) ≤ mag d)
    (t : 12000 ≤ mag (u*z-y*k)) (ord : mag u ≤ mag v)
    (eq : u*v = k*d+y*y)
    (su : Pair.Shape n (mag y) (mag u) (mag d) (mag (u*z-y*k)))
    (sz : Pair.Shape n (mag k) (mag z) (mag e) (mag (z*u-k*y))) : False := by
  have hy : y ≠ 0 := by intro h; rw [h,Int.zero_mul] at lo; contradiction
  have hk : k ≠ 0 := by intro h; rw [h,Int.mul_zero] at lo; contradiction
  have hu : u ≠ 0 := by
    intro h
    rw [h,Int.zero_mul] at t
    unfold mag at *
    omega
  have root := mag_add (k*d) (y*y)
  rw [← eq,mag_mul,mag_mul,mag_mul] at root
  have small := Int.mul_le_mul_of_nonneg_left ord (mag_ge u)
  have diff : mag (u*z-y*k)-mag (y*k) ≤ mag u*mag z ∧
      mag u*mag z ≤ mag (u*z-y*k)+mag (y*k) := by
    rw [← mag_mul]; unfold mag; omega
  rw [mag_mul y k] at lo hi step diff
  rw [show z*u-k*y = u*z-y*k by grind only] at sz
  exact Pair.impossible (mag_ne hy) (mag_ne hk) lo hi hn hd he
    (by grind only) (mag_ne hu) (Int.le_trans small root) t diff su sz


theorem Shear.noPair {n d e a b l y k p q z w : Int}
    (s : Shear n d e a b l y k p q z w)
    (hn : 30000 ≤ n) (hd : mag d ≤ 2*n) (he : 100*mag e ≤ 218*n)
    (lo : 5 ≤ mag (y*k)) (hi : mag (y*k) ≤ 18) (step : 3000*mag (y*k) ≤ mag d)
    (hp : p ≠ 0) (hq : q ≠ 0) (hu : p+a*b*y ≠ 0) (hv : q+a*b*y ≠ 0)
    (t1 : 12000 ≤ mag ((p+a*b*y)*(z+a*b*k)-y*k))
    (t2 : 12000 ≤ mag ((q+a*b*y)*(w+a*b*k)-y*k)) : False := by
  have hy : y ≠ 0 := by intro h; rw [h,Int.zero_mul] at lo; contradiction
  have hk : k ≠ 0 := by intro h; rw [h,Int.mul_zero] at lo; contradiction
  have ha : mag a = 1 := by have := s.sa; unfold mag; omega
  have hb : mag b = 1 := by have := s.sb; unfold mag; omega
  have hr : mag (a*b) = 1 := by rw [mag_mul,ha,hb]; decide
  have n0 : 0 ≤ n := by omega
  have m := s.minor
  by_cases ord : mag (p+a*b*y) ≤ mag (q+a*b*y)
  · obtain ⟨hz,hZ⟩ := nonzeroRev lo hi t1 hr hb (w:=w) (p:=p) (by
      intro h
      rw [h,Int.mul_zero] at m
      unfold mag
      omega) rfl
    exact pairBranch hn hd he lo hi step t1 ord s.uv
      (s.shapeLeft n0 hk hp hu) (s.reverse.shapeRight n0 hy hz hZ)
  · obtain ⟨hw,hW⟩ := nonzeroRev lo hi t2 hr ha (w:=z) (p:=q) (by
      intro h
      rw [h,Int.mul_zero] at m
      unfold mag
      omega) rfl
    exact pairBranch hn hd he lo hi step t2 (by omega : mag (q+a*b*y) ≤ mag (p+a*b*y))
      (by rw [Int.mul_comm]; exact s.uv)
      (s.shapeRight n0 hk hq hv) (s.reverse.shapeLeft n0 hy hw hW)

#print axioms Shear.noPair

end Gompf

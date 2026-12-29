import Product
namespace Gompf.Gram

variable {n y P Q R T U V : Int}

structure Comparisons (n y P Q R T U V : Int) : Prop where
  cp : size T U V ≤ size ((n-1)*T-R+y) Q (V-R)
  cq : size T U V ≤ size P ((n-2)*U-2*Q-R) (V+Q+R)
  cr : size T U V ≤ size (R-y-P) (U+Q+R) ((n-3)*V-Q)
  dp : size T U V ≤ size ((2-n)*T+R-y) (U-Q) R
  dq : size T U V ≤ size (T-P) ((3-n)*U+2*Q+R) (-Q-R)
  dr : size T U V ≤ size (T-R+y+P) (-Q-R) ((4-n)*V+Q)

theorem cmp (hn : 70 ≤ n) (hs : P+Q+R = (n-1)*y)
    (e : Comparisons n y P Q R T U V) :
    biggest T U V ≤ (n-1)*mag T + 6*biggest P Q R ∧
    biggest T U V ≤ (n-1)*mag U + 6*biggest P Q R ∧
    biggest T U V ≤ (n-1)*mag V + 6*biggest P Q R := by
  have yb := (base_y_bound hn hs).2.2
  have t₀ := mag_ge T
  have u₀ := mag_ge U
  have v₀ := mag_ge V
  have p := Int.mul_le_mul_of_nonneg_right hn t₀
  have q := Int.mul_le_mul_of_nonneg_right hn u₀
  have r := Int.mul_le_mul_of_nonneg_right hn v₀
  have m := big_nn P Q R
  have flip : ∀ i a : Int, i ≤ n → mag ((i-n)*a) = (n-i)*mag a := by
    intro i a h
    rw [←mag_convert _ _ (by omega), show (i-n)*a = -((n-i)*a) by grind only]
    unfold mag; omega
  have bp : mag P ≤ biggest P Q R := by unfold biggest; omega
  have bq : mag Q ≤ biggest P Q R := by unfold biggest; omega
  have br : mag R ≤ biggest P Q R := by unfold biggest; omega
  have negQ : mag (-Q) = mag Q := by unfold mag; omega
  have twoQ : mag (2*Q) = 2*mag Q := mag_convert 2 _ (by decide)
  have cp : mag U ≤ (n-1)*mag T + 6*biggest P Q R := by
    have eq := mag_convert (n-1) T (by omega)
    have t := e.cp
    unfold size at t
    have z0 := mag_sub ((n-1)*T) R
    have z1 := mag_add (((n-1)*T)-R) y
    have z2 := mag_sub V R
    simp only [Int.sub_mul,Int.one_mul] at *
    omega
  have cq : mag T ≤ (n-1)*mag U + 6*biggest P Q R := by
    have eq := mag_convert (n-2) U (by omega)
    have t := e.cq
    unfold size at t
    have z0 := mag_sub ((n-2)*U) (2*Q)
    have z1 := mag_sub (((n-2)*U)-2*Q) R
    have z2 := mag_add V Q
    have z3 := mag_add (V+Q) R
    simp only [Int.sub_mul,Int.one_mul] at *
    omega
  have cr : mag T ≤ (n-1)*mag V + 6*biggest P Q R := by
    have eq := mag_convert (n-3) V (by omega)
    have t := e.cr
    unfold size at t
    have z0 := mag_sub R y
    have z1 := mag_sub (R-y) P
    have z2 := mag_add U Q
    have z3 := mag_add (U+Q) R
    have z4 := mag_sub ((n-3)*V) Q
    simp only [Int.sub_mul,Int.one_mul] at *
    omega
  have dp : mag V ≤ (n-1)*mag T + 6*biggest P Q R := by
    have eq := flip 2 T (by omega)
    have t := e.dp
    unfold size at t
    have z0 := mag_add ((2-n)*T) R
    have z1 := mag_sub (((2-n)*T)+R) y
    have z2 := mag_sub U Q
    simp only [Int.sub_mul,Int.one_mul] at *
    omega
  have dq : mag V ≤ (n-1)*mag U + 6*biggest P Q R := by
    have eq := flip 3 U (by omega)
    have t := e.dq
    unfold size at t
    have z0 := mag_sub T P
    have z1 := mag_add ((3-n)*U) (2*Q)
    have z2 := mag_add (((3-n)*U)+2*Q) R
    have z3 := mag_sub (-Q) R
    simp only [Int.sub_mul,Int.one_mul] at *
    omega
  have dr : mag U ≤ (n-1)*mag V + 6*biggest P Q R := by
    have eq := flip 4 V (by omega)
    have t := e.dr
    unfold size at t
    have z0 := mag_sub T R
    have z1 := mag_add (T-R) y
    have z2 := mag_add (T-R+y) P
    have z3 := mag_sub (-Q) R
    have z4 := mag_add ((4-n)*V) Q
    simp only [Int.sub_mul,Int.one_mul] at *
    omega
  simp only [Int.sub_mul,Int.one_mul] at *
  unfold biggest at *
  omega

theorem compare {a b m : Int} (hn : 70 ≤ n) (hb : 0 ≤ b)
    (hm : (n-5)*m ≤ a) (h : a ≤ (n-1)*b+6*m) :
    a ≤ (n+7)*b := by
  have e := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ n-5 by omega)
  have f := Int.mul_le_mul_of_nonneg_right hn hb
  apply Int.le_of_mul_le_mul_left _ (show 0 < n-11 by omega)
  grind only

theorem balanced (hn : 30000 ≤ n) (hs : P+Q+R = (n-1)*y)
    (e : Comparisons n y P Q R (t n P R) (u n y Q R) (v n y Q R)) :
    Bounds n y P Q R := by
  have b := cmp (by omega) hs e
  have hm := (diag_bounds hn hs).1
  exact ⟨hn,hs,compare (by omega) (mag_ge _) hm b.1,compare (by omega) (mag_ge _) hm b.2.1,
    compare (by omega) (mag_ge _) hm b.2.2⟩

end Gompf.Gram

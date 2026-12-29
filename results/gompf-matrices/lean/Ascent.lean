import Reflect

namespace Gompf.Gram
variable {n A B C y P Q R : Int}

theorem upper_cube (a : 0 ≤ A) (b : 0 ≤ B) (c : 0 ≤ C)
    (ba : B ≤ A) (ca : C ≤ A) (ab : A ≤ (n+7)*B) (ac : A ≤ (n+7)*C) :
    (A+B+C)*(A+B+C)*(A+B+C) ≤ ((n+7)*(n+7)+14*(n+7)+12)*A*B*C := by
  have aa := Int.le_refl A
  have bb := Int.le_refl B
  have cc := Int.le_refl C
  have aaa := triple_le a a a aa ab ac
  have bbb := triple_le b b b ba bb (Int.le_trans ba ac)
  have ccc := triple_le c c c ca (Int.le_trans ca ab) cc
  have aab := triple_le a b a aa bb ac
  have aac := triple_le a a c aa ab cc
  have abb := triple_le a b b aa bb (Int.le_trans ba ac)
  have acc := triple_le a c c aa (Int.le_trans ca ab) cc
  have bbc := triple_le b b c ba bb cc
  have bcc := triple_le c b c ca bb cc
  have pos := Int.mul_nonneg (Int.mul_nonneg a b) c
  grind only

theorem large_cube (hn : 30000 ≤ n) :
    ((n+7)*(n+7)+14*(n+7)+12)*24100*n*n*n <
    ((n-6)*(n-1))*((n-6)*(n-1))*((n-6)*(n-1)) := by
  have h : 0 ≤ n := by omega
  have a := Int.le_trans hn (Int.le_refl n)
  have b := Int.mul_le_mul_of_nonneg_right a h
  have c := Int.mul_le_mul_of_nonneg_right b h
  have d := Int.mul_le_mul_of_nonneg_right c h
  have e := Int.mul_le_mul_of_nonneg_right d h
  have f := Int.mul_le_mul_of_nonneg_right e h
  grind only

theorem zero_moment (hn : 30000 ≤ n) (a : 0 ≤ A) (b : 0 ≤ B) (c : 0 ≤ C)
    (ba : B ≤ A) (ca : C ≤ A) (ab : A ≤ (n+7)*B) (ac : A ≤ (n+7)*C)
    (cap : A*B*C ≤ 24100*n*n*n) (lb : (n-6)*(n-1) ≤ A+B+C) : False := by
  have h := upper_cube a b c ba ca ab ac
  have z := Int.mul_le_mul_of_nonneg_left cap
    (show 0 ≤ (n+7)*(n+7)+14*(n+7)+12 by have := sq_nn (n+7); omega)
  have g := large_cube hn
  have d := Int.mul_nonneg (show 0 ≤ n-6 by omega) (show 0 ≤ n-1 by omega)
  have e := triple_le d d d lb lb lb
  grind only

theorem Bounds.linear (h : Bounds n y P Q R)
    (cap : mag (Gompf.det (gram n y P Q R)) ≤ 23998*n*n*n) : y = 0 := by
  apply Classical.byContradiction; intro ne
  have hn := h.high
  have hs := (diag_bounds hn h.sum).2
  have hy := (y_bound hn h.sum).1
  have k := Int.mul_le_mul_of_nonneg_left (show 1 ≤ mag y by unfold mag; omega)
    (show 0 ≤ n-1 by omega)
  have l := Int.mul_le_mul_of_nonneg_left (show n-1 ≤ size P Q R by omega)
    (show 0 ≤ n-6 by omega)
  have j := h.det
  have t0 := mag_ge (t n P R)
  have u0 := mag_ge (u n y Q R)
  have v0 := mag_ge (v n y Q R)
  have p := h.cmpT
  have q := h.cmpU
  have r := h.cmpV
  have z := Int.mul_nonneg (sq_nn n) (show 0 ≤ n by omega)
  unfold biggest at p q r
  unfold size at hs l
  generalize mag (t n P R) = x, mag (u n y Q R) = w, mag (v n y Q R) = s at *
  by_cases a : w ≤ x
  · by_cases b : s ≤ x
    · exact zero_moment hn t0 u0 v0 a b (by omega) (by omega) (by grind only) (by omega)
    · exact zero_moment hn v0 t0 u0 (by omega) (by omega) (by omega) (by omega)
        (by grind only) (by omega)
  · by_cases b : s ≤ w
    · exact zero_moment hn u0 t0 v0 (by omega) b (by omega) (by omega) (by grind only) (by omega)
    · exact zero_moment hn v0 t0 u0 (by omega) (by omega) (by omega) (by omega)
        (by grind only) (by omega)

theorem middle {m : Int} (hn : 30000 ≤ n) (z : 0 ≤ m) (b : 0 ≤ B) (c : 0 ≤ C)
    (ab : A ≤ (n+7)*B) (ac : A ≤ (n+7)*C)
    (cap : A*B*C ≤ 24100*n*n*n) (lb : (n-6)*(2*m) ≤ A+B+C)
    (lo : (n-5)*m ≤ A) (hi : A ≤ n*m) : 25*m ≤ 2*n := by
  have h : 0 ≤ n := by omega
  have k := Int.mul_le_mul_of_nonneg_right hn z
  have t : 0 ≤ n*m := Int.mul_nonneg h z
  have l : 99*n*m ≤ 100*A := by grind only
  have s : 99*n*m ≤ 100*(B+C) := by grind only
  have bound (x : Int) (e : A ≤ (n+7)*x) (p : 0 ≤ x) : m ≤ 2*x := by
    apply Int.le_of_mul_le_mul_left _ (show 0 < n by omega)
    have q := Int.mul_le_mul_of_nonneg_right hn p
    grind only
  have r := Int.mul_le_mul_of_nonneg_right (bound B ab b) c
  have u := Int.mul_le_mul_of_nonneg_right (bound C ac c) b
  have w : 99*n*m*m ≤ 400*B*C := by
    have f := Int.mul_le_mul_of_nonneg_right s z
    grind only
  have big := Int.mul_le_mul l w
    (by have := Int.mul_nonneg t z; grind only) (by grind only)
  have nn := Int.mul_pos (show 0 < n by omega) (show 0 < n by omega)
  have p : m*m*m ≤ 100000*n := by
    apply Int.le_of_mul_le_mul_left _ nn
    have := Int.mul_nonneg (sq_nn n) h
    grind only
  apply Classical.byContradiction; intro ne
  have i : 2*n ≤ 25*m := by omega
  have a := triple_le (by omega) (by omega) (by omega) i i i
  have j := Int.mul_le_mul_of_nonneg_right hn h
  have o := Int.mul_le_mul_of_nonneg_right j h
  grind only

theorem Bounds.moments (h : Bounds n y P Q R)
    (cap : mag (Gompf.det (gram n y P Q R)) ≤ 23998*n*n*n) :
    y = 0 ∧ 25*biggest P Q R ≤ 2*n := by
  have eq := h.linear cap
  subst y
  refine ⟨rfl,?_⟩
  have hn := h.high
  have sum := h.sum
  rw [Int.mul_zero] at sum
  have z := big_nn P Q R
  have hi : biggest (t n P R) (u n 0 Q R) (v n 0 Q R) ≤ n*biggest P Q R := by
    have est (x w i : Int) (a : mag x ≤ biggest P Q R) (b : mag w ≤ biggest P Q R)
        (e : 1 ≤ i ∧ i ≤ 3) : mag ((n-i)*x-w) ≤ n*biggest P Q R := by
      have p := Int.mul_le_mul_of_nonneg_left a (show 0 ≤ n-i by omega)
      rw [←mag_convert _ _ (by omega)] at p
      have q := Int.mul_le_mul_of_nonneg_right e.1 z
      have r : mag ((n-i)*x-w) ≤ mag ((n-i)*x)+mag w := by unfold mag; omega
      grind only
    have a := est P R 1 (by unfold biggest; omega) (by unfold biggest; omega) (by decide)
    have b := est Q R 2 (by unfold biggest; omega) (by unfold biggest; omega) (by decide)
    have c := est R Q 3 (by unfold biggest; omega) (by unfold biggest; omega) (by decide)
    simp only [t,u,v,Int.sub_zero,Int.add_zero,biggest] at *
    omega
  have ds := diag_bounds hn h.sum
  have lb := Int.le_trans (Int.mul_le_mul_of_nonneg_left
    (show 2*biggest P Q R ≤ size P Q R by unfold biggest size mag; omega)
    (show 0 ≤ n-6 by omega)) ds.2
  have lo := ds.1
  have j := h.det
  have t0 := mag_ge (t n P R)
  have u0 := mag_ge (u n 0 Q R)
  have v0 := mag_ge (v n 0 Q R)
  have p := h.cmpT
  have q := h.cmpU
  have r := h.cmpV
  have k := Int.mul_nonneg (sq_nn n) (show 0 ≤ n by omega)
  unfold size at lb
  have cases₀ (x y z : Int) : biggest x y z = mag x ∨ biggest x y z = mag y ∨
      biggest x y z = mag z := by unfold biggest; omega
  rcases cases₀ (t n P R) (u n 0 Q R) (v n 0 Q R) with f|f|f <;>
    rw [f] at p q r hi lo
  · exact middle hn z u0 v0 q r (by grind only) (by omega) lo hi
  · exact middle hn z t0 v0 p r (by grind only) (by omega) lo hi
  · exact middle hn z t0 u0 p q (by grind only) (by omega) lo hi
end Gompf.Gram

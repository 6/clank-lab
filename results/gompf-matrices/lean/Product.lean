import Gram
namespace Gompf.Gram

variable {n y P Q R : Int}

theorem two_errors {m b c j k L : Int}
    (hm : 0 ≤ m) (hk : mag k ≤ 2*m)
    (e : mag L ≤ mag k * mag k + mag j * mag k + 2*mag y*mag c +
      n*m*(mag j+mag k)) :
    mag L ≤ (n+6)*m*(mag j+mag k)+2*mag y*(mag b+mag c)+mag y*mag y := by
  have g := Int.add_nonneg (mag_ge j) (mag_ge k)
  have p := Int.mul_le_mul_of_nonneg_right hk g
  have q := Int.mul_nonneg hm g
  have r := Int.mul_nonneg (mag_ge y) (mag_ge b)
  have s := sq_nn (mag y)
  grind only

theorem second_error (h : Bounds n y P Q R) :
    mag (t n P R * v n y Q R - (n-1)*(n-2)*J y P R) ≤
    (n+6)*biggest P Q R*(mag P+mag (R-y))+
      2*mag y*(mag (t n P R)+mag (v n y Q R))+mag y*mag y := by
  rw [second h.sum]
  have hn := h.high
  have hq : mag Q ≤ biggest P Q R := by unfold biggest; omega
  have hr : mag R ≤ biggest P Q R := by unfold biggest; omega
  have yb := (y_bound hn h.sum).2.2
  apply two_errors (big_nn P Q R) (by have := mag_sub R y; omega : mag (R-y) ≤ _)
  have tri : ∀ a b c d : Int, mag (a-b-c-d) ≤ mag a + mag b + mag c + mag d := by
    intros; unfold mag; omega
  apply Int.le_trans (tri ..)
  simp only [mag_mul,mag_pos (show 0 ≤ n-1 by omega)]
  have e := Int.mul_le_mul_of_nonneg_left (mag_sub P (R-y))
    (Int.mul_nonneg (show 0 ≤ n-1 by omega) (mag_ge Q))
  have f := Int.mul_le_mul_of_nonneg_right hq (Int.mul_nonneg
    (show 0 ≤ n by omega) (Int.add_nonneg (mag_ge P) (mag_ge (R-y))))
  have g := Int.mul_nonneg (mag_ge Q) (Int.add_nonneg (mag_ge P) (mag_ge (R-y)))
  have s := Int.mul_nonneg (mag_ge y) (mag_ge (v n y Q R))
  grind only

theorem third_error (h : Bounds n y P Q R) :
    mag (t n P R * u n y Q R - n*(n-3)*K y P Q) ≤
    (n+6)*biggest P Q R*(mag (P-y)+mag (Q-y))+
      2*mag y*(mag (t n P R)+mag (u n y Q R))+mag y*mag y := by
  rw [third h.sum]
  have hn := h.high
  have hq : mag Q ≤ biggest P Q R := by unfold biggest; omega
  have hr : mag R ≤ biggest P Q R := by unfold biggest; omega
  have yb := (y_bound hn h.sum).2.2
  apply two_errors (big_nn P Q R) (by have := mag_sub Q y; omega : mag (Q-y) ≤ _)
  have tri : ∀ a b c d : Int, mag (a+b+c-d) ≤ mag a + mag b + mag c + mag d := by
    intros; unfold mag; omega
  apply Int.le_trans (tri ..)
  simp only [mag_mul,mag_pos (show 0 ≤ n by omega),show mag 2 = 2 by decide,
    show mag (-(Q-y)) = mag (Q-y) by unfold mag; omega]
  have e := Int.mul_le_mul_of_nonneg_left
    (show mag (P+Q-2*y) ≤ mag (P-y)+mag (Q-y) by unfold mag; omega)
    (Int.mul_nonneg (show 0 ≤ n by omega) (mag_ge R))
  have f := Int.mul_le_mul_of_nonneg_right hr (Int.mul_nonneg
    (show 0 ≤ n by omega) (Int.add_nonneg (mag_ge (P-y)) (mag_ge (Q-y))))
  grind only


theorem minor_bound {L Z b c A : Int}
    (hn : 30000 ≤ n) (hz : n*(n-3) ≤ Z) (ha : 0 ≤ A)
    (herr : 100*n*mag (b*c-Z*L) ≤ 101*A*(mag b+mag c)) :
    100*(n+7)*(n*(n-3))*mag L ≤ 100*(n+7)*mag b*mag c + 102*A*(mag b+mag c) := by
  have nn := Int.mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ n-3 by omega)
  have q : n*(n-3)*mag L ≤ mag b*mag c + mag (b*c-Z*L) := by
    apply Int.le_trans (Int.mul_le_mul_of_nonneg_right hz (mag_ge L))
    rw [←mag_convert Z L (by omega),←mag_mul]
    unfold mag; omega
  have p := Int.mul_le_mul_of_nonneg_left q (show 0 ≤ n+7 by omega)
  have r := Int.mul_le_mul_of_nonneg_left herr (show 0 ≤ n+7 by omega)
  have s := Int.mul_le_mul_of_nonneg_right hn (Int.mul_nonneg ha
    (Int.add_nonneg (mag_ge b) (mag_ge c)))
  have w := Int.mul_nonneg ha (Int.add_nonneg (mag_ge b) (mag_ge c))
  apply Int.le_of_mul_le_mul_left _ (show 0 < n by omega)
  have d := Int.mul_le_mul_of_nonneg_left p (show 0 ≤ n by omega)
  grind only

theorem combine {A B C H : Int}
    (hh : 30000 ≤ H)
    (hb : 0 ≤ B) (hc : 0 ≤ C)
    (ab : B ≤ A) (ac : C ≤ A) (ba : A ≤ H*B) (ca : A ≤ H*C) :
    (A+B+C)*(100*H*B*C+102*A*(B+C)) ≤ 410*H*A*B*C := by
  have ha := Int.le_trans hb ab
  have p := Int.mul_nonneg (show 0 ≤ A-B by omega)
    (Int.mul_nonneg (show 0 ≤ H*B-A by omega) hc)
  have q := Int.mul_nonneg (show 0 ≤ A-C by omega)
    (Int.mul_nonneg (show 0 ≤ H*C-A by omega) hb)
  have r := Int.mul_le_mul_of_nonneg_right hh
    (Int.mul_nonneg (Int.mul_nonneg ha hb) hc)
  have s := Int.mul_nonneg (Int.mul_nonneg ha hb) hc
  have t := Int.mul_nonneg (show 0 ≤ H by omega)
    (Int.mul_nonneg hb (sq_nn C))
  have u := Int.mul_nonneg (show 0 ≤ H by omega)
    (Int.mul_nonneg hc (sq_nn B))
  rcases Int.le_total B C with e|e
  · have x := Int.mul_le_mul_of_nonneg_right e (Int.mul_nonneg ha hb)
    have z := Int.mul_le_mul_of_nonneg_right (Int.le_trans ac ba) (Int.mul_nonneg ha hc)
    grind only
  · have x := Int.mul_le_mul_of_nonneg_right e (Int.mul_nonneg ha hc)
    have z := Int.mul_le_mul_of_nonneg_right (Int.le_trans ab ca) (Int.mul_nonneg ha hb)
    grind only


def Good (n y L D : Int) := 10*n*n*(n-1)*(n-1)*mag (y*L) ≤ 43*D

theorem product_bound {A B C L D : Int} (hn : 30000 ≤ n)
    (hb : 0 ≤ B) (hc : 0 ≤ C)
    (ab : B ≤ A) (ac : C ≤ A) (ba : A ≤ (n+7)*B) (ca : A ≤ (n+7)*C)
    (detb : 998*A*B*C ≤ 1000*D)
    (ys : (n-6)*(n-1)*mag y ≤ A+B+C)
    (ml : 100*(n+7)*(n*(n-3))*mag L ≤ 100*(n+7)*B*C + 102*A*(B+C)) :
    Good n y L D := by
  have ha := Int.le_trans hb ab
  have abc := Int.mul_nonneg (Int.mul_nonneg ha hb) hc
  have p := combine (show 30000 ≤ n+7 by omega) hb hc ab ac ba ca
  have nn : 0 < n+7 := by omega
  have u := Int.mul_le_mul_of_nonneg_left ml (show 0 ≤ A+B+C by omega)
  have v := Int.mul_le_mul_of_nonneg_right ys
    (Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ 100*(n+7) by omega)
      (Int.mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ n-3 by omega))) (mag_ge L))
  have t : 100*n*(n-1) ≤ 101*(n-6)*(n-3) := by
    have r := Int.mul_le_mul_of_nonneg_right hn (show 0 ≤ n by omega)
    grind only
  have e := Int.mul_le_mul_of_nonneg_right t
    (Int.mul_nonneg (show 0 ≤ n+7 by omega)
      (Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ n by omega) (show 0 ≤ n-1 by omega))
        (Int.mul_nonneg (mag_ge y) (mag_ge L))))
  have f := Int.mul_le_mul_of_nonneg_left detb (show 0 ≤ n+7 by omega)
  have g := Int.mul_nonneg (show 0 ≤ n+7 by omega) abc
  unfold Good
  rw [mag_mul]
  apply Int.le_of_mul_le_mul_left _ nn
  grind only

theorem y_size (h : Bounds n y P Q R) :
    (n-6)*(n-1)*mag y ≤ size (t n P R) (u n y Q R) (v n y Q R) := by
  rw [Int.mul_assoc]
  have hn := h.high
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left (y_bound hn h.sum).1 (by omega))
    (diag_bounds hn h.sum).2


theorem Bounds.product (h : Bounds n y P Q R) :
    Good n y (I y Q R) (mag (Gompf.det (gram n y P Q R))) ∨
    Good n y (J y P R) (mag (Gompf.det (gram n y P Q R))) ∨
    Good n y (K y P Q) (mag (Gompf.det (gram n y P Q R))) := by
  have hn := h.high
  have hm := (diag_bounds hn h.sum).1
  have hy := (y_bound hn h.sum).2.1
  have hs := y_size h
  unfold size at hs
  have hd := h.det
  have hb := big_nn (t n P R) (u n y Q R) (v n y Q R)
  have ht := h.cmpT
  have hu := h.cmpU
  have hv := h.cmpV
  have ta := mag_ge (t n P R)
  have ua := mag_ge (u n y Q R)
  have va := mag_ge (v n y Q R)
  have m :
      biggest (t n P R) (u n y Q R) (v n y Q R) = mag (t n P R) ∨
      biggest (t n P R) (u n y Q R) (v n y Q R) = mag (u n y Q R) ∨
      biggest (t n P R) (u n y Q R) (v n y Q R) = mag (v n y Q R) := by
    unfold biggest; omega
  rcases m with e|e|e
  · have b := error_bound hn (big_nn ..) hm hy h.allFit.1.1 (first_error h) hu hv
    have l := minor_bound hn (by grind only : n*(n-3) ≤ (n-2)*(n-1)) hb b
    rw [e] at l hu hv
    exact .inl (product_bound hn ua va (by unfold biggest at e; omega)
      (by unfold biggest at e; omega) hu hv hd hs l)
  · have b := error_bound hn (big_nn ..) hm hy h.allFit.2.1.1 (second_error h) ht hv
    have l := minor_bound hn (by grind only : n*(n-3) ≤ (n-1)*(n-2)) hb b
    rw [e] at l ht hv
    exact .inr (.inl (product_bound hn ta va (by unfold biggest at e; omega)
      (by unfold biggest at e; omega) ht hv (by grind only) (by omega) l))
  · have b := error_bound hn (big_nn ..) hm hy h.allFit.2.2.1 (third_error h) ht hu
    have l := minor_bound hn (Int.le_refl _) hb b
    rw [e] at l ht hu
    exact .inr (.inr (product_bound hn ta ua (by unfold biggest at e; omega)
      (by unfold biggest at e; omega) ht hu (by grind only) (by omega) l))

#print axioms Bounds.product

end Gompf.Gram

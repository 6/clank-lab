import Slope
namespace Gompf.Gram
variable {n t₀ d x y a b m q₀ q₁ : Int}

theorem at_trace (t : Int) (s : mag (slope a b) = area x y)
    (o : mag (offset a b) ≤ err x y) :
    mag (2*t-5)*area x y-err x y ≤ 2*mag (F t a b) ∧
    2*mag (F t a b) ≤ mag (2*t-5)*area x y+err x y := by
  rw [←s,←mag_mul,←mag_convert _ _ (by decide),formula]
  unfold mag at *; omega

theorem finite_center (hm : 70 ≤ m) (hd : 0 < d) (hp : 0 < area x y)
    (high : 59668*area x y ≤ 23998*d)
    (low : 2*(d*q₀) ≤ (2*m+324)*area x y)
    (bad : 41*(m+165) < 100*q₀) : False := by
  have a := Int.mul_le_mul_of_nonneg_left high (show 0 ≤ 2*m+324 by omega)
  have b := Int.mul_lt_mul_of_pos_left bad hd
  have c := Int.mul_le_mul_of_nonneg_right hm (Int.le_of_lt hd)
  grind only

theorem high_center (hx : 1 ≤ x) (hy : x ≤ y) (_hn : 30000 < n)
    (hm : 30000 < m) (hd : 2*m-5 ≤ d) (dn : d ≤ 2*n-5)
    (high : (2*n-5)*area x y-err x y ≤ 23998*d)
    (low : 24000*d ≤ (2*m-5)*area x y+err x y)
    (cap : area x y ≤ 26500) : False := by
  have g := gap_bound hx hy cap
  have f := Int.le_of_lt (area_pos hx hy)
  have h := Int.mul_le_mul_of_nonneg_right hd f
  have k := Int.mul_le_mul_of_nonneg_right dn f
  by_cases b : area x y ≤ 23998
  · have e := Int.mul_le_mul_of_nonneg_right (show 59995 ≤ d by omega)
      (show 0 ≤ 23998-area x y by omega)
    rw [mag_pos (by omega)] at g
    grind only
  · have e := Int.mul_le_mul_of_nonneg_right (show 59995 ≤ d by omega)
      (show 0 ≤ area x y-23998 by omega)
    rw [show mag (23998-area x y) = area x y-23998 by unfold mag; omega] at g
    grind only

theorem transfer (hn : 30000 < n) (hm : 70 ≤ m) (mt : mag (2*t₀-5) = 2*m-5)
    (hd : 2*m-5 ≤ d) (dn : d ≤ 2*n-5) (a0 : a ≠ 0) (b0 : b ≠ 0) (ne : a ≠ b)
    (size : 25*biggest a b (a-b) ≤ 2*n) (high : mag (F n a b) ≤ 11999*d)
    (low : mag (F t₀ a b) = d*q₀)
    (lower : if m ≤ 30000 then 41*(m+165) < 100*q₀ else 12000 ≤ q₀) : False := by
  obtain ⟨x,y,hx,hy,s,o,eq⟩ := sort_pair a0 b0 ne
  have u := (at_trace n s o).1
  rw [mag_pos (by omega)] at u
  have v := (at_trace t₀ s o).2
  rw [mt,low] at v
  have cap := area_small hx hy hn (by omega) (by omega)
  have hp := area_pos hx hy
  have t := tight hx hy cap
  split at lower
  · have k := Int.mul_le_mul_of_nonneg_right (show 60002 ≤ 2*n by omega) (Int.le_of_lt hp)
    exact finite_center (d := d) hm (by omega) hp (by grind only) (by grind only) lower
  · have l := Int.mul_le_mul_of_nonneg_left lower (show 0 ≤ d by omega)
    exact high_center hx hy hn (by omega) hd dn (by omega) (by grind only) cap
end Gompf.Gram

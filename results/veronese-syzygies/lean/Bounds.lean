import Std

/- Integer estimates used in the proof. No geometric hypotheses or conclusions. -/
namespace Veronese

theorem endpoint (d : Int) (h : 6 ≤ d) :
    2*d+1+min (d-4) ((d+5)/2) = min (3*d-3) ((5*d+7)/2) ∧
    (min (3*d-3) ((5*d+7)/2) = 3*d-3 ↔ d ≤ 13) := by
  omega

theorem concavity (d v : Int) (h : 1 ≤ v ∧ v ≤ d-4) :
    d-3 ≤ v*(d-2-v) ∧ d-2 ≤ v*(d-1-v) := by
  have hp := Int.mul_nonneg (show 0 ≤ v-1 by omega) (show 0 ≤ d-3-v by omega)
  have he : v*(d-2-v) = (v-1)*(d-3-v) + (d-3) := by grind
  have he' : v*(d-1-v) = v*(d-2-v)+v := by grind
  omega

theorem diagonal (u r i : Int) (h : 6 ≤ u ∧ r ≤ 3*u-5 ∧ 2 ≤ i) :
    r+i < (i+1)*(u+i+1) := by
  have hp := Int.mul_nonneg (show 0 ≤ i-2 by omega) (show 0 ≤ u+i+3 by omega)
  have he : (i+1)*(u+i+1) = (i-2)*(u+i+3)+3*(u+3)+i-2 := by grind
  omega

theorem line (u s a : Int) (h : 6 ≤ u ∧ s ≤ 2*u-6) :
    s < 3*(u-3) ∧
    (a ≤ 4 → s+a+3 < 2*(u+2)) ∧
    (a ≤ 6 → (u ≤ 7 → 2*s+a+1 < 3*(u+2)) ∧
       (8 ≤ u → s < 4*(u-5) ∧ s+a+4 < 3*(u+2))) ∧
    (7 ≤ a → 2*s+a+1 < ((a+1)/2)*(u+2)) := by
  refine ⟨by omega, by omega, by omega, ?_⟩
  intro ha
  have hp := Int.mul_nonneg (show 0 ≤ (a+1)/2-4 by omega) (show 0 ≤ u by omega)
  have he : ((a+1)/2)*(u+2) = ((a+1)/2-4)*u+4*u+2*((a+1)/2) := by grind
  omega

theorem bott (d b g t p z : Int)
    (h : 6 ≤ d ∧ d-1 ≤ b ∧ g ≤ d-4 ∧ t ≤ p+1 ∧ 1 ≤ z ∧ p ≤ 3*z) :
    (z = 1 → g+t+2 < b+p+1) ∧
    (2 ≤ z → g+t+2*z < z*(b+2)) := by
  refine ⟨by omega, ?_⟩
  intro hz
  have hp := Int.mul_nonneg (show 0 ≤ z-2 by omega) (show 0 ≤ b-3 by omega)
  have he : z*(b+2) = (z-2)*(b-3)+2*b-6+5*z := by grind
  omega

theorem kostant (d b g t v w : Int)
    (h : 1 ≤ v ∧ v ≤ d-4 ∧ w ≤ v ∧ t ≤ 1 ∧ g ≤ d-4) :
    (d ≤ b → g+t < v*(b-t-w)) ∧
    (d-1 ≤ b → g < v*(b-t-w)) := by
  have hc := concavity d v ⟨h.1,h.2.1⟩
  constructor
  · intro hb
    have hm := Int.mul_le_mul_of_nonneg_left
      (show d-1-v ≤ b-t-w by omega) (show 0 ≤ v by omega)
    omega
  · intro hb
    have hm := Int.mul_le_mul_of_nonneg_left
      (show d-2-v ≤ b-t-w by omega) (show 0 ≤ v by omega)
    omega

theorem margins (d c g m : Int) (h : c ≤ d-4 ∧ g ≤ c-3 ∧ d+3 ≤ m) :
    c+1 < d-1 ∧ g+3 < m+2 := by
  omega

theorem manyCrossings (d k p z : Int)
    (h : 6 ≤ d ∧ 2 ≤ z ∧ 1 ≤ p ∧ p+k ≤ 3*z) :
    d+5+k < z*(d+4) := by
  have hp := Int.mul_nonneg (show 0 ≤ z-2 by omega) (show 0 ≤ d+1 by omega)
  have he : z*(d+4) = (z-2)*(d+1)+2*d+2+3*z := by grind
  omega

theorem lastTail (d c j p : Int)
    (h : 2*c ≤ d+5 ∧ 0 ≤ j ∧ 1 ≤ p) :
    (p = 1 → 2*c-j < d+4+p+1) ∧
    (2 ≤ j ∨ (1 ≤ j ∧ 2 ≤ p) ∨ 3 ≤ p → 2*c-j < d+2+p+1) := by
  omega

theorem thirdPart (d x y : Int) (h : x ≤ d ∧ y ≤ d) :
    d+4 ≤ y+2*(2*d+2-x-y) := by
  omega

theorem filtration (d c g : Int) (h : 2*c ≤ d+5 ∧ g ≤ c) :
    (g < c → 2*g ≤ d+3) ∧
    (d+3 < 2*g → g = c ∧ 2*g ≤ d+5) := by
  omega

theorem tailCutoff (d c i : Int) (h : c ≤ d-4 ∧ i ≤ 2) :
    2*d+2+c+i-2*(d+3) ≤ c-2 ∧ c+1 < d-1 := by
  omega

private theorem two_mul_consec (x y : Int) (hxy : y = x + 1 ∨ x = y + 1) :
    2 * (x * y / 2) = x * y := by
  have hm : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hm with h0 | h1
  · have h2 : x = 2 * (x / 2) := by omega
    have hdiv : 2 ∣ x * y := ⟨(x / 2) * y, by grind⟩
    exact Int.mul_ediv_cancel' hdiv
  · have h2 : y = 2 * (y / 2) := by omega
    have hdiv : 2 ∣ x * y := ⟨x * (y / 2), by grind⟩
    exact Int.mul_ediv_cancel' hdiv

theorem shortRange (u r l m c g : Int)
    (h : 6 ≤ u ∧ u+1 ≤ l ∧ c ≤ u-5) :
    (r ≤ 2*u-1 ∧ l+m ≤ r → m ≤ u-2 ∧ r ≤ 3*u-5) ∧
    (r = 2*u+c ∧ l+m+g = r ∧ c+1 ≤ g → m ≤ u-2 ∧ r ≤ 3*u-5) := by
  omega

theorem lengthReduction (d c k i p : Int)
    (h : 6 ≤ d ∧ c ≤ d-4 ∧ c+4 ≤ k ∧ 0 ≤ i ∧ p = 2*d+1+c) :
    p-k-2*i+1 ≤ 2*d-2 ∧ d-1 ≤ d+d*i-1 ∧
    p-k-2*i+1 ≤ 2*(d+d*i-1) ∧
    p-k-2*i ≤ 2*d-2 ∧ d-1 ≤ d+d*i ∧
    p-k-2*i ≤ 2*(d+d*i) := by
  have hdi : 0 ≤ d*i := Int.mul_nonneg (by omega) (by omega)
  omega

theorem lineLow (u l m a i : Int)
    (h : u+1 ≤ l ∧ m ≤ u-2 ∧ a ≤ 2 ∧ i ≤ a+1) :
    u-1 ≤ l-i+1 ∧ m < l-i+1 ∧ m+a+1 < u+2 := by
  omega

theorem markedParams (d c g j b s : Int)
    (h : 6 ≤ d ∧ c ≤ d-4 ∧ 0 ≤ j ∧ j ≤ g ∧ g ≤ c ∧ b ≤ d-1 ∧ s = 2*d+2+c-g) :
    s ≤ 3*d-2 ∧ 1 ≤ s-2*j ∧ (s-2*j)+3*j ≤ 3*d-2 ∧
    d < s-b ∧ 4 ≤ s-2*b ∧ (b ≤ d-2 → 6 ≤ s-2*b) := by
  omega

theorem planeDuality (d j k v : Int)
    (h : 6 ≤ d ∧ 1 ≤ j ∧ j ≤ d-4 ∧ k+3*j ≤ 3*d-2 ∧ 1 ≤ v ∧ v ≤ 2) :
    (d-2)*(d-1)/2+3*j+1+v ≤ (d+1)*(d+2)/2-1-k+v ∧
    (j-2+v)*(j-1+v)/2 < (d-2)*(d-1)/2+3*j+1+v := by
  have hd1 := two_mul_consec (d + 1) (d + 2) (by omega)
  have hd2 := two_mul_consec (d - 2) (d - 1) (by omega)
  have hjv := two_mul_consec (j - 2 + v) (j - 1 + v) (by omega)
  have hdiff : (d + 1) * (d + 2) - (d - 2) * (d - 1) = 6 * d := by grind
  have hprod : 0 ≤ (d - j - v) * (d + j + v - 3) :=
    Int.mul_nonneg (by omega) (by omega)
  have hcmp : (d - 2) * (d - 1) - (j - 2 + v) * (j - 1 + v) =
      (d - j - v) * (d + j + v - 3) := by grind
  omega

theorem planeInterp (d j k a : Int)
    (h : 6 ≤ d ∧ 1 ≤ j ∧ j ≤ d-4 ∧ k+3*j ≤ 3*d-2 ∧ a = d-j) :
    (j = 1 → (d+1)*(d+2)/2-4-k-(d-2)*(d-1)/2 = 3*d-4-k ∧ 1 ≤ 3*d-4-k) ∧
    (2 ≤ j → j*(j-1)/2+j*a+a*a = (d-2)*(d-1)/2+j-2+(a+1)*(a+2)/2 ∧
      (d-2)*(d-1)/2+j ≤ (d+1)*(d+2)/2-2*j-2-k ∧
      (d-2)*(d-1)/2+j-2 < (d-2)*(d-1)/2+j) := by
  have hd1 := two_mul_consec (d + 1) (d + 2) (by omega)
  have hd2 := two_mul_consec (d - 2) (d - 1) (by omega)
  have hj := two_mul_consec j (j - 1) (by omega)
  have ha := two_mul_consec (a + 1) (a + 2) (by omega)
  have hdiff : (d + 1) * (d + 2) - (d - 2) * (d - 1) = 6 * d := by grind
  have hpts : j * (j - 1) + 2 * (j * a + a * a) =
      (d - 2) * (d - 1) + 2 * (j - 2) + (a + 1) * (a + 2) := by grind
  omega

theorem separating (d c g b p s i k : Int)
    (h : 2*g ≤ d+3 ∧ g ≤ c ∧ d ≤ b ∧ 1 ≤ p ∧ s = 2*d+2+c-g) :
    2-i ≤ s-i-2*d ∧ d+2 ≤ (b+i)+(s-i-2*d) ∧
    2*g+k < d+2+p+k+1 := by
  omega

theorem exceptionalTail (d a' b s i : Int)
    (h : 0 ≤ i ∧ d-1 ≤ b ∧ b ≤ a' ∧ s = 2*d+2 ∧ a'+b = s-i) :
    i ≤ 4 ∧ d+1 ≤ a'+i ∧ (s-i-d-b)+(b+i) = d+2 ∧
    s+2 < 2*(d+3) ∧ s+4 = 2*(d+3) := by
  omega

end Veronese

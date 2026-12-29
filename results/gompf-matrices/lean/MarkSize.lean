import Total
namespace Gompf.Gram
namespace Ratio

variable {a b n m M d e t z w u p q y l : Int}

def term (a n p q : Int) := (a*n+p)*p+a*(p+q+a)

theorem term_nn (ha : 0 < a) (hn : 0 < n) (hp : 0 < p) (hq : 0 < q) :
    0 ≤ term a n p q := by
  have := Int.mul_pos ha hn
  exact Int.add_nonneg (Int.mul_nonneg (by omega) (by omega)) (Int.mul_nonneg (by omega) (by omega))

theorem multiply (ha : 0 < a) (hn : 0 < n) (hm : 0 < m) (hM : 0 < M)
    (hd : 0 < d) (hw : 0 ≤ w) (l : d*z ≤ term a n (m+a) (M+a))
    (r : d*w ≤ term a n (M+a) (m+a)) (pr : a*e ≤ z*w+b*b) :
    a*e*(d*d) ≤ expand a b (total m M a) (prod m M a) n d := by
  have k := Int.mul_le_mul l r (Int.mul_nonneg (Int.le_of_lt hd) hw)
    (term_nn ha hn (by omega) (by omega))
  have v := Int.mul_le_mul_of_nonneg_right pr (Int.le_of_lt (Int.mul_pos hd hd))
  have g := Int.mul_nonneg (Int.le_of_lt ha)
    (Int.mul_nonneg (by omega : 0 ≤ m+M+3*a)
      (Int.mul_nonneg (by omega : 0 ≤ m+a) (by omega : 0 ≤ M+a)))
  have g' := Int.mul_nonneg (Int.le_of_lt ha)
    (Int.mul_nonneg (by omega : 0 ≤ m+M+3*a)
      (Int.mul_nonneg (by omega : 0 ≤ a) (by omega : 0 ≤ 2*m+2*M+5*a)))
  have g₁ := Int.mul_nonneg (Int.le_of_lt (Int.mul_pos (Int.mul_pos ha ha) hn))
    (Int.mul_nonneg (by omega : 0 ≤ m+a) (by omega : 0 ≤ M+a))
  have g₂ := Int.mul_nonneg (Int.le_of_lt (Int.mul_pos (Int.mul_pos ha ha) (Int.mul_pos ha hn)))
    (by omega : 0 ≤ m+M+3*a)
  unfold term at k
  unfold expand total prod
  grind only

theorem size_le (ha : 0 < a) (hn : 0 < n) (hm : 0 < m) (hd : 0 < d)
    (sh : Pair.Shape n a m d t) (ts : threshold n ≤ 100*t) :
    threshold n*d ≤ size a m n := by
  obtain ⟨p,_,_,le,_,hi⟩ := sh.bound
  have x := Int.mul_le_mul_of_nonneg_right ts (Int.le_of_lt hd)
  have y := Int.mul_le_mul_of_nonneg_left le
    (Int.mul_nonneg (Int.le_of_lt hm) (show 0 ≤ a*n+m+err a by
      have := Int.mul_pos ha hn; have := err_nn ha; omega))
  unfold size; unfold err at *
  grind only

theorem term_le (hn : 70 ≤ n) (hd : 0 < d) (ha : mag a = 1) (hb : mag b = 1)
    (hl : 1 ≤ l ∧ l ≤ 4) (hm : mag p ≤ m + mag y) (hM : mag q ≤ M + mag y)
    (eq : d*z = a*y*p*(n-l)-p*p+y*(p+q)+b*y*y) :
    d*mag z ≤ term (mag y) n (m+mag y) (M+mag y) := by
  have e : mag (d*z) ≤ mag (a*y*p*(n-l))+mag (p*p)+mag (y*(p+q))+mag (b*y*y) := by
    rw [eq]; unfold mag; omega
  simp only [mag_mul,ha,hb,mag_pos (Int.le_of_lt hd),mag_pos (show 0 ≤ n-l by omega),
    Int.one_mul] at e
  have g := Int.mul_le_mul_of_nonneg_left (mag_add p q) (mag_ge y)
  have w := Int.mul_le_mul_of_nonneg_left (Int.add_le_add hm hM) (mag_ge y)
  have i := Int.mul_le_mul hm hm (mag_ge p) (Int.le_trans (mag_ge p) hm)
  have j := Int.mul_le_mul (Int.mul_le_mul_of_nonneg_left hm (mag_ge y))
    (show n-l ≤ n by omega) (by omega) (Int.mul_nonneg (mag_ge y) (Int.le_trans (mag_ge p) hm))
  unfold term
  grind only
end Ratio
namespace Ratio

variable {a b m M d n e z w : Int}
theorem ordered (hn : 70 ≤ n) (hd : 2*n-5 ≤ d) (ha : 0 < a) (hb : 0 < b)
    (ab : a*b ≤ 4) (hm : 0 < m) (hi : m ≤ M) (pr : m*M ≤ b*d+a*a)
    (sz : threshold n*d ≤ size a m n)
    (hw : 0 ≤ w) (l : d*z ≤ term a n (m+a) (M+a)) (r : d*w ≤ term a n (M+a) (m+a))
    (zw : a*e ≤ z*w+b*b) : 100*e ≤ cutoff n*n := by
  obtain ⟨u,hu,hun,bd,le,eq,cert⟩ := certified ha hb ab hn
  have pd : 0 < d := by omega
  rw [← eq]
  exact line_bound ha hb hm hi hu hun hd bd
    (Int.le_trans (Int.mul_le_mul_of_nonneg_right le (Int.le_of_lt pd)) sz) pr
    (multiply ha (by omega) hm (by omega) pd hw l r zw) cert

variable {i j l p q y k : Int}

theorem shear_bound (s : Shear n d e i j l y k p q z w)
    (hn : 70 ≤ n) (hd : 2*n-5 ≤ d)
    (lo : 1 ≤ mag (y*k)) (hi : mag (y*k) ≤ 4)
    (ts : Tests (threshold n) i j y k p q z w)
    (hp : p ≠ 0) (hq : q ≠ 0) (hu : p+i*j*y ≠ 0) (hv : q+i*j*y ≠ 0) :
    100*mag e ≤ cutoff n*n := by
  have hy : y ≠ 0 := by intro eq; simp [eq,mag] at lo
  have hk : k ≠ 0 := by intro eq; simp [eq,mag] at lo
  have ha : 0 < mag y := mag_ne hy
  have hb : 0 < mag k := mag_ne hk
  have hm : 0 < mag (p+i*j*y) := mag_ne hu
  have hM : 0 < mag (q+i*j*y) := mag_ne hv
  have pd : 0 < d := by omega
  have pn : 0 < n := by omega
  have ai : mag i = 1 := by have := s.sa; unfold mag; omega
  have bj : mag j = 1 := by have := s.sb; unfold mag; omega
  have sg : mag (i*j*y) = mag y := by rw [mag_mul,mag_mul,ai,bj]; simp
  have mp : mag p ≤ mag (p+i*j*y)+mag y := by unfold mag at sg ⊢; omega
  have mq : mag q ≤ mag (q+i*j*y)+mag y := by unfold mag at sg ⊢; omega
  have l₁ := term_le hn pd ai bj (by have := s.sl; omega) mp mq (s.left hk)
  have l₂ := term_le hn pd bj (show mag (-i) = 1 by unfold mag at ai ⊢; omega)
    (by have := s.sl; omega) mq mp (show d*(w+i*j*k) =
      j*y*q*(n-(l+1))-q*q+y*(q+p)+(-i)*y*y by rw [s.right hk]; grind only)
  have zw : mag y*mag e ≤ mag (z+i*j*k)*mag (w+i*j*k)+mag k*mag k := by
    rw [← mag_mul,← mag_mul,← mag_mul,Int.mul_comm (z+i*j*k),s.reverse.uv]
    unfold mag; omega
  have pr : mag (p+i*j*y)*mag (q+i*j*y) ≤ mag k*d+mag y*mag y := by
    rw [← mag_mul,s.uv,← mag_mul]
    have g := mag_add (k*d) (y*y)
    rw [mag_mul k,mag_pos (Int.le_of_lt pd)] at g
    exact g
  rw [mag_mul] at hi
  by_cases h : mag (p+i*j*y) ≤ mag (q+i*j*y)
  · have sh := s.shapeLeft (by omega) hk hp hu
    rw [mag_pos (Int.le_of_lt pd)] at sh
    exact ordered hn hd ha hb hi hm h pr (size_le ha pn hm pd sh ts.1) (mag_ge _) l₁ l₂ zw
  · have sh := s.shapeRight (by omega) hk hq hv
    rw [mag_pos (Int.le_of_lt pd)] at sh
    rw [Int.mul_comm (mag (z+i*j*k))] at zw
    rw [Int.mul_comm (mag (p+i*j*y))] at pr
    exact ordered hn hd ha hb hi hM (by omega) pr (size_le ha pn hM pd sh ts.2) (mag_ge _) l₂ l₁ zw

end Ratio

theorem markBound : MarkBound := by
  intro n d e y P Q R i j k l hn hd D ns sel lo hi
  have h₀ : 1200000 ≤ d*threshold n := by
    have h : 9635 ≤ threshold n := by unfold threshold; split <;> omega
    have g := Int.mul_le_mul (show 135 ≤ d by omega) h (by decide) (by omega)
    omega
  have ns' : Norms n 1 1200000 y P Q R :=
    ⟨Int.le_trans h₀ ns.1,Int.le_trans h₀ ns.2.1,Int.le_trans h₀ ns.2.2⟩
  have hl : l ≠ 0 := by intro eq; simp [eq,mag] at lo
  obtain ⟨⟨p,p'⟩,⟨q,q'⟩,⟨r,r'⟩⟩ := nonzero (by decide) (small_y hl (by omega)) ns'
  rcases sel with rfl|rfl|rfl
  · apply Ratio.shear_bound (rowP D) hn hd lo hi (testsP D ns) <;> omega
  · have g : mag (y*(-l)) = mag (y*l) := by rw [Int.mul_neg]; unfold mag; omega
    rw [← g] at lo hi
    apply Ratio.shear_bound (rowQ D) hn hd lo hi (testsQ D ns) <;> omega
  · apply Ratio.shear_bound (rowR D) hn hd lo hi (testsR D ns) <;> omega

theorem largeMark {p : M} {f : Flag} (ha : Has p f) (hn : 70 ≤ N p)
    (du : Dual p) (hd : h p ≤ f.d) (mk : Mark f) : Witness p :=
  largeMark_of_bound markBound ha hn du hd mk

#print axioms largeMark

end Gompf.Gram

import Norm
namespace Gompf.Gram

structure Divided (n d e y P Q R i j k : Int) : Prop where
  positive : 0 < d
  sum : P+Q+R = (n-1)*y
  iEq : i*d = I y Q R
  jEq : j*d = J y P R
  kEq : k*d = K y P Q
  eEq : y*e = i*j+i*k+j*k

variable {n d e y P Q R i j k B : Int}

def Tests (B a b y k p q z w : Int) :=
  B ≤ 100*mag ((p+a*b*y)*(z+a*b*k)-y*k) ∧
  B ≤ 100*mag ((q+a*b*y)*(w+a*b*k)-y*k)

theorem of_norm {x t : Int} (hd : 0 < d) (h : d*B ≤ 100*mag x)
    (et : d*t = x ∨ d*t = -x) : B ≤ 100*mag t := by
  have eq : mag (d*t) = mag x := by unfold mag; omega
  rw [mag_convert d t (Int.le_of_lt hd)] at eq
  rw [←eq] at h
  apply Int.le_of_mul_le_mul_left _ hd
  grind only

theorem rowR (D : Divided n d e y P Q R i j k) :
    Shear n d e 1 1 3 y k (P-y) (Q-y) j i := by
  obtain ⟨hd,hs,h₁,h₂,h₃,he⟩ := D
  unfold I at h₁
  unfold J at h₂
  unfold K at h₃
  refine ⟨by decide,by decide,by decide,by grind only,by grind only,?_,?_⟩
  all_goals
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hd)
    grind only

theorem testsR (D : Divided n d e y P Q R i j k) (h : Norms n d B y P Q R) :
    Tests B 1 1 y k (P-y) (Q-y) j i := by
  obtain ⟨hd,hs,h₁,h₂,h₃,he⟩ := D
  unfold I at h₁
  unfold J at h₂
  unfold K at h₃
  refine ⟨of_norm hd h.1 (.inr ?_),of_norm hd h.2.1 (.inr ?_)⟩
  all_goals unfold cubic; grind only

theorem rowP (D : Divided n d e y P Q R i j k) :
    Shear n d e (-1) (-1) 1 y i (-Q) (-R) k j := by
  obtain ⟨hd,hs,h₁,h₂,h₃,he⟩ := D
  unfold I at h₁
  unfold J at h₂
  unfold K at h₃
  refine ⟨by decide,by decide,by decide,by grind only,by grind only,?_,?_⟩
  all_goals
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hd)
    grind only

theorem testsP (D : Divided n d e y P Q R i j k) (h : Norms n d B y P Q R) :
    Tests B (-1) (-1) y i (-Q) (-R) k j := by
  obtain ⟨hd,hs,h₁,h₂,h₃,he⟩ := D
  unfold I at h₁
  unfold J at h₂
  unfold K at h₃
  refine ⟨of_norm hd h.2.1 (.inl ?_),of_norm hd h.2.2 (.inl ?_)⟩
  all_goals unfold cubic; grind only

theorem rowQ (D : Divided n d e y P Q R i j k) :
    Shear n d e 1 (-1) 2 y (-j) P (y-R) k i := by
  obtain ⟨hd,hs,h₁,h₂,h₃,he⟩ := D
  unfold I at h₁
  unfold J at h₂
  unfold K at h₃
  refine ⟨by decide,by decide,by decide,by grind only,by grind only,?_,?_⟩
  all_goals
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hd)
    grind only

theorem testsQ (D : Divided n d e y P Q R i j k) (h : Norms n d B y P Q R) :
    Tests B 1 (-1) y (-j) P (y-R) k i := by
  obtain ⟨hd,hs,h₁,h₂,h₃,he⟩ := D
  unfold I at h₁
  unfold J at h₂
  unfold K at h₃
  refine ⟨of_norm hd h.1 (.inr ?_),of_norm hd h.2.2 (.inl ?_)⟩
  all_goals unfold cubic; grind only


theorem factors {a b c t : Int} (hd : 0 < d) (hy : mag y ≤ 18)
    (hb : 1200000 ≤ B) (h : d*B ≤ 100*mag (cubic a b c t y))
    (s₀ : c = 1 ∨ c = -1) (s₁ : 1-a+b-c = 1 ∨ 1-a+b-c = -1) :
    t ≠ 0 ∧ t-y ≠ 0 := by
  have h₁ := Int.mul_le_mul_of_nonneg_right hy (mag_ge y)
  have h₂ := Int.mul_le_mul_of_nonneg_right h₁ (mag_ge y)
  have mn := Int.mul_le_mul_of_nonneg_right (show 1 ≤ d by omega) (show 0 ≤ B by omega)
  have sz : 5832 < mag (cubic a b c t y) := by omega
  have bad : cubic a b c t y = y*y*y ∨ cubic a b c t y = -(y*y*y) → False := by
    intro z
    have e : mag (cubic a b c t y) = mag (y*y*y) := by unfold mag; omega
    rw [e,mag_mul,mag_mul] at sz
    grind only
  constructor
  · intro e
    apply bad
    unfold cubic
    grind only
  · intro e
    apply bad
    unfold cubic
    have f : cubic a b c t y = (1-a+b-c)*y*y*y := by unfold cubic; grind only
    unfold cubic at f
    rcases s₁ with z|z <;> rw [z] at f <;> grind only

theorem nonzero (hd : 0 < d) (hy : mag y ≤ 18) (h : Norms n d 1200000 y P Q R) :
    (P ≠ 0 ∧ P-y ≠ 0) ∧ (Q ≠ 0 ∧ Q-y ≠ 0) ∧ (R ≠ 0 ∧ R-y ≠ 0) := by
  exact ⟨factors hd hy (by decide) h.1 (by decide) (by omega),
    factors hd hy (by decide) h.2.1 (by decide) (by omega),
    factors hd hy (by decide) h.2.2 (by decide) (by omega)⟩


theorem no_row {a b l p q z w : Int} (s : Shear n d e a b l y k p q z w)
    (hn : 30000 ≤ n) (hd : 0 < d) (cap : d ≤ 2*n) (he : 100*mag e ≤ 218*n)
    (lo : 5 ≤ mag (y*k)) (hi : mag (y*k) ≤ 18) (step : 3000*mag (y*k) ≤ d)
    (ts : Tests 1200000 a b y k p q z w)
    (hp : p ≠ 0) (hq : q ≠ 0) (hu : p+a*b*y ≠ 0) (hv : q+a*b*y ≠ 0) : False := by
  have e₀ := mag_pos (Int.le_of_lt hd)
  obtain ⟨t₁,t₂⟩ := ts
  exact s.noPair hn (by omega) he lo hi (by omega) hp hq hu hv (by omega) (by omega)

theorem small_y {l : Int} (hl : l ≠ 0) (hi : mag (y*l) ≤ 18) :
    mag y ≤ 18 := by
  rw [mag_mul] at hi
  have g := Int.mul_le_mul_of_nonneg_left (mag_ne hl) (mag_ge y)
  omega

def Residues (f : Flag) (y P Q R : Int) :=
  f.d ∣ P-f.r*y ∧ f.d ∣ f.r*Q-y ∧ f.d ∣ (1-f.r)*R-y

theorem large_product {f : Flag} {l : Int} (D : Divided n f.d e y P Q R i j k)
    (hg : Residues f y P Q R) (no : ¬Mark f)
    (nz : y ≠ 0 ∧ i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0) (sel : l = i ∨ l = -j ∨ l = k) :
    5 ≤ mag (y*l) := by
  have fail : ∀ m, (I y Q R = m*f.d ∨ J y P R = m*f.d ∨ K y P Q = m*f.d) →
      m ≠ 0 → 5 ≤ mag (y*m) := by
    intro m a b
    have p := mag_ne (Int.mul_ne_zero nz.1 b)
    by_cases h : mag (y*m) ≤ 4
    · exact False.elim (no ⟨y,P,Q,R,m,⟨hg.1,hg.2.1,hg.2.2,a⟩,p,h⟩)
    omega
  rcases sel with rfl|rfl|rfl
  · exact fail _ (.inl D.iEq.symm) nz.2.1
  · rw [Int.mul_neg, show mag (-(y*j)) = mag (y*j) by unfold mag; omega]
    exact fail _ (.inr (.inl D.jEq.symm)) nz.2.2.1
  · exact fail _ (.inr (.inr D.kEq.symm)) nz.2.2.2

theorem no_choice {f : Flag} {l : Int} (D : Divided n f.d e y P Q R i j k)
    (hn : 30000 ≤ n) (cap : f.d ≤ 2*n) (he : 100*mag e ≤ 218*n)
    (hg : Residues f y P Q R) (no : ¬Mark f)
    (nz : y ≠ 0 ∧ i ≠ 0 ∧ j ≠ 0 ∧ k ≠ 0) (h : Norms n f.d 1200000 y P Q R)
    (sel : l = i ∨ l = -j ∨ l = k)
    (hi : mag (y*l) ≤ 18) (step : 3000*mag (y*l) ≤ f.d) : False := by
  have lo := large_product D hg no nz sel
  have hy := small_y (by omega : l ≠ 0) hi
  obtain ⟨⟨p,p'⟩,⟨q,q'⟩,⟨r,r'⟩⟩ := nonzero D.positive hy h
  rcases sel with rfl|rfl|rfl
  · apply no_row (rowP D) hn D.positive cap he lo hi step (testsP D h) <;> omega
  · apply no_row (rowQ D) hn D.positive cap he lo hi step (testsQ D h) <;> omega
  · apply no_row (rowR D) hn D.positive cap he lo hi step (testsR D h) <;> omega

#print axioms no_choice

end Gompf.Gram

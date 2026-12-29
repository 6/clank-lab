import Shape
namespace Gompf.Gram

def t (n P R : Int) := (n-1)*P-R
def u (n y Q R : Int) := (n-2)*Q-R-y
def v (n y Q R : Int) := (n-3)*R-Q+y
def gram (n y P Q R : Int) : M :=
  ⟨⟨t n P R,y,R-y⟩,⟨y,u n y Q R,Q+R⟩,⟨R-y,Q+R,v n y Q R⟩⟩

variable {n y P Q R : Int}

theorem first (sum : P+Q+R = (n-1)*y) :
    u n y Q R * v n y Q R - (n-2)*(n-1)*I y Q R =
      R*R+Q*R+(n-1)*y*Q-(n-2)*y*R-y*y+(n-2)*P*(Q+R) := by
  rw [show P = (n-1)*y-Q-R by omega]
  unfold u v I
  grind only

theorem second (sum : P+Q+R = (n-1)*y) :
    t n P R * v n y Q R - (n-1)*(n-2)*J y P R =
      (R-y)*(R-y)-P*(R-y)-y*v n y Q R-(n-1)*Q*(P-(R-y)) := by
  rw [show Q = (n-1)*y-P-R by omega]
  unfold t v J
  grind only

theorem third (sum : P+Q+R = (n-1)*y) :
    t n P R * u n y Q R - n*(n-3)*K y P Q =
      -(Q-y)*(Q-y)+(P-y)*(Q-y)+2*y*u n y Q R-n*R*(P+Q-2*y) := by
  rw [show R = (n-1)*y-P-Q by omega]
  unfold t u K
  grind only

theorem determinant (sum : P+Q+R = (n-1)*y) :
    y * det (gram n y P Q R) =
      (n-1)*(n-1)*(I y Q R*J y P R+I y Q R*K y P Q+J y P R*K y P Q) := by
  rw [show R = (n-1)*y-P-Q by omega]
  simp only [det,gram,dot,cross,t,u,v,I,J,K]
  grind only


def biggest (a b c : Int) := max (mag a) (max (mag b) (mag c))
def size (a b c : Int) := mag a + mag b + mag c

structure Bounds (n y P Q R : Int) : Prop where
  high : 30000 ≤ n
  sum : P+Q+R = (n-1)*y
  cmpT : biggest (t n P R) (u n y Q R) (v n y Q R) ≤ (n+7)*mag (t n P R)
  cmpU : biggest (t n P R) (u n y Q R) (v n y Q R) ≤ (n+7)*mag (u n y Q R)
  cmpV : biggest (t n P R) (u n y Q R) (v n y Q R) ≤ (n+7)*mag (v n y Q R)

theorem big_nn (a b c : Int) : 0 ≤ biggest a b c := by unfold biggest mag; omega

theorem mag_convert (n a : Int) (hn : 0 ≤ n) : mag (n*a) = n*mag a := by
  rw [mag_mul,mag_pos hn]

theorem base_y_bound (hn : 70 ≤ n) (sum : P+Q+R = (n-1)*y) :
    (n-1)*mag y ≤ size P Q R ∧ n*mag y ≤ 4 * biggest P Q R ∧
    mag y ≤ biggest P Q R := by
  have e := mag_convert (n-1) y (by omega)
  rw [←sum] at e
  have h := Int.mul_le_mul_of_nonneg_right (show 4 ≤ n-1 by omega) (mag_ge y)
  have g : size P Q R ≤ 3 * biggest P Q R := by unfold size biggest; omega
  have j : mag (P+Q+R) ≤ size P Q R := by unfold size mag; omega
  have hy := mag_ge y
  simp only [Int.sub_mul,Int.one_mul] at *
  omega

theorem y_bound (hn : 30000 ≤ n) (sum : P+Q+R = (n-1)*y) :
    (n-1)*mag y ≤ size P Q R ∧ n*mag y ≤ 4 * biggest P Q R ∧
    mag y ≤ biggest P Q R :=
  base_y_bound (by omega) sum

theorem base_diag_bounds (hn : 70 ≤ n) (sum : P+Q+R = (n-1)*y) :
    (n-5)*biggest P Q R ≤ biggest (t n P R) (u n y Q R) (v n y Q R) ∧
    (n-6)*size P Q R ≤ size (t n P R) (u n y Q R) (v n y Q R) := by
  have p : (n-1)*mag P ≤ mag (t n P R) + mag R := by
    rw [←mag_convert _ _ (by omega)]; unfold t mag; omega
  have q : (n-2)*mag Q ≤ mag (u n y Q R) + mag R + mag y := by
    rw [←mag_convert _ _ (by omega)]; unfold u mag; omega
  have r : (n-3)*mag R ≤ mag (v n y Q R) + mag Q + mag y := by
    rw [←mag_convert _ _ (by omega)]; unfold v mag; omega
  have h := (base_y_bound hn sum).2.2
  have yy := Int.mul_le_mul_of_nonneg_right (show 2 ≤ n-1 by omega) (mag_ge y)
  have ys := (base_y_bound hn sum).1
  have hp := mag_ge P
  have hq := mag_ge Q
  have hr := mag_ge R
  constructor
  · have tr : biggest P Q R = mag P ∨ biggest P Q R = mag Q ∨ biggest P Q R = mag R := by
      unfold biggest; omega
    rcases tr with e|e|e <;> rw [e] <;> unfold biggest at * <;>
      simp only [Int.sub_mul,Int.one_mul] at * <;> omega
  · unfold size at *
    grind only


theorem diag_bounds (hn : 30000 ≤ n) (sum : P+Q+R = (n-1)*y) :
    (n-5)*biggest P Q R ≤ biggest (t n P R) (u n y Q R) (v n y Q R) ∧
    (n-6)*size P Q R ≤ size (t n P R) (u n y Q R) (v n y Q R) :=
  base_diag_bounds (by omega) sum

variable {A B C M₀ F x : Int}

theorem base_size_pair (hn : 70 ≤ n) (hM : 0 ≤ M₀)
    (hm : (n-5)*M₀ ≤ A) (hy : n*mag y ≤ 4*M₀)
    (hb : A ≤ (n+7)*B) (hc : A ≤ (n+7)*C) :
    n*mag y ≤ 3*(B+C) := by
  have h := Int.mul_le_mul_of_nonneg_right (show 2*(n+7) ≤ 3*(n-5) by omega) hM
  have g := Int.mul_le_mul_of_nonneg_left hy (show 0 ≤ n+7 by omega)
  apply Int.le_of_mul_le_mul_left _ (show 0 < n+7 by omega)
  grind only

theorem size_pair (hn : 30000 ≤ n) (hM : 0 ≤ M₀)
    (hm : (n-5)*M₀ ≤ A) (hy : n*mag y ≤ 4*M₀)
    (hb : A ≤ (n+7)*B) (hc : A ≤ (n+7)*C) :
    n*mag y ≤ 3*(B+C) :=
  base_size_pair (by omega) hM hm hy hb hc

theorem F_bound (hn : 30000 ≤ n)
    (hy : n*mag y ≤ 3*(B+C)) (hf : (n-6)*F ≤ B+C+4*mag y) (f0 : 0 ≤ F) :
    1000*n*F ≤ 1001*(B+C) := by
  have p := Int.mul_le_mul_of_nonneg_right hn (mag_ge y)
  have q := Int.mul_le_mul_of_nonneg_right hn f0
  grind only

theorem off_bound (hn : 30000 ≤ n) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hbc : B ≤ (n+7)*C) (hcb : C ≤ (n+7)*B) (hx : n*mag x ≤ 3*(B+C)) :
    3000*x*x ≤ B*C := by
  have rat : (B+C)*(B+C) ≤ (n+10)*B*C := by
    rcases Int.le_total B C with h|h
    · have t := Int.mul_le_mul_of_nonneg_right h hb
      have u := Int.mul_le_mul_of_nonneg_right hcb hc
      grind only
    · have t := Int.mul_le_mul_of_nonneg_right h hc
      have u := Int.mul_le_mul_of_nonneg_right hbc hb
      grind only
  have num : 27000*(n+10) ≤ n*n := by
    have t := Int.mul_le_mul_of_nonneg_right hn (show 0 ≤ n by omega)
    grind only
  have g := Int.mul_le_mul_of_nonneg_right num (Int.mul_nonneg hb hc)
  have p := Int.mul_le_mul_of_nonneg_left hx (Int.mul_nonneg (show 0 ≤ n by omega) (mag_ge x))
  have q := Int.mul_le_mul_of_nonneg_right hx (show 0 ≤ 3*(B+C) by omega)
  have e := mag_square x
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos (show 0 < n by omega) (show 0 < n by omega))
  grind only


theorem sq_nn (x : Int) : 0 ≤ x*x := by
  rw [mag_square]; exact Int.mul_nonneg (mag_ge x) (mag_ge x)

theorem det_bound {a b c X Y Z : Int}
    (hx : 3000*X*X ≤ mag b*mag c)
    (hy : 3000*Y*Y ≤ mag a*mag c)
    (hz : 3000*Z*Z ≤ mag a*mag b) :
    998*mag a*mag b*mag c ≤ 1000*mag (det ⟨⟨a,Z,Y⟩,⟨Z,b,X⟩,⟨Y,X,c⟩⟩) := by
  have ha := mag_ge a
  have hb := mag_ge b
  have hc := mag_ge c
  have cross_bound : 3000*mag (2*X*Y*Z) ≤ mag a*mag b*mag c := by
    have t := Int.mul_le_mul_of_nonneg_right hx
      (Int.mul_nonneg (sq_nn Y) (sq_nn Z))
    have u := Int.mul_le_mul_of_nonneg_right hy
      (Int.mul_nonneg (Int.mul_nonneg hb hc) (sq_nn Z))
    have w := Int.mul_le_mul_of_nonneg_right hz
      (Int.mul_nonneg (Int.mul_nonneg hb hc) (Int.mul_nonneg ha hc))
    have z := Int.mul_nonneg (sq_nn X)
      (Int.mul_nonneg (sq_nn Y) (sq_nn Z))
    have e := mag_square (2*X*Y*Z)
    apply Pair.sq_le (Int.mul_nonneg (Int.mul_nonneg ha hb) hc)
    grind only
  have e : det ⟨⟨a,Z,Y⟩,⟨Z,b,X⟩,⟨Y,X,c⟩⟩ =
      a*b*c+2*X*Y*Z-a*(X*X)-b*(Y*Y)-c*(Z*Z) := by
    unfold det dot cross
    grind only
  have tri : ∀ s t u v w : Int, mag s ≤ mag (s+t-u-v-w)+mag t+mag u+mag v+mag w := by
    intros; unfold mag; omega
  have l := tri (a*b*c) (2*X*Y*Z) (a*(X*X)) (b*(Y*Y)) (c*(Z*Z))
  rw [mag_mul (a*b),mag_mul a b,mag_mul a _,mag_mul b _,mag_mul c _,
      mag_pos (sq_nn X),mag_pos (sq_nn Y),
      mag_pos (sq_nn Z)] at l
  rw [e]
  have t := Int.mul_le_mul_of_nonneg_right hx ha
  have u := Int.mul_le_mul_of_nonneg_right hy hb
  have w := Int.mul_le_mul_of_nonneg_right hz hc
  have z := Int.mul_nonneg (Int.mul_nonneg ha hb) hc
  grind only


theorem room {a b c j k : Int}
    (hn : 30000 ≤ n) (hy : n*mag y ≤ 3*(mag b+mag c))
    (j₁ : mag (n*j-b) ≤ 3*mag j+mag k+2*mag y)
    (j₂ : mag (n*k-c) ≤ 3*mag k+mag j+2*mag y)
    (ha : mag a ≤ mag j+mag k ∨ a = y) :
    1000*n*(mag j+mag k) ≤ 1001*(mag b+mag c) ∧
    n*mag a ≤ 3*(mag b+mag c) := by
  have hj : n*mag j ≤ mag (n*j-b)+mag b := by
    rw [←mag_convert _ _ (by omega)]; unfold mag; omega
  have hk : n*mag k ≤ mag (n*k-c)+mag c := by
    rw [←mag_convert _ _ (by omega)]; unfold mag; omega
  have nn := Int.add_nonneg (mag_ge j) (mag_ge k)
  have t := F_bound hn hy (F:=mag j+mag k) (by grind only) nn
  refine ⟨t,?_⟩
  rcases ha with h|h
  · have p := Int.mul_le_mul_of_nonneg_left h (show 0 ≤ n by omega)
    have s := Int.add_nonneg (mag_ge b) (mag_ge c)
    grind only
  · exact h.symm ▸ hy

def fit (n b c a j k : Int) :=
    1000*n*(mag j+mag k) ≤ 1001*(mag b+mag c) ∧ 3000*a*a ≤ mag b*mag c

theorem fit_of {a b c j k : Int}
    (hn : 30000 ≤ n) (hM : 0 ≤ M₀)
    (hm : (n-5)*M₀ ≤ A) (hy : n*mag y ≤ 4*M₀)
    (hb : A ≤ (n+7)*mag b) (hc : A ≤ (n+7)*mag c)
    (bl : mag b ≤ A) (cl : mag c ≤ A)
    (j₁ : mag (n*j-b) ≤ 3*mag j+mag k+2*mag y)
    (j₂ : mag (n*k-c) ≤ 3*mag k+mag j+2*mag y)
    (ha : mag a ≤ mag j+mag k ∨ a = y) :
    fit n b c a j k := by
  have r := room hn (size_pair hn hM hm hy hb hc) j₁ j₂ ha
  exact ⟨r.1,off_bound hn (mag_ge b) (mag_ge c) (Int.le_trans bl hc)
    (Int.le_trans cl hb) r.2⟩


theorem Bounds.allFit (h : Bounds n y P Q R) :
    fit n (u n y Q R) (v n y Q R) (Q+R) Q R ∧
    fit n (t n P R) (v n y Q R) (R-y) P (R-y) ∧
    fit n (t n P R) (u n y Q R) y (P-y) (Q-y) := by
  have hm := (diag_bounds h.high h.sum).1
  have hy := (y_bound h.high h.sum).2.1
  have hn := h.high
  have hs := h.sum
  have t₀ : mag (t n P R) ≤ biggest (t n P R) (u n y Q R) (v n y Q R) := by
    unfold biggest; omega
  have u₀ : mag (u n y Q R) ≤ biggest (t n P R) (u n y Q R) (v n y Q R) := by
    unfold biggest; omega
  have v₀ : mag (v n y Q R) ≤ biggest (t n P R) (u n y Q R) (v n y Q R) := by
    unfold biggest; omega
  refine ⟨fit_of hn (big_nn ..) hm hy h.cmpU h.cmpV u₀ v₀ ?_ ?_ (.inl (mag_add ..)),
    fit_of hn (big_nn ..) hm hy h.cmpT h.cmpV t₀ v₀ ?_ ?_ (.inl (by have := mag_ge P; omega)),
    fit_of hn (big_nn ..) hm hy h.cmpT h.cmpU t₀ u₀ ?_ ?_ (.inr rfl)⟩
  · rw [show n*Q-u n y Q R = 2*Q+R+y by unfold u; grind only]; unfold mag; omega
  · rw [show n*R-v n y Q R = 3*R+Q-y by unfold v; grind only]; unfold mag; omega
  · rw [show n*P-t n P R = P+R by unfold t; grind only]; unfold mag; omega
  · rw [show n*(R-y)-v n y Q R = 2*(R-y)-P by unfold v; grind only]; unfold mag; omega
  · rw [show n*(P-y)-t n P R = -(Q-y)-2*y by unfold t; grind only]; unfold mag; omega
  · rw [show n*(Q-y)-u n y Q R = Q-P by unfold u; grind only]; unfold mag; omega

theorem Bounds.det (h : Bounds n y P Q R) :
    998*mag (t n P R)*mag (u n y Q R)*mag (v n y Q R) ≤
       1000*mag (Gompf.det (gram n y P Q R)) :=
  det_bound h.allFit.1.2 h.allFit.2.1.2 h.allFit.2.2.2


theorem error_bound {L b c : Int} (hn : 30000 ≤ n) (hM : 0 ≤ M₀)
    (hm : (n-5)*M₀ ≤ A) (hy : n*mag y ≤ 4*M₀)
    (hf : 1000*n*F ≤ 1001*(mag b+mag c))
    (he : mag L ≤ (n+6)*M₀*F+2*mag y*(mag b+mag c)+mag y*mag y)
    (hb : A ≤ (n+7)*mag b) (hc : A ≤ (n+7)*mag c) :
    100*n*mag L ≤ 101*A*(mag b+mag c) := by
  have ly := size_pair hn hM hm hy hb hc
  have h := Int.mul_le_mul_of_nonneg_right hn (mag_ge y)
  have h0 := mag_ge y
  have less : mag y ≤ mag b+mag c := by omega
  have nn := Int.add_nonneg (mag_ge b) (mag_ge c)
  have p := Int.mul_le_mul_of_nonneg_left he (show 0 ≤ n by omega)
  have q := Int.mul_le_mul_of_nonneg_right hf
    (Int.mul_nonneg (show 0 ≤ n+6 by omega) hM)
  have r := Int.mul_le_mul_of_nonneg_right hy nn
  have s := Int.mul_le_mul_of_nonneg_left less
    (Int.mul_nonneg (show 0 ≤ n by omega) (mag_ge y))
  have u := Int.mul_le_mul_of_nonneg_right hm nn
  have v := Int.mul_le_mul_of_nonneg_right hn (Int.mul_nonneg hM nn)
  have w := Int.mul_nonneg hM nn
  grind only

theorem first_error (h : Bounds n y P Q R) :
    mag (u n y Q R * v n y Q R - (n-2)*(n-1)*I y Q R) ≤
    (n+6)*biggest P Q R*(mag Q+mag R)+
      2*mag y*(mag (u n y Q R)+mag (v n y Q R))+mag y*mag y := by
  rw [first h.sum]
  have tri : ∀ a b c d e f : Int, mag (a+b+c-d-e+f) ≤
      mag a + mag b + mag c + mag d + mag e + mag f := by
    intros; unfold mag; omega
  apply Int.le_trans (tri ..)
  have hn := h.high
  simp only [mag_mul,mag_pos (show 0 ≤ n-1 by omega),mag_pos (show 0 ≤ n-2 by omega)]
  have hP : mag P ≤ biggest P Q R := by unfold biggest; omega
  have hR : mag R ≤ biggest P Q R := by unfold biggest; omega
  have yb := (y_bound hn h.sum).2.1
  have q := Int.mul_le_mul_of_nonneg_right hR (mag_ge Q)
  have r := Int.mul_le_mul_of_nonneg_right hR (mag_ge R)
  have yy := Int.mul_le_mul_of_nonneg_right yb (Int.add_nonneg (mag_ge Q) (mag_ge R))
  have w := Int.mul_le_mul_of_nonneg_left (mag_add Q R)
    (Int.mul_nonneg (show 0 ≤ n-2 by omega) (mag_ge P))
  have s := Int.mul_le_mul_of_nonneg_right hP (Int.mul_nonneg (show 0 ≤ n-2 by omega)
    (Int.add_nonneg (mag_ge Q) (mag_ge R)))
  have t := Int.mul_nonneg (mag_ge y)
    (Int.add_nonneg (mag_ge (u n y Q R)) (mag_ge (v n y Q R)))
  have e := Int.mul_nonneg (mag_ge y) (mag_ge Q)
  have f := Int.mul_nonneg (mag_ge y) (mag_ge R)
  have g := Int.mul_nonneg (big_nn P Q R) (Int.add_nonneg (mag_ge Q) (mag_ge R))
  grind only

end Gompf.Gram

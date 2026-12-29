import Assemble
namespace Gompf.Gram
namespace Finite

variable {n y P Q R A B C M₀ F x : Int}

structure Bounds (n y P Q R : Int) : Prop where
  high : 70 ≤ n
  sum : P+Q+R = (n-1)*y
  cmpT : biggest (t n P R) (u n y Q R) (v n y Q R) ≤ (n+7)*mag (t n P R)
  cmpU : biggest (t n P R) (u n y Q R) (v n y Q R) ≤ (n+7)*mag (u n y Q R)
  cmpV : biggest (t n P R) (u n y Q R) (v n y Q R) ≤ (n+7)*mag (v n y Q R)

theorem F_bound (hn : 70 ≤ n)
    (hy : n*mag y ≤ 3*(B+C)) (hf : (n-6)*F ≤ B+C+4*mag y) (f0 : 0 ≤ F) :
    n*F ≤ 3*(B+C) := by
  have p := Int.mul_le_mul_of_nonneg_right hn (mag_ge y)
  have q := Int.mul_le_mul_of_nonneg_right hn f0
  grind only

theorem off_bound (hn : 70 ≤ n) (hb : 0 ≤ B) (hc : 0 ≤ C)
    (hbc : B ≤ (n+7)*C) (hcb : C ≤ (n+7)*B) (hx : n*mag x ≤ 3*(B+C)) :
    6*x*x ≤ B*C := by
  have rat : (B+C)*(B+C) ≤ (n+10)*B*C := by
    rcases Int.le_total B C with h|h
    · have t := Int.mul_le_mul_of_nonneg_right h hb
      have u := Int.mul_le_mul_of_nonneg_right hcb hc
      grind only
    · have t := Int.mul_le_mul_of_nonneg_right h hc
      have u := Int.mul_le_mul_of_nonneg_right hbc hb
      grind only
  have num : 54*(n+10) ≤ n*n := by
    have t := Int.mul_le_mul_of_nonneg_right hn (show 0 ≤ n by omega)
    grind only
  have g := Int.mul_le_mul_of_nonneg_right num (Int.mul_nonneg hb hc)
  have p := Int.mul_le_mul_of_nonneg_left hx (Int.mul_nonneg (show 0 ≤ n by omega) (mag_ge x))
  have q := Int.mul_le_mul_of_nonneg_right hx (show 0 ≤ 3*(B+C) by omega)
  have e := mag_square x
  apply Int.le_of_mul_le_mul_left _ (Int.mul_pos (show 0 < n by omega) (show 0 < n by omega))
  grind only


theorem det_bound {a b c X Y Z : Int}
    (hx : 6*X*X ≤ mag b*mag c)
    (hy : 6*Y*Y ≤ mag a*mag c)
    (hz : 6*Z*Z ≤ mag a*mag b) :
    2*mag a*mag b*mag c ≤ 6*mag (det ⟨⟨a,Z,Y⟩,⟨Z,b,X⟩,⟨Y,X,c⟩⟩) := by
  have ha := mag_ge a
  have hb := mag_ge b
  have hc := mag_ge c
  have cross_bound : 6*mag (2*X*Y*Z) ≤ mag a*mag b*mag c := by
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
    (hn : 70 ≤ n) (hy : n*mag y ≤ 3*(mag b+mag c))
    (j₁ : mag (n*j-b) ≤ 3*mag j+mag k+2*mag y)
    (j₂ : mag (n*k-c) ≤ 3*mag k+mag j+2*mag y)
    (ha : mag a ≤ mag j+mag k ∨ a = y) :
    n*(mag j+mag k) ≤ 3*(mag b+mag c) ∧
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
    n*(mag j+mag k) ≤ 3*(mag b+mag c) ∧ 6*a*a ≤ mag b*mag c

theorem fit_of {a b c j k : Int}
    (hn : 70 ≤ n) (hM : 0 ≤ M₀)
    (hm : (n-5)*M₀ ≤ A) (hy : n*mag y ≤ 4*M₀)
    (hb : A ≤ (n+7)*mag b) (hc : A ≤ (n+7)*mag c)
    (bl : mag b ≤ A) (cl : mag c ≤ A)
    (j₁ : mag (n*j-b) ≤ 3*mag j+mag k+2*mag y)
    (j₂ : mag (n*k-c) ≤ 3*mag k+mag j+2*mag y)
    (ha : mag a ≤ mag j+mag k ∨ a = y) :
    fit n b c a j k := by
  have r := room hn (base_size_pair hn hM hm hy hb hc) j₁ j₂ ha
  exact ⟨r.1,off_bound hn (mag_ge b) (mag_ge c) (Int.le_trans bl hc)
    (Int.le_trans cl hb) r.2⟩


theorem Bounds.allFit (h : Bounds n y P Q R) :
    fit n (u n y Q R) (v n y Q R) (Q+R) Q R ∧
    fit n (t n P R) (v n y Q R) (R-y) P (R-y) ∧
    fit n (t n P R) (u n y Q R) y (P-y) (Q-y) := by
  have hm := (base_diag_bounds h.high h.sum).1
  have hy := (base_y_bound h.high h.sum).2.1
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
    2*mag (t n P R)*mag (u n y Q R)*mag (v n y Q R) ≤
       6*mag (Gompf.det (gram n y P Q R)) :=
  det_bound h.allFit.1.2 h.allFit.2.1.2 h.allFit.2.2.2



theorem bounded (hn : 70 ≤ n) (hs : P+Q+R = (n-1)*y)
    (e : Comparisons n y P Q R (t n P R) (u n y Q R) (v n y Q R)) :
    Bounds n y P Q R := by
  have b := cmp hn hs e
  have hm := (base_diag_bounds hn hs).1
  exact ⟨hn,hs,compare hn (mag_ge _) hm b.1,compare hn (mag_ge _) hm b.2.1,
    compare hn (mag_ge _) hm b.2.2⟩

variable {p : M} (L w : V)
def Balanced (p : M) (L w : V) :=
  Bounds (tr p) (dot L w) (dot L (mv p w)) (dot L (mv (q p) w)) (dot L (mv (r p) w))

theorem exists_balanced (h : CS p) (hn : 70 ≤ tr p) :
    ∃ a, Commutes p a ∧ Balanced p L (mv a w) := by
  obtain ⟨a,ha,e⟩ := minimum (Commutes p) (fun c => score p L (mv c w))
    (fun _ => Int.add_nonneg (Int.add_nonneg (mag_ge _) (mag_ge _)) (mag_ge _))
    eye ⟨.inl (by decide),by simp⟩
  refine ⟨a,ha,bounded hn (sum L (mv a w) p) (comparisons L (mv a w) h ?_)⟩
  intro b hb
  rw [←mvMul]
  exact e _ (compose hb ha)

end Finite
end Gompf.Gram

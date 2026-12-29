import FiniteGram
namespace Gompf.Gram
namespace Finite

def cube (x : Int) := x*x*x
def major (n y : Int) := (n-6)*(n-1)*mag y
def factor (n : Int) := (n+7)*(n+7)+14*(n+7)+12
def side (n m p : Int) := max 0 (n*mag p-5*m)
def two (n D m y p q : Int) :=
  let c := side n m p
  let b := side n m q
  let s := major n y
  c*c*s ≤ 3*D ∧ b*s*s ≤ 9*(n+7)*D

def orders (f : Int → Int → Prop) (P Q R : Int) :=
  (f P Q ∨ f Q P) ∨ (f P R ∨ f R P) ∨ (f Q R ∨ f R Q)

def box (n D y P Q R : Int) :=
  let m := biggest P Q R
  cube (major n y) ≤ factor n * D ∧
  cube ((n-5)*m) ≤ (n+7)*(n+7)*D ∧
  (y = 0 → cube ((n-5)*m) ≤ 4*(n+7)*D) ∧
  orders (two n D m y) P Q R

variable {n D y P Q R A B C m p q : Int}

theorem two_of (hn : 70 ≤ n) (cb : C ≤ B) (ba : B ≤ A)
    (ac : A ≤ (n+7)*C) (cap : A*B*C ≤ D)
    (su : major n y ≤ A+B+C)
    (pc : side n m p ≤ C) (qb : side n m q ≤ B) : two n D m y p q := by
  have ss : 0 ≤ major n y := by
    simp only [major]
    exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (mag_ge _)
  have ks : major n y ≤ 3*A := by omega
  have na : 0 ≤ side n m p := by unfold side; omega
  have nb : 0 ≤ side n m q := by unfold side; omega
  have low := triple_le na na ss pc (Int.le_trans pc cb) ks
  have mid := triple_le nb ss ss qb ks (Int.le_trans ks
    (Int.mul_le_mul_of_nonneg_left ac (by decide : (0:Int) ≤ 3)))
  have high := Int.mul_le_mul_of_nonneg_left cap (show 0 ≤ n+7 by omega)
  unfold two; dsimp only
  constructor <;> grind only

theorem caps_of (hn : 70 ≤ n) (hc : 0 ≤ C) (cb : C ≤ B) (ba : B ≤ A)
    (ab : A ≤ (n+7)*B) (ac : A ≤ (n+7)*C) (cap : A*B*C ≤ D)
    (su : major n y ≤ A+B+C)
    (nm : 0 ≤ m) (lo : (n-5)*m ≤ A) (zero : y = 0 → A ≤ B+C+10*m) :
    cube (major n y) ≤ factor n * D ∧
    cube ((n-5)*m) ≤ (n+7)*(n+7)*D ∧
    (y = 0 → cube ((n-5)*m) ≤ 4*(n+7)*D) := by
  have ss : 0 ≤ major n y := by
    simp only [major]
    exact Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (mag_ge _)
  have np : 0 ≤ (n-5)*m := Int.mul_nonneg (by omega) nm
  have sq := sq_nn (n+7)
  have u := Int.mul_le_mul_of_nonneg_left cap sq
  have v := Int.mul_le_mul_of_nonneg_left cap (show 0 ≤ n+7 by omega)
  refine ⟨?_,?_,?_⟩
  · have c := upper_cube (by omega : 0 ≤ A) (by omega) hc ba (by omega) ab ac
    have h := triple_le ss ss ss su su su
    unfold cube factor; grind only
  · have h := triple_le np np np lo (Int.le_trans lo ab) (Int.le_trans lo ac)
    unfold cube; grind only
  · intro h
    have := zero h
    have w := Int.mul_le_mul_of_nonneg_right hn nm
    have e : (n-5)*m ≤ 4*B := by grind only
    have f := triple_le np np np lo e (Int.le_trans lo ac)
    unfold cube; grind only

end Finite
namespace Finite

variable {n D y P Q R A B C : Int}

theorem peak (hn : 70 ≤ n) (b : 0 ≤ B) (c : 0 ≤ C)
    (ba : B ≤ A) (ca : C ≤ A) (ab : A ≤ (n+7)*B) (ac : A ≤ (n+7)*C)
    (cap : A*B*C ≤ D) (su : major n y ≤ A+B+C)
    (lo : (n-5)*biggest P Q R ≤ A)
    (zero : y = 0 → A ≤ B+C+10*biggest P Q R)
    (pb : side n (biggest P Q R) P ≤ B) (qc : side n (biggest P Q R) Q ≤ C) :
    box n D y P Q R := by
  rcases Int.le_total C B with h|h
  · obtain ⟨s,t,z⟩ := caps_of hn c h ba ab ac cap su (big_nn ..) lo zero
    exact ⟨s,t,z,.inl (.inr (two_of hn h ba ac cap su qc pb))⟩
  · have cp : A*C*B ≤ D := by grind only
    have ss : major n y ≤ A+C+B := by omega
    obtain ⟨s,t,z⟩ := caps_of hn b h ca ac ab cp ss (big_nn ..) lo (by intro e; have := zero e; omega)
    exact ⟨s,t,z,.inl (.inl (two_of hn h ca ab cp ss pb qc))⟩

theorem cycle (h : box n D y P Q R) : box n D y Q R P := by
  have e : biggest Q R P = biggest P Q R := by unfold biggest; omega
  unfold box orders at *
  rw [e]; dsimp only at *
  grind only

theorem error3 {a b c m : Int} (h : mag (a+b+c) ≤ 10*m) :
    mag a ≤ mag b+mag c+10*m ∧ mag b ≤ mag c+mag a+10*m ∧ mag c ≤ mag a+mag b+10*m := by
  unfold mag at *; omega

theorem sides (hn : 70 ≤ n) (ym : mag y ≤ biggest P Q R) :
    side n (biggest P Q R) P ≤ mag (t n P R) ∧
    side n (biggest P Q R) Q ≤ mag (u n y Q R) ∧
    side n (biggest P Q R) R ≤ mag (v n y Q R) := by
  refine ⟨?_,?_,?_⟩
  all_goals unfold side; rw [← mag_convert _ _ (by omega)]
  · unfold t biggest mag; simp only [Int.sub_mul,Int.one_mul]; omega
  · unfold u; unfold biggest mag at ym ⊢; simp only [Int.sub_mul]; omega
  · unfold v; unfold biggest mag at ym ⊢; simp only [Int.sub_mul]; omega

set_option maxHeartbeats 400000 in
theorem Bounds.boxed (h : Bounds n y P Q R)
    (cap : 3*mag (Gompf.det (gram n y P Q R)) ≤ D) : box n D y P Q R := by
  have hn := h.high
  have hs := h.sum
  have e := h.det
  have a := mag_ge (t n P R)
  have b := mag_ge (u n y Q R)
  have c := mag_ge (v n y Q R)
  have t0 := h.cmpT
  have u0 := h.cmpU
  have v0 := h.cmpV
  have mm := big_nn P Q R
  have eq₁ : biggest Q R P = biggest P Q R := by unfold biggest; omega
  have eq₂ : biggest R P Q = biggest P Q R := by unfold biggest; omega
  have ⟨lo,lb⟩ := base_diag_bounds hn hs
  have ⟨ys,_,ym⟩ := base_y_bound hn hs
  have ys' := Int.mul_le_mul_of_nonneg_left ys (show 0 ≤ n-6 by omega)
  have su : major n y ≤ mag (t n P R)+mag (u n y Q R)+mag (v n y Q R) := by
    unfold major; unfold size at lb ys'; grind only
  have err : y = 0 → mag (t n P R+u n y Q R+v n y Q R) ≤ 10*biggest P Q R := by
    intro hy
    rw [show t n P R+u n y Q R+v n y Q R = -P-3*Q-5*R by
      have f := congrArg (n * ·) hs
      unfold t u v; subst y; grind only]
    unfold biggest mag; omega
  obtain ⟨t1,u1,v1⟩ := sides hn ym
  have choose : (mag (u n y Q R) ≤ mag (t n P R) ∧ mag (v n y Q R) ≤ mag (t n P R)) ∨
      (mag (v n y Q R) ≤ mag (u n y Q R) ∧ mag (t n P R) ≤ mag (u n y Q R)) ∨
      (mag (t n P R) ≤ mag (v n y Q R) ∧ mag (u n y Q R) ≤ mag (v n y Q R)) := by omega
  have z := fun hy => error3 (err hy)
  have cap' : mag (t n P R)*mag (u n y Q R)*mag (v n y Q R) ≤ D := by
    simp only [Int.mul_assoc] at e ⊢
    omega
  clear cap e err h hs ys ys' lb ym mm
  rcases choose with ⟨l,r⟩|⟨l,r⟩|⟨l,r⟩
  · apply cycle; apply cycle
    have eq : biggest (t n P R) (u n y Q R) (v n y Q R) = mag (t n P R) :=
      by unfold biggest; omega
    rw [eq] at u0 v0 lo
    apply peak hn b c l r u0 v0 cap' su
    all_goals rw [eq₁]
    exact lo
    exact fun hy => (z hy).1
    exact u1
    exact v1
  · apply cycle
    have eq : biggest (t n P R) (u n y Q R) (v n y Q R) = mag (u n y Q R) :=
      by unfold biggest; omega
    rw [eq] at v0 t0 lo
    apply peak hn c a l r v0 t0 (by grind only) (by omega)
    all_goals rw [eq₂]
    exact lo
    exact fun hy => (z hy).2.1
    exact v1
    exact t1
  · have eq : biggest (t n P R) (u n y Q R) (v n y Q R) = mag (v n y Q R) :=
      by unfold biggest; omega
    rw [eq] at t0 u0 lo
    exact peak hn a b l r t0 u0 (by grind only) (by omega) lo (fun hy => (z hy).2.2) t1 u1

end Finite
end Gompf.Gram

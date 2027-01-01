import DQ.Ineq

/-! Case 3 of the three-function theorem: the two restricted homomorphisms differ. -/
namespace DQ

/-- Bound (1) in absolute values. -/
theorem Bd.abs {u v w t U V W : ℝ} (h : Bd u v w t) (hu : |u| = U) (h2 : 1/2 ≤ U)
    (hv : |v| ≤ V) (hw : |w| ≤ W) : 2 * t - 1 ≤ (2 * U - 1) * (2 * (V * W) - 1) := by
  unfold Bd at h
  subst hu
  have e : u * (v * w) ≤ |u| * |v * w| := by rw [← abs_mul]; exact le_abs_self _
  have f : |v * w| ≤ V * W := by
    rw [abs_mul]; exact mul_le_mul hv hw (abs_nonneg _) ((abs_nonneg _).trans hv)
  have g := mul_nonneg (by linarith : (0:ℝ) ≤ 2 * |u| - 1) (sub_nonneg.2 f)
  linarith

theorem corner {B C Y W : ℝ} (hB : B ≤ 1) (hY : Y ≤ 1) (hC : 0 ≤ C) (hC1 : C ≤ 1)
    (hW : 0 ≤ W) (hW1 : W ≤ 1) : B + Y + (B - Y) * (C - W) - 2 ≤ 0 := by
  rcases le_total Y B with h | h
  · have := mul_nonneg (sub_nonneg.2 h) (by linarith : (0:ℝ) ≤ 1 - (C - W)); linarith
  · have := mul_nonneg (sub_nonneg.2 h) (by linarith : (0:ℝ) ≤ 1 + (C - W)); linarith

/-- Case 3 when the first row product exceeds 1/2. -/
theorem case3_core {a b c x y w s0 s1 s2 s3 : ℝ}
    (ha : 1/2 < a) (ha1 : a ≤ 1) (hb : 1/2 < b) (hb1 : b ≤ 1) (hc : 1/2 < c) (hc1 : c ≤ 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 1/2 ≤ y) (hy1 : y ≤ 1) (hw : 1/2 ≤ w) (hw1 : w ≤ 1)
    (h0 : s0 ≤ (2*a-1)*(2*(b*c)-1)) (h1 : s1 ≤ (2*a-1)*(2*(y*w)-1))
    (h2 : s2 ≤ (2*b-1)*(2*(x*(1-w))-1)) (h2' : s2 ≤ (2*w-1)*(2*((1-x)*(1-b))-1))
    (h3 : s3 ≤ (2*c-1)*(2*((1-x)*(1-y))-1)) (h3' : s3 ≤ (2*y-1)*(2*(x*(1-c))-1)) :
    s0 + s1 + s2 + s3 ≤ 0 := by
  have hx' : 0 ≤ 1 - x := by linarith
  rcases le_total (2*(b*c)-1 + (2*(y*w)-1)) 0 with L | L
  · have n1 := mul_nonneg (by linarith : (0:ℝ) ≤ 2*a-1) (neg_nonneg.2 L)
    have p2 : x*(1-w) ≤ 1/2 := by nlinarith
    have p3 : (1-x)*(1-y) ≤ 1/2 := by nlinarith
    have n2 := mul_nonneg (by linarith : (0:ℝ) ≤ 2*b-1) (sub_nonneg.2 p2)
    have n3 := mul_nonneg (by linarith : (0:ℝ) ≤ 2*c-1) (sub_nonneg.2 p3)
    linarith
  · have n1 := mul_nonneg (by linarith : (0:ℝ) ≤ 2 - 2*a) L
    have c1 := corner (B := 2*b-1) (Y := 2*y-1) (C := 2*c-1) (W := 2*w-1)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have c0 := corner (B := 2*c-1) (Y := 2*w-1) (C := 2*b-1) (W := 2*y-1)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have m1 := mul_nonneg hx (neg_nonneg.2 c1)
    have m0 := mul_nonneg hx' (neg_nonneg.2 c0)
    linarith

/-- Case 3 in absolute values. -/
theorem case3_abs {a b c x y w x' y' w' s0 s1 s2 s3 : ℝ}
    (ha : 1/2 < a) (ha1 : a ≤ 1) (hb : 1/2 < b) (hb1 : b ≤ 1) (hc : 1/2 < c) (hc1 : c ≤ 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) (hx' : 0 ≤ x') (hy' : 0 ≤ y') (hw' : 0 ≤ w')
    (xx : x + x' ≤ 1) (yy : y + y' ≤ 1) (ww : w + w' ≤ 1)
    (h0a : s0 ≤ (2*a-1)*(2*(b*c)-1)) (h0b : s0 ≤ (2*b-1)*(2*(a*c)-1)) (h0c : s0 ≤ (2*c-1)*(2*(a*b)-1))
    (h1 : s1 ≤ (2*a-1)*(2*(y*w)-1)) (h2 : s2 ≤ (2*b-1)*(2*(x*w')-1)) (h3 : s3 ≤ (2*c-1)*(2*(x'*y')-1))
    (h1y : 1/2 ≤ y' → s1 ≤ (2*y'-1)*(2*(w'*(1-a))-1)) (h1w : 1/2 ≤ w' → s1 ≤ (2*w'-1)*(2*(y'*(1-a))-1))
    (h2x : 1/2 ≤ x' → s2 ≤ (2*x'-1)*(2*(w*(1-b))-1)) (h2w : 1/2 ≤ w → s2 ≤ (2*w-1)*(2*(x'*(1-b))-1))
    (h3x : 1/2 ≤ x → s3 ≤ (2*x-1)*(2*(y*(1-c))-1)) (h3y : 1/2 ≤ y → s3 ≤ (2*y-1)*(2*(x*(1-c))-1)) :
    s0 + s1 + s2 + s3 ≤ 0 := by
  have A0 : 0 ≤ 2*a-1 := by linarith
  have B0 : 0 ≤ 2*b-1 := by linarith
  have C0 : 0 ≤ 2*c-1 := by linarith
  -- monotonicity: replace a factor by its bound
  have mono : ∀ {K p q r s : ℝ}, 0 ≤ K → s ≤ K*(2*(p*q)-1) → 0 ≤ q → p ≤ r → s ≤ K*(2*(r*q)-1) := by
    intro K p q r s hK hs hq hpr
    have := mul_nonneg hK (mul_nonneg hq (sub_nonneg.2 hpr)); linarith
  have mono' : ∀ {K p q r s : ℝ}, 0 ≤ K → s ≤ K*(2*(p*q)-1) → 0 ≤ p → q ≤ r → s ≤ K*(2*(p*r)-1) := by
    intro K p q r s hK hs hq hpr
    have := mul_nonneg hK (mul_nonneg hq (sub_nonneg.2 hpr)); linarith
  have half : ∀ {p q : ℝ}, 0 ≤ p → p ≤ 1 → q ≤ 1 → 1/2 < p*q → 1/2 ≤ p := by
    intro p q h0 h1 h2 h; nlinarith [mul_nonneg h0 (sub_nonneg.2 h2)]
  have half' : ∀ {p q : ℝ}, 0 ≤ q → p ≤ 1 → q ≤ 1 → 1/2 < p*q → 1/2 ≤ q := by
    intro p q h0 h1 h2 h; nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
  by_cases P : 1/2 < y*w
  · have py := half hy (by linarith) (by linarith) P
    have pw := half' hw (by linarith) (by linarith) P
    exact case3_core (x := x) (y := y) (w := w) ha ha1 hb hb1 hc hc1 hx (by linarith) py (by linarith) pw (by linarith) h0a h1
      (mono' B0 h2 hx (by linarith))
      (mono (by linarith) (h2w pw) (by linarith) (by linarith))
      (mono' C0 (mono C0 h3 hy' (by linarith : x' ≤ 1-x)) (by linarith) (by linarith)) (h3y py)
  by_cases Q : 1/2 < x*w'
  · have px := half hx (by linarith) (by linarith) Q
    have pw := half' hw' (by linarith) (by linarith) Q
    have := case3_core (x := y) (y := x) (w := w') (s0 := s0) (s1 := s2) (s2 := s1) (s3 := s3)
      hb hb1 ha ha1 hc hc1 hy (by linarith) px (by linarith) pw (by linarith) h0b h2
      (mono' A0 h1 hy (by linarith))
      (mono (by linarith) (h1w pw) (by linarith) (by linarith))
      (by have := mono' C0 (mono C0 h3 hy' (by linarith : x' ≤ 1-x)) (by linarith) (by linarith : y' ≤ 1-y)
          rwa [mul_comm (1-x) (1-y)] at this) (h3x px)
    linarith
  by_cases R : 1/2 < x'*y'
  · have px := half hx' (by linarith) (by linarith) R
    have py := half' hy' (by linarith) (by linarith) R
    have := case3_core (x := w') (y := y') (w := x') (s0 := s0) (s1 := s3) (s2 := s2) (s3 := s1)
      hc hc1 hb hb1 ha ha1 hw' (by linarith) py (by linarith) px (by linarith)
      (by rwa [mul_comm b a]) (by rwa [mul_comm y' x'])
      (by have := mono B0 h2 hw' (by linarith : x ≤ 1-x'); rwa [mul_comm (1-x') w'] at this)
      (mono (by linarith) (h2x px) (by linarith) (by linarith))
      (by have := mono' A0 (mono A0 h1 hw (by linarith : y ≤ 1-y')) (by linarith) (by linarith : w ≤ 1-w')
          rwa [mul_comm (1-y') (1-w')] at this) (h1y py)
    linarith
  · push Not at P Q R
    -- the three products sum to at most 1
    have S : y*w + x*w' + x'*y' ≤ 1 := by
      have k1 := mul_nonneg hx (by linarith : (0:ℝ) ≤ 1 - w - w')
      have k2 := mul_nonneg hx' (by linarith : (0:ℝ) ≤ 1 - y - y')
      have k3 : 0 ≤ (1-x-x')*(1-y*w) := mul_nonneg (by linarith) (by linarith)
      have k4 := mul_nonneg hx (mul_nonneg hw (by linarith : (0:ℝ) ≤ 1-y))
      have k5 := mul_nonneg hx' (mul_nonneg hy (by linarith : (0:ℝ) ≤ 1-w))
      linarith
    have ab : a*b ≤ 1 := by nlinarith
    have ac : a*c ≤ 1 := by nlinarith
    have bc : b*c ≤ 1 := by nlinarith
    have key : ∀ m : ℝ, 0 ≤ m → m ≤ 2*a-1 → m ≤ 2*b-1 → m ≤ 2*c-1 → s0 ≤ m → s0 + s1 + s2 + s3 ≤ 0 := by
      intro m m0 mA mB mC hs
      have k1 := mul_nonneg (sub_nonneg.2 mA) (sub_nonneg.2 P)
      have k2 := mul_nonneg (sub_nonneg.2 mB) (sub_nonneg.2 Q)
      have k3 := mul_nonneg (sub_nonneg.2 mC) (sub_nonneg.2 R)
      have k4 := mul_nonneg m0 (sub_nonneg.2 S)
      linarith
    have sA : s0 ≤ 2*a-1 := by have := mul_nonneg A0 (sub_nonneg.2 bc); linarith
    have sB : s0 ≤ 2*b-1 := by have := mul_nonneg B0 (sub_nonneg.2 ac); linarith
    have sC : s0 ≤ 2*c-1 := by have := mul_nonneg C0 (sub_nonneg.2 ab); linarith
    rcases le_total a b with u | u <;> rcases le_total b c with v | v <;> rcases le_total a c with z | z
    all_goals first
      | exact key (2*a-1) A0 le_rfl (by linarith) (by linarith) sA
      | exact key (2*b-1) B0 (by linarith) le_rfl (by linarith) sB
      | exact key (2*c-1) C0 (by linarith) (by linarith) le_rfl sC

/-- Case 3: correlations with `ψ` (plain) and `ψ'` (primed); `σ = ±1` is the sign of the last test. -/
theorem case3 {a b c α β γ a' b' c' α' β' γ' σ t0 t1 t2 t3 : ℝ}
    (ha : 1/2 < a) (hb : 1/2 < b) (hc : 1/2 < c) (hσ : |σ| = 1)
    (aa : |a| + |a'| ≤ 1) (bb : |b| + |b'| ≤ 1) (cc : |c| + |c'| ≤ 1)
    (αα : |α| + |α'| ≤ 1) (ββ : |β| + |β'| ≤ 1) (γγ : |γ| + |γ'| ≤ 1)
    (h0 : Tri a b c t0) (h1 : Tri a β γ t1) (h1' : Tri a' β' γ' t1)
    (h2 : Tri α b γ' t2) (h2' : Tri α' b' γ t2)
    (h3 : Tri α β (σ * c') t3) (h3' : Tri α' β' (σ * c) t3) :
    t0 + t1 + t2 + t3 ≤ 2 := by
  have ea : |a| = a := abs_of_pos (by linarith)
  have eb : |b| = b := abs_of_pos (by linarith)
  have ec : |c| = c := abs_of_pos (by linarith)
  have ec1 : |σ * c| = c := by rw [abs_mul, hσ, ec, one_mul]
  have ec2 : |σ * c'| = |c'| := by rw [abs_mul, hσ, one_mul]
  rw [ea] at aa; rw [eb] at bb; rw [ec] at cc
  have na : |a'| ≤ 1 - a := by linarith
  have nb : |b'| ≤ 1 - b := by linarith
  have nc : |σ * c'| ≤ 1 - c := by linarith
  have ha1 : a ≤ 1 := by linarith [abs_nonneg a']
  have hb1 : b ≤ 1 := by linarith [abs_nonneg b']
  have hc1 : c ≤ 1 := by linarith [abs_nonneg c']
  have := case3_abs (a := a) (b := b) (c := c) (x := |α|) (y := |β|) (w := |γ|) (x' := |α'|) (y' := |β'|) (w' := |γ'|)
    (s0 := 2*t0-1) (s1 := 2*t1-1) (s2 := 2*t2-1) (s3 := 2*t3-1) ha ha1 hb hb1 hc hc1
    (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) αα ββ γγ
    (h0.1.abs ea ha.le eb.le ec.le) (h0.2.1.abs eb hb.le ea.le ec.le) (h0.2.2.abs ec hc.le ea.le eb.le)
    (h1.1.abs ea ha.le le_rfl le_rfl) (h2.2.1.abs eb hb.le le_rfl le_rfl) (h3'.2.2.abs ec1 hc.le le_rfl le_rfl)
    (fun h => h1'.2.1.swap.abs rfl h le_rfl na) (fun h => h1'.2.2.swap.abs rfl h le_rfl na)
    (fun h => h2'.1.swap.abs rfl h le_rfl nb) (fun h => h2'.2.2.abs rfl h le_rfl nb)
    (fun h => h3.1.abs rfl h le_rfl nc) (fun h => h3.2.1.abs rfl h le_rfl nc)
  linarith

end DQ

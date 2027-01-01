import DQ.Case3

/-! Lemma 4: the inequalities of Cases 2 and 3 are strict when `a, b, c < 1`. The proofs follow `Ineq.lean` and `Case3.lean`. -/
namespace DQ

/-- Case 2, normalised: the adverse test has nonpositive product and `α, β ≥ 0`. -/
theorem case2_core_lt {a b c α β γ t0 t1 t2 t3 : ℝ}
    (ha : 1/2 < a) (ha1 : a < 1) (hb : 1/2 < b) (hb1 : b < 1) (hc : 1/2 < c) (hc1 : c < 1)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hγ1 : γ ≤ 1)
    (h0 : Tri a b c t0) (h1 : Tri a β γ t1) (h2 : Tri α b γ t2) (h3 : Tri α β (-c) t3) :
    t0 + t1 + t2 + t3 < 2 := by
  have sa := ha1
  have sb := hb1
  have sc := hc1
  replace ha1 := ha1.le
  replace hb1 := hb1.le
  replace hc1 := hc1.le
  have e1 : 2 * t1 - 1 ≤ (2*a-1)*(2*β-1) := by
    have := h1.1.one (by linarith) ha1
    nlinarith [mul_nonneg hβ (sub_nonneg.2 hγ1), mul_nonneg (by linarith : (0:ℝ) ≤ 2*a-1) (mul_nonneg hβ (sub_nonneg.2 hγ1))]
  have e2 : 2 * t2 - 1 ≤ (2*b-1)*(2*α-1) := by
    have := h2.2.1.one (by linarith) hb1
    nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ 2*b-1) (mul_nonneg hα (sub_nonneg.2 hγ1))]
  have h3' := h3.negAC
  have e3 : 2 * t3 - 1 ≤ 1 - 2*c - 2*(α*β) := by
    have := h3'.2.2.two (by simpa using (by linarith : (0:ℝ) ≤ c)) (by nlinarith [mul_nonneg hα hβ])
    simp only [neg_neg] at this; linarith
  have e4 : 2 * t3 - 1 ≤ 1 - 2*β - 2*(α*c) := by
    have := h3.2.1.two hβ (by nlinarith [mul_nonneg hα (by linarith : (0:ℝ) ≤ c)]); linarith
  have e5 : 2 * t3 - 1 ≤ 1 - 2*α - 2*(β*c) := by
    have := h3.1.two hα (by nlinarith [mul_nonneg hβ (by linarith : (0:ℝ) ≤ c)]); linarith
  have z1 := h0.1.one (by linarith) ha1
  have z2 := h0.2.1.one (by linarith) hb1
  have z3 := h0.2.2.one (by linarith) hc1
  have A0 : 0 < 2*a-1 := by linarith
  have B0 : 0 < 2*b-1 := by linarith
  have C0 : 0 < 2*c-1 := by linarith
  -- s00 ≤ BC and s00 ≤ AC
  have zBC : 2*t0-1 ≤ (2*b-1)*(2*c-1) := by nlinarith [mul_nonneg B0.le (mul_nonneg (by linarith : (0:ℝ) ≤ c) (sub_nonneg.2 ha1))]
  have zAC : 2*t0-1 ≤ (2*a-1)*(2*c-1) := by nlinarith [mul_nonneg A0.le (mul_nonneg (by linarith : (0:ℝ) ≤ c) (sub_nonneg.2 hb1))]
  have hab : a * b < 1 := by nlinarith
  rcases le_total (1/2) α with p | p <;> rcases le_total (1/2) β with q | q
  · have k1 : (2*a-1)*(2*β-1) ≤ 2*β-1 := by nlinarith
    have k2 : (2*b-1)*(2*α-1) ≤ 2*α-1 := by nlinarith
    have m1 := mul_pos C0 (sub_pos.2 hab)
    have m2 := mul_nonneg (sub_nonneg.2 hα1) (sub_nonneg.2 hβ1)
    linarith
  · have k2 : (2*b-1)*(2*α-1) ≤ 2*α-1 := by nlinarith
    have m1 := mul_nonneg (by linarith : (0:ℝ) ≤ 1-2*β) (mul_nonneg A0.le (sub_nonneg.2 hc1))
    have m2 := mul_nonneg hβ (mul_nonneg (sub_nonneg.2 ha1) C0.le)
    rcases hβ.eq_or_lt with e | e
    · have m3 := mul_pos (by linarith : (0:ℝ) < 1-2*β) (mul_pos A0 (sub_pos.2 sc))
      subst e; linarith
    · have m3 := mul_pos e (sub_pos.2 sc)
      linarith
  · have k1 : (2*a-1)*(2*β-1) ≤ 2*β-1 := by nlinarith
    have m1 := mul_nonneg (by linarith : (0:ℝ) ≤ 1-2*α) (mul_nonneg B0.le (sub_nonneg.2 hc1))
    have m2 := mul_nonneg hα (mul_nonneg (sub_nonneg.2 hb1) C0.le)
    rcases hα.eq_or_lt with e | e
    · have m3 := mul_pos (by linarith : (0:ℝ) < 1-2*α) (mul_pos B0 (sub_pos.2 sc))
      subst e; linarith
    · have m3 := mul_pos e (sub_pos.2 sc)
      linarith
  · have k1 : (2*a-1)*(2*β-1) ≤ 0 := by nlinarith
    have k2 : (2*b-1)*(2*α-1) ≤ 0 := by nlinarith
    have m1 := mul_pos C0 (sub_pos.2 hab)
    have m2 := mul_nonneg hα hβ
    linarith

/-- Case 2 with only `αβ ≥ 0` assumed. -/
theorem case2_pos_lt {a b c α β γ t0 t1 t2 t3 : ℝ}
    (ha : 1/2 < a) (ha1 : a < 1) (hb : 1/2 < b) (hb1 : b < 1) (hc : 1/2 < c) (hc1 : c < 1)
    (hα : |α| ≤ 1) (hβ : |β| ≤ 1) (hγ : |γ| ≤ 1) (hαβ : 0 ≤ α * β)
    (h0 : Tri a b c t0) (h1 : Tri a β γ t1) (h2 : Tri α b γ t2) (h3 : Tri α β (-c) t3) :
    t0 + t1 + t2 + t3 < 2 := by
  rw [abs_le] at hα hβ hγ
  rcases le_total 0 α with p | p <;> rcases le_total 0 β with q | q
  · exact case2_core_lt ha ha1 hb hb1 hc hc1 p hα.2 q hβ.2 hγ.2 h0 h1 h2 h3
  · -- αβ = 0
    have hz : α * β = 0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos p q) hαβ
    rcases mul_eq_zero.1 hz with rfl | rfl
    · exact case2_core_lt (α := 0) (β := -β) (γ := -γ) ha ha1 hb hb1 hc hc1 le_rfl (by norm_num) (by linarith) (by linarith) (by linarith) h0 h1.negBC
        (by simpa using h2.negAC) (by simpa using h3.negAB)
    · exact case2_core_lt ha ha1 hb hb1 hc hc1 p hα.2 le_rfl (by norm_num) hγ.2 h0 h1 h2 h3
  · have hz : α * β = 0 := le_antisymm (mul_nonpos_of_nonpos_of_nonneg p q) hαβ
    rcases mul_eq_zero.1 hz with rfl | rfl
    · exact case2_core_lt ha ha1 hb hb1 hc hc1 le_rfl (by norm_num) q hβ.2 hγ.2 h0 h1 h2 h3
    · exact case2_core_lt (α := -α) (β := 0) (γ := -γ) ha ha1 hb hb1 hc hc1 (by linarith) (by linarith) le_rfl (by norm_num) (by linarith) h0
        (by simpa using h1.negBC) h2.negAC (by simpa using h3.negAB)
  · exact case2_core_lt (α := -α) (β := -β) (γ := -γ) ha ha1 hb hb1 hc hc1 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      h0 h1.negBC h2.negAC h3.negAB

/-- Case 2: `ψ' = ψ`, `ψ(τ²) = -1`. -/
theorem case2_lt {a b c α β γ t0 t1 t2 t3 : ℝ}
    (ha : 1/2 < a) (ha1 : a < 1) (hb : 1/2 < b) (hb1 : b < 1) (hc : 1/2 < c) (hc1 : c < 1)
    (hα : |α| ≤ 1) (hβ : |β| ≤ 1) (hγ : |γ| ≤ 1)
    (h0 : Tri a b c t0) (h1 : Tri a β γ t1) (h2 : Tri α b γ t2) (h3 : Tri α β (-c) t3) :
    t0 + t1 + t2 + t3 < 2 := by
  by_cases h : 0 ≤ α * β
  · exact case2_pos_lt ha ha1 hb hb1 hc hc1 hα hβ hγ h h0 h1 h2 h3
  by_cases h' : β * γ ≤ 0
  · -- exchange tests 01 and 11: (a,b,c) → (c,b,a), (α,β,γ) → (γ,-β,α)
    have := case2_pos_lt (a := c) (b := b) (c := a) (α := γ) (β := -β) (γ := α) (t0 := t0) (t1 := t3) (t2 := t2) (t3 := t1)
      hc hc1 hb hb1 ha ha1 hγ (by simpa using hβ) hα (by nlinarith) h0.swap13
      (by simpa using h3.negBC.swap13.swap23.swap23) h2.swap13 (by simpa using h1.swap13.negBC)
    linarith
  · -- then αγ ≤ 0
    have h'' : α * γ ≤ 0 := by
      push Not at h h'
      by_contra hc'; push Not at hc'
      have := mul_pos h' hc'
      nlinarith [mul_self_nonneg γ]
    have := case2_pos_lt (a := c) (b := a) (c := b) (α := γ) (β := -α) (γ := β) (t0 := t0) (t1 := t3) (t2 := t1) (t3 := t2)
      hc hc1 ha ha1 hb hb1 hγ (by simpa using hα) hβ (by nlinarith) h0.swap13.swap23
      (by simpa using h3.swap13.swap23.negAB) h1.swap13.swap23.swap23.swap23
      (by simpa using h2.swap13.swap23.negBC)
    linarith

/-- Case 3 when the first row product exceeds 1/2. -/
theorem case3_core_lt {a b c x y w s0 s1 s2 s3 : ℝ}
    (ha : 1/2 < a) (ha1 : a < 1) (hb : 1/2 < b) (hb1 : b < 1) (hc : 1/2 < c) (hc1 : c < 1)
    (hx : 0 ≤ x) (hx1 : x ≤ 1) (hy : 1/2 < y) (hy1 : y ≤ 1) (hw : 1/2 < w) (hw1 : w ≤ 1)
    (h0 : s0 ≤ (2*a-1)*(2*(b*c)-1)) (h1 : s1 ≤ (2*a-1)*(2*(y*w)-1))
    (h2 : s2 ≤ (2*b-1)*(2*(x*(1-w))-1)) (h2' : s2 ≤ (2*w-1)*(2*((1-x)*(1-b))-1))
    (h3 : s3 ≤ (2*c-1)*(2*((1-x)*(1-y))-1)) (h3' : s3 ≤ (2*y-1)*(2*(x*(1-c))-1)) :
    s0 + s1 + s2 + s3 < 0 := by
  have hx' : 0 ≤ 1 - x := by linarith
  rcases le_or_gt (2*(b*c)-1 + (2*(y*w)-1)) 0 with L | L
  · have n1 := mul_nonneg (by linarith : (0:ℝ) ≤ 2*a-1) (neg_nonneg.2 L)
    have p2 : x*(1-w) < 1/2 := by nlinarith
    have p3 : (1-x)*(1-y) ≤ 1/2 := by nlinarith
    have n2 := mul_pos (by linarith : (0:ℝ) < 2*b-1) (sub_pos.2 p2)
    have n3 := mul_nonneg (by linarith : (0:ℝ) ≤ 2*c-1) (sub_nonneg.2 p3)
    linarith
  · have n1 := mul_pos (by linarith : (0:ℝ) < 2 - 2*a) L
    have c1 := corner (B := 2*b-1) (Y := 2*y-1) (C := 2*c-1) (W := 2*w-1)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have c0 := corner (B := 2*c-1) (Y := 2*w-1) (C := 2*b-1) (W := 2*y-1)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
    have m1 := mul_nonneg hx (neg_nonneg.2 c1)
    have m0 := mul_nonneg hx' (neg_nonneg.2 c0)
    linarith

/-- Case 3 in absolute values. -/
theorem case3_abs_lt {a b c x y w x' y' w' s0 s1 s2 s3 : ℝ}
    (ha : 1/2 < a) (ha1 : a < 1) (hb : 1/2 < b) (hb1 : b < 1) (hc : 1/2 < c) (hc1 : c < 1)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hw : 0 ≤ w) (hx' : 0 ≤ x') (hy' : 0 ≤ y') (hw' : 0 ≤ w')
    (xx : x + x' ≤ 1) (yy : y + y' ≤ 1) (ww : w + w' ≤ 1)
    (h0a : s0 ≤ (2*a-1)*(2*(b*c)-1)) (h0b : s0 ≤ (2*b-1)*(2*(a*c)-1)) (h0c : s0 ≤ (2*c-1)*(2*(a*b)-1))
    (h1 : s1 ≤ (2*a-1)*(2*(y*w)-1)) (h2 : s2 ≤ (2*b-1)*(2*(x*w')-1)) (h3 : s3 ≤ (2*c-1)*(2*(x'*y')-1))
    (h1y : 1/2 ≤ y' → s1 ≤ (2*y'-1)*(2*(w'*(1-a))-1)) (h1w : 1/2 ≤ w' → s1 ≤ (2*w'-1)*(2*(y'*(1-a))-1))
    (h2x : 1/2 ≤ x' → s2 ≤ (2*x'-1)*(2*(w*(1-b))-1)) (h2w : 1/2 ≤ w → s2 ≤ (2*w-1)*(2*(x'*(1-b))-1))
    (h3x : 1/2 ≤ x → s3 ≤ (2*x-1)*(2*(y*(1-c))-1)) (h3y : 1/2 ≤ y → s3 ≤ (2*y-1)*(2*(x*(1-c))-1)) :
    s0 + s1 + s2 + s3 < 0 := by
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
  have half : ∀ {p q : ℝ}, 0 ≤ p → p ≤ 1 → q ≤ 1 → 1/2 < p*q → 1/2 < p := by
    intro p q h0 h1 h2 h; nlinarith [mul_nonneg h0 (sub_nonneg.2 h2)]
  have half' : ∀ {p q : ℝ}, 0 ≤ q → p ≤ 1 → q ≤ 1 → 1/2 < p*q → 1/2 < q := by
    intro p q h0 h1 h2 h; nlinarith [mul_nonneg h0 (sub_nonneg.2 h1)]
  by_cases P : 1/2 < y*w
  · have py := half hy (by linarith) (by linarith) P
    have pw := half' hw (by linarith) (by linarith) P
    exact case3_core_lt (x := x) (y := y) (w := w) ha ha1 hb hb1 hc hc1 hx (by linarith) py (by linarith) pw (by linarith) h0a h1
      (mono' B0 h2 hx (by linarith))
      (mono (by linarith) (h2w pw.le) (by linarith) (by linarith))
      (mono' C0 (mono C0 h3 hy' (by linarith : x' ≤ 1-x)) (by linarith) (by linarith)) (h3y py.le)
  by_cases Q : 1/2 < x*w'
  · have px := half hx (by linarith) (by linarith) Q
    have pw := half' hw' (by linarith) (by linarith) Q
    have := case3_core_lt (x := y) (y := x) (w := w') (s0 := s0) (s1 := s2) (s2 := s1) (s3 := s3)
      hb hb1 ha ha1 hc hc1 hy (by linarith) px (by linarith) pw (by linarith) h0b h2
      (mono' A0 h1 hy (by linarith))
      (mono (by linarith) (h1w pw.le) (by linarith) (by linarith))
      (by have := mono' C0 (mono C0 h3 hy' (by linarith : x' ≤ 1-x)) (by linarith) (by linarith : y' ≤ 1-y)
          rwa [mul_comm (1-x) (1-y)] at this) (h3x px.le)
    linarith
  by_cases R : 1/2 < x'*y'
  · have px := half hx' (by linarith) (by linarith) R
    have py := half' hy' (by linarith) (by linarith) R
    have := case3_core_lt (x := w') (y := y') (w := x') (s0 := s0) (s1 := s3) (s2 := s2) (s3 := s1)
      hc hc1 hb hb1 ha ha1 hw' (by linarith) py (by linarith) px (by linarith)
      (by rwa [mul_comm b a]) (by rwa [mul_comm y' x'])
      (by have := mono B0 h2 hw' (by linarith : x ≤ 1-x'); rwa [mul_comm (1-x') w'] at this)
      (mono (by linarith) (h2x px.le) (by linarith) (by linarith))
      (by have := mono' A0 (mono A0 h1 hw (by linarith : y ≤ 1-y')) (by linarith) (by linarith : w ≤ 1-w')
          rwa [mul_comm (1-y') (1-w')] at this) (h1y py.le)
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
    have ab : a*b < 1 := by nlinarith
    have ac : a*c < 1 := by nlinarith
    have bc : b*c < 1 := by nlinarith
    have key : ∀ m : ℝ, 0 ≤ m → m ≤ 2*a-1 → m ≤ 2*b-1 → m ≤ 2*c-1 → s0 < m → s0 + s1 + s2 + s3 < 0 := by
      intro m m0 mA mB mC hs
      have k1 := mul_nonneg (sub_nonneg.2 mA) (sub_nonneg.2 P)
      have k2 := mul_nonneg (sub_nonneg.2 mB) (sub_nonneg.2 Q)
      have k3 := mul_nonneg (sub_nonneg.2 mC) (sub_nonneg.2 R)
      have k4 := mul_nonneg m0 (sub_nonneg.2 S)
      linarith
    have sA : s0 < 2*a-1 := by have := mul_pos (by linarith : (0:ℝ) < 2*a-1) (sub_pos.2 bc); linarith
    have sB : s0 < 2*b-1 := by have := mul_pos (by linarith : (0:ℝ) < 2*b-1) (sub_pos.2 ac); linarith
    have sC : s0 < 2*c-1 := by have := mul_pos (by linarith : (0:ℝ) < 2*c-1) (sub_pos.2 ab); linarith
    rcases le_total a b with u | u <;> rcases le_total b c with v | v <;> rcases le_total a c with z | z
    all_goals first
      | exact key (2*a-1) A0 le_rfl (by linarith) (by linarith) sA
      | exact key (2*b-1) B0 (by linarith) le_rfl (by linarith) sB
      | exact key (2*c-1) C0 (by linarith) (by linarith) le_rfl sC

/-- Case 3: correlations with `ψ` (plain) and `ψ'` (primed); `σ = ±1` is the sign of the last test. -/
theorem case3_lt {a b c α β γ a' b' c' α' β' γ' σ t0 t1 t2 t3 : ℝ}
    (ha : 1/2 < a) (hb : 1/2 < b) (hc : 1/2 < c) (ha1 : a < 1) (hb1 : b < 1) (hc1 : c < 1) (hσ : |σ| = 1)
    (aa : |a| + |a'| ≤ 1) (bb : |b| + |b'| ≤ 1) (cc : |c| + |c'| ≤ 1)
    (αα : |α| + |α'| ≤ 1) (ββ : |β| + |β'| ≤ 1) (γγ : |γ| + |γ'| ≤ 1)
    (h0 : Tri a b c t0) (h1 : Tri a β γ t1) (h1' : Tri a' β' γ' t1)
    (h2 : Tri α b γ' t2) (h2' : Tri α' b' γ t2)
    (h3 : Tri α β (σ * c') t3) (h3' : Tri α' β' (σ * c) t3) :
    t0 + t1 + t2 + t3 < 2 := by
  have ea : |a| = a := abs_of_pos (by linarith)
  have eb : |b| = b := abs_of_pos (by linarith)
  have ec : |c| = c := abs_of_pos (by linarith)
  have ec1 : |σ * c| = c := by rw [abs_mul, hσ, ec, one_mul]
  have ec2 : |σ * c'| = |c'| := by rw [abs_mul, hσ, one_mul]
  rw [ea] at aa; rw [eb] at bb; rw [ec] at cc
  have na : |a'| ≤ 1 - a := by linarith
  have nb : |b'| ≤ 1 - b := by linarith
  have nc : |σ * c'| ≤ 1 - c := by linarith
  have := case3_abs_lt (a := a) (b := b) (c := c) (x := |α|) (y := |β|) (w := |γ|) (x' := |α'|) (y' := |β'|) (w' := |γ'|)
    (s0 := 2*t0-1) (s1 := 2*t1-1) (s2 := 2*t2-1) (s3 := 2*t3-1) ha ha1 hb hb1 hc hc1
    (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) (abs_nonneg _) αα ββ γγ
    (h0.1.abs ea ha.le eb.le ec.le) (h0.2.1.abs eb hb.le ea.le ec.le) (h0.2.2.abs ec hc.le ea.le eb.le)
    (h1.1.abs ea ha.le le_rfl le_rfl) (h2.2.1.abs eb hb.le le_rfl le_rfl) (h3'.2.2.abs ec1 hc.le le_rfl le_rfl)
    (fun h => h1'.2.1.swap.abs rfl h le_rfl na) (fun h => h1'.2.2.swap.abs rfl h le_rfl na)
    (fun h => h2'.1.swap.abs rfl h le_rfl nb) (fun h => h2'.2.2.abs rfl h le_rfl nb)
    (fun h => h3.1.abs rfl h le_rfl nc) (fun h => h3.2.1.abs rfl h le_rfl nc)
  linarith

end DQ

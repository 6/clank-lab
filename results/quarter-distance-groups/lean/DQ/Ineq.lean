import Mathlib.Tactic

/-! Inequalities behind the three-function theorem. `t` is a test value; `u v w` are correlations with one odd homomorphism. -/
namespace DQ

/-- The bound of Lemma 1 with distinguished correlation `u`. -/
def Bd (u v w t : ℝ) : Prop := t ≤ u * (v * w) + (1 - |u|) * (1 - |v * w|)

/-- The bound in all three roles. -/
def Tri (u v w t : ℝ) : Prop := Bd u v w t ∧ Bd v u w t ∧ Bd w u v t

theorem Bd.one {u v w t : ℝ} (h : Bd u v w t) (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    2 * t - 1 ≤ (2 * u - 1) * (2 * (v * w) - 1) := by
  unfold Bd at h; rw [abs_of_nonneg h0] at h
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (le_abs_self (v * w)))]

theorem Bd.two {u v w t : ℝ} (h : Bd u v w t) (h0 : 0 ≤ u) (hx : v * w ≤ 0) :
    2 * t - 1 ≤ 1 - 2 * u + 2 * (v * w) := by
  unfold Bd at h; rw [abs_of_nonneg h0, abs_of_nonpos hx] at h; nlinarith

theorem Bd.neg {u v w t : ℝ} (h : Bd u v w t) : Bd (-u) (-v) w t := by
  unfold Bd at *; simpa [abs_mul, abs_neg] using h
theorem Bd.neg' {u v w t : ℝ} (h : Bd u v w t) : Bd (-u) v (-w) t := by
  unfold Bd at *; simpa [abs_mul, abs_neg] using h
theorem Bd.neg'' {u v w t : ℝ} (h : Bd u v w t) : Bd u (-v) (-w) t := by
  unfold Bd at *; simpa [abs_mul, abs_neg] using h
theorem Bd.swap {u v w t : ℝ} (h : Bd u v w t) : Bd u w v t := by
  unfold Bd at *; rwa [mul_comm w v]

theorem Tri.negBC {u v w t : ℝ} (h : Tri u v w t) : Tri u (-v) (-w) t := ⟨h.1.neg'', h.2.1.neg', h.2.2.neg'⟩
theorem Tri.negAB {u v w t : ℝ} (h : Tri u v w t) : Tri (-u) (-v) w t := ⟨h.1.neg, h.2.1.neg, h.2.2.neg''⟩
theorem Tri.negAC {u v w t : ℝ} (h : Tri u v w t) : Tri (-u) v (-w) t := ⟨h.1.neg', h.2.1.neg'', h.2.2.neg⟩
theorem Tri.swap12 {u v w t : ℝ} (h : Tri u v w t) : Tri v u w t := ⟨h.2.1, h.1, h.2.2.swap⟩
theorem Tri.swap23 {u v w t : ℝ} (h : Tri u v w t) : Tri u w v t := ⟨h.1.swap, h.2.2, h.2.1⟩
theorem Tri.swap13 {u v w t : ℝ} (h : Tri u v w t) : Tri w v u t := h.swap12.swap23.swap12

/-- Case 2, normalised: the adverse test has nonpositive product and `α, β ≥ 0`. -/
theorem case2_core {a b c α β γ t0 t1 t2 t3 : ℝ}
    (ha : 1/2 < a) (ha1 : a ≤ 1) (hb : 1/2 < b) (hb1 : b ≤ 1) (hc : 1/2 < c) (hc1 : c ≤ 1)
    (hα : 0 ≤ α) (hα1 : α ≤ 1) (hβ : 0 ≤ β) (hβ1 : β ≤ 1) (hγ1 : γ ≤ 1)
    (h0 : Tri a b c t0) (h1 : Tri a β γ t1) (h2 : Tri α b γ t2) (h3 : Tri α β (-c) t3) :
    t0 + t1 + t2 + t3 ≤ 2 := by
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
  have hab : a * b ≤ 1 := by nlinarith
  rcases le_total (1/2) α with p | p <;> rcases le_total (1/2) β with q | q
  · have k1 : (2*a-1)*(2*β-1) ≤ 2*β-1 := by nlinarith
    have k2 : (2*b-1)*(2*α-1) ≤ 2*α-1 := by nlinarith
    have m1 := mul_nonneg C0.le (sub_nonneg.2 hab)
    have m2 := mul_nonneg (sub_nonneg.2 hα1) (sub_nonneg.2 hβ1)
    linarith
  · have k2 : (2*b-1)*(2*α-1) ≤ 2*α-1 := by nlinarith
    have m1 := mul_nonneg (by linarith : (0:ℝ) ≤ 1-2*β) (mul_nonneg A0.le (sub_nonneg.2 hc1))
    have m2 := mul_nonneg hβ (mul_nonneg (sub_nonneg.2 ha1) C0.le)
    have m3 := mul_nonneg hβ (sub_nonneg.2 hc1)
    linarith
  · have k1 : (2*a-1)*(2*β-1) ≤ 2*β-1 := by nlinarith
    have m1 := mul_nonneg (by linarith : (0:ℝ) ≤ 1-2*α) (mul_nonneg B0.le (sub_nonneg.2 hc1))
    have m2 := mul_nonneg hα (mul_nonneg (sub_nonneg.2 hb1) C0.le)
    have m3 := mul_nonneg hα (sub_nonneg.2 hc1)
    linarith
  · have k1 : (2*a-1)*(2*β-1) ≤ 0 := by nlinarith
    have k2 : (2*b-1)*(2*α-1) ≤ 0 := by nlinarith
    have m1 := mul_nonneg C0.le (sub_nonneg.2 hab)
    have m2 := mul_nonneg hα hβ
    linarith

/-- Case 2 with only `αβ ≥ 0` assumed. -/
theorem case2_pos {a b c α β γ t0 t1 t2 t3 : ℝ}
    (ha : 1/2 < a) (ha1 : a ≤ 1) (hb : 1/2 < b) (hb1 : b ≤ 1) (hc : 1/2 < c) (hc1 : c ≤ 1)
    (hα : |α| ≤ 1) (hβ : |β| ≤ 1) (hγ : |γ| ≤ 1) (hαβ : 0 ≤ α * β)
    (h0 : Tri a b c t0) (h1 : Tri a β γ t1) (h2 : Tri α b γ t2) (h3 : Tri α β (-c) t3) :
    t0 + t1 + t2 + t3 ≤ 2 := by
  rw [abs_le] at hα hβ hγ
  rcases le_total 0 α with p | p <;> rcases le_total 0 β with q | q
  · exact case2_core ha ha1 hb hb1 hc hc1 p hα.2 q hβ.2 hγ.2 h0 h1 h2 h3
  · -- αβ = 0
    have hz : α * β = 0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos p q) hαβ
    rcases mul_eq_zero.1 hz with rfl | rfl
    · exact case2_core (α := 0) (β := -β) (γ := -γ) ha ha1 hb hb1 hc hc1 le_rfl (by norm_num) (by linarith) (by linarith) (by linarith) h0 h1.negBC
        (by simpa using h2.negAC) (by simpa using h3.negAB)
    · exact case2_core ha ha1 hb hb1 hc hc1 p hα.2 le_rfl (by norm_num) hγ.2 h0 h1 h2 h3
  · have hz : α * β = 0 := le_antisymm (mul_nonpos_of_nonpos_of_nonneg p q) hαβ
    rcases mul_eq_zero.1 hz with rfl | rfl
    · exact case2_core ha ha1 hb hb1 hc hc1 le_rfl (by norm_num) q hβ.2 hγ.2 h0 h1 h2 h3
    · exact case2_core (α := -α) (β := 0) (γ := -γ) ha ha1 hb hb1 hc hc1 (by linarith) (by linarith) le_rfl (by norm_num) (by linarith) h0
        (by simpa using h1.negBC) h2.negAC (by simpa using h3.negAB)
  · exact case2_core (α := -α) (β := -β) (γ := -γ) ha ha1 hb hb1 hc hc1 (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      h0 h1.negBC h2.negAC h3.negAB

/-- Case 2: `ψ' = ψ`, `ψ(τ²) = -1`. -/
theorem case2 {a b c α β γ t0 t1 t2 t3 : ℝ}
    (ha : 1/2 < a) (ha1 : a ≤ 1) (hb : 1/2 < b) (hb1 : b ≤ 1) (hc : 1/2 < c) (hc1 : c ≤ 1)
    (hα : |α| ≤ 1) (hβ : |β| ≤ 1) (hγ : |γ| ≤ 1)
    (h0 : Tri a b c t0) (h1 : Tri a β γ t1) (h2 : Tri α b γ t2) (h3 : Tri α β (-c) t3) :
    t0 + t1 + t2 + t3 ≤ 2 := by
  by_cases h : 0 ≤ α * β
  · exact case2_pos ha ha1 hb hb1 hc hc1 hα hβ hγ h h0 h1 h2 h3
  by_cases h' : β * γ ≤ 0
  · -- exchange tests 01 and 11: (a,b,c) → (c,b,a), (α,β,γ) → (γ,-β,α)
    have := case2_pos (a := c) (b := b) (c := a) (α := γ) (β := -β) (γ := α) (t0 := t0) (t1 := t3) (t2 := t2) (t3 := t1)
      hc hc1 hb hb1 ha ha1 hγ (by simpa using hβ) hα (by nlinarith) h0.swap13
      (by simpa using h3.negBC.swap13.swap23.swap23) h2.swap13 (by simpa using h1.swap13.negBC)
    linarith
  · -- then αγ ≤ 0
    have h'' : α * γ ≤ 0 := by
      push Not at h h'
      by_contra hc'; push Not at hc'
      have := mul_pos h' hc'
      nlinarith [mul_self_nonneg γ]
    have := case2_pos (a := c) (b := a) (c := b) (α := γ) (β := -α) (γ := β) (t0 := t0) (t1 := t3) (t2 := t1) (t3 := t2)
      hc hc1 ha ha1 hb hb1 hγ (by simpa using hα) hβ (by nlinarith) h0.swap13.swap23
      (by simpa using h3.swap13.swap23.negAB) h1.swap13.swap23.swap23.swap23
      (by simpa using h2.swap13.swap23.negBC)
    linarith

/-- Case 1: `ψ` extends, but no function is close to an extension. -/
theorem case1 {a b c α β γ t0 t1 t2 t3 : ℝ}
    (ha : 1/2 < a) (hb : 1/2 < b) (hc : 1/2 < c)
    (hα : |α| ≤ 1 - a) (hβ : |β| ≤ 1 - b) (hγ : |γ| ≤ 1 - c)
    (h0 : Tri a b c t0) (h1 : Tri a β γ t1) (h2 : Tri α b γ t2) (h3 : Tri α β c t3) :
    t0 + t1 + t2 + t3 < 2 := by
  have ha1 : a ≤ 1 := by linarith [abs_nonneg α]
  have hb1 : b ≤ 1 := by linarith [abs_nonneg β]
  have hc1 : c ≤ 1 := by linarith [abs_nonneg γ]
  have pr : ∀ x y : ℝ, |x| ≤ 1/2 → |y| ≤ 1/2 → x * y ≤ 1/4 := by
    intro x y hx hy
    calc x * y ≤ |x * y| := le_abs_self _
      _ = |x| * |y| := abs_mul _ _
      _ ≤ 1/2 * (1/2) := mul_le_mul hx hy (abs_nonneg _) (by norm_num)
      _ = 1/4 := by norm_num
  have p1 := pr β γ (by linarith) (by linarith)
  have p2 := pr α γ (by linarith) (by linarith)
  have p3 := pr α β (by linarith) (by linarith)
  have e1 := h1.1.one (by linarith) ha1
  have e2 := h2.2.1.one (by linarith) hb1
  have e3 := h3.2.2.one (by linarith) hc1
  have z1 := h0.1.one (by linarith) ha1
  have A0 : 0 < 2*a-1 := by linarith
  have B0 : 0 < 2*b-1 := by linarith
  have C0 : 0 < 2*c-1 := by linarith
  have q1 := mul_nonneg A0.le (sub_nonneg.2 p1)
  have q2 := mul_nonneg B0.le (sub_nonneg.2 p2)
  have q3 := mul_nonneg C0.le (sub_nonneg.2 p3)
  have q4 := mul_nonneg A0.le (mul_nonneg (by linarith : (0:ℝ) ≤ b) (sub_nonneg.2 hc1))
  have q5 := mul_nonneg A0.le (sub_nonneg.2 hb1)
  have q6 := mul_nonneg B0.le (sub_nonneg.2 ha1)
  linarith

end DQ

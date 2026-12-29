import Rectangle.Wide
import Rectangle.Rigid
import Rectangle.Thin

namespace Rectangle
variable {a b B : ℝ}

theorem stackTen : Region 10 0 0.875 := by
  intro a b ha ha' hab p
  apply stack (m:=9) p (by decide) ha (ha.trans hab)
  have h₁ := pow_le_pow_left₀ ha ha' 2
  have h₂ := pow_le_pow_left₀ ha ha' 3
  have hf : 0 ≤ 20/9-a/81-2*a^2-a^3 := by linarith
  norm_num
  linarith only [mul_nonneg ha hf]

/-- A full two-by-five grid. Either one spread goes negative or both
are small enough for the coupled estimate including the tie. -/
theorem twoFive (z : Box 10 a b) (hb : b < B) (p q r : ℝ)
    (hc : (a/2)^2+(B/5)^2 < 1)
    (hp : (a/2)^2+p^2 ≤ 1) (hq : (B-4*p)^2+q^2 ≤ 1) (hr : (a-q)^2+r^2 ≤ 1)
    (done : B ≤ 4*r ∨ ∃ u : ℝ, (B-4*r)^2+u^2 ≤ 1 ∧
      (a < u ∨ a-u ≤ 1/8 ∧ B-4*r ≤ 1/8)) :
    (↑(10 : ℕ) : ℝ) ≤ (1+a)*(1+b) := by
  obtain ⟨g⟩ := cells z (m:=1+1) (k:=4+1)
    (by decide) (by decide) (show 0 ≤ a/2 by linarith [z.hx 0])
    (show 0 ≤ B/5 by linarith [z.hy 0]) (by norm_num; linarith) (by norm_num; linarith) hc
  have y₁ := (g.yStep (by decide) g.x0 hp).mono (v:=B-4*p) (by norm_num; linarith)
  have x₁ := (g.xStep (by decide) y₁ hq).mono (v:=a-q) (by norm_num)
  have y₂ := g.yStep (by decide) x₁ hr
  rcases done with e|⟨u,hu,e⟩
  · have hy := y₂.nonneg
    norm_num at hy
    linarith
  have y := y₂.mono (v:=B-4*r) (by norm_num; linarith)
  have x := (g.xStep (by decide) y hu).mono (v:=a-u) (by norm_num)
  rcases e with e|e
  · linarith [x.nonneg]
  exact g.rigid (by decide) (by decide) (by decide) (x.mono e.1) (y.mono e.2)

theorem narrow₁ : Region 10 0.875 0.98 := by
  intro a b ha ha' hab p
  by_contra! e
  norm_num at e
  obtain ⟨s,ea,eb⟩ := envelope (v:=4.3334) (z:=4.0506) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ha ha' (by linarith) e
  subst a
  apply e.not_ge
  change (↑(10 : ℕ) : ℝ) ≤ _
  refine twoFive p eb (mix s 0.8992 0.8717) (mix s 0.6763 0.8259) (mix s 0.9800 0.9880)
    ?_ ?_ ?_ ?_ (.inr ⟨mix s 0.9105 0.9951, ?_, .inl ?_⟩)
  all_goals first | endpoints | (unfold mix; linarith [s.lo,s.hi])

theorem narrow₂ : Region 10 0.98 1.04 := by
  intro a b ha ha' hab p
  by_contra! e
  norm_num at e
  obtain ⟨s,ea,eb⟩ := envelope (v:=4.0506) (z:=3.902) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ha ha' (by linarith) e
  subst a
  apply e.not_ge
  change (↑(10 : ℕ) : ℝ) ≤ _
  refine twoFive p eb (mix s 0.8717 0.8541) (mix s 0.8259 0.8741) (mix s 0.9880 0.9861)
    ?_ ?_ ?_ ?_ (.inr ⟨mix s 0.9951 0.999, ?_, .inr ⟨?_,?_⟩⟩)
  all_goals first | endpoints | (unfold mix; linarith [s.lo,s.hi])

theorem narrow₃ : Region 10 1.04 1.59 := by
  intro a b ha ha' hab p
  by_contra! e
  norm_num at e
  obtain ⟨s,ea,eb⟩ := envelope (v:=3.902) (z:=2.8611) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ha ha' (by linarith) e
  subst a
  apply e.not_ge
  change (↑(10 : ℕ) : ℝ) ≤ _
  refine twoFive p eb (mix s 0.8541 0.6066) (mix s 0.8741 0.9005) (mix s 0.9861 0.7242)
    ?_ ?_ ?_ ?_ (.inl ?_) <;> endpoints

theorem ten : Claim 10 := by
  apply normalize (by decide)
  intro a b ha hab p
  rcases le_total a 0.875 with h₁|h₁
  · exact stackTen ha h₁ hab p
  rcases le_total a 0.98 with h₂|h₂
  · exact narrow₁ h₁ h₂ hab p
  rcases le_total a 1.04 with h₃|h₃
  · exact narrow₂ h₂ h₃ hab p
  rcases le_total a 1.59 with h₄|h₄
  · exact narrow₃ h₃ h₄ hab p
  rcases le_total a 1.73 with h₅|h₅
  · exact wide₁ h₄ h₅ hab p
  rcases le_total a 1.86 with h₆|h₆
  · exact wide₂ h₅ h₆ hab p
  rcases le_total a 2.163 with h₇|h₇
  · exact wide₃ h₆ h₇ hab p
  norm_num
  nlinarith [(show 2.163 ≤ b from h₇.trans hab)]

#print axioms ten

end Rectangle

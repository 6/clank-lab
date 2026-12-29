import Margin

namespace Rectangle.Stability
variable {a b B : ℝ}

def Strip (l u : ℝ) : Prop :=
  ∀ {a b : ℝ}, l ≤ a → a ≤ u → a ≤ b → ∀ p : Box 10 a b, (1+a)*(1+b) < 10.00005 →
    Close p 1 4 ((1+a)*(1+b)-10)

theorem twoFive (z : Box 10 a b) (hb : b < B) (p q r : ℝ)
    (hc : (a/2)^2+(B/5)^2 < 1)
    (hp : (a/2)^2+p^2 ≤ 1) (hq : (B-4*p)^2+q^2 ≤ 1) (hr : (a-q)^2+r^2 ≤ 1)
    (done : B ≤ 4*r ∨ ∃ u : ℝ, (B-4*r)^2+u^2 ≤ 1 ∧
      (a < u ∨ a-u ≤ 1/8 ∧ B-4*r ≤ 1/8)) :
    Close z 1 4 ((1+a)*(1+b)-10) := by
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
  simpa using closeGrid g (by decide) (by decide)
    (by decide) (x.mono e.1) (y.mono e.2)

theorem narrow₁ : Strip 0.875 0.98 := by
  intro a b ha ha' hab p e
  obtain ⟨s,ea,eb⟩ := envelope (v:=4.3334) (z:=4.0506) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ha ha' (by linarith) e
  subst a
  refine twoFive p eb (mix s 0.8992 0.8717) (mix s 0.6763 0.8259) (mix s 0.9800 0.9880)
    ?_ ?_ ?_ ?_ (.inr ⟨mix s 0.9105 0.9951, ?_, .inl ?_⟩)
  all_goals first | endpoints | (unfold mix; linarith [s.lo,s.hi])

theorem narrow₂ : Strip 0.98 1.04 := by
  intro a b ha ha' hab p e
  obtain ⟨s,ea,eb⟩ := envelope (v:=4.0506) (z:=3.902) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ha ha' (by linarith) e
  subst a
  refine twoFive p eb (mix s 0.8717 0.8541) (mix s 0.8259 0.8741) (mix s 0.9880 0.9861)
    ?_ ?_ ?_ ?_ (.inr ⟨mix s 0.9951 0.999, ?_, .inr ⟨?_,?_⟩⟩)
  all_goals first | endpoints | (unfold mix; linarith [s.lo,s.hi])

theorem narrow₃ : Strip 1.04 1.59 := by
  intro a b ha ha' hab p e
  obtain ⟨s,ea,eb⟩ := envelope (v:=3.902) (z:=2.8611) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ha ha' (by linarith) e
  subst a
  refine twoFive p eb (mix s 0.8541 0.6066) (mix s 0.8741 0.9005) (mix s 0.9861 0.7242)
    ?_ ?_ ?_ ?_ (.inl ?_) <;> endpoints

theorem stableTen (p : Box 10 a b) (ha : 0 ≤ a) (hab : a ≤ b)
    (e : (1+a)*(1+b) < 10.00005) :
    Close p 0 9 ((1+a)*(1+b)-10) ∨ Close p 1 4 ((1+a)*(1+b)-10) := by
  rcases le_total a (1/16) with h₀|h₀
  · left
    simpa using row p (k:=9) (by decide) (by decide) (by decide)
      ha h₀ hab (by norm_num; linarith)
  rcases le_total a 0.875 with h₁|h₁
  · exact (stacked (k:=9) (v:=8.412) (z:=4.3334) p (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h₀ h₁ hab (by norm_num) e).elim
  rcases le_total a 0.98 with h₂|h₂
  · exact .inr (narrow₁ h₁ h₂ hab p e)
  rcases le_total a 1.04 with h₃|h₃
  · exact .inr (narrow₂ h₂ h₃ hab p e)
  rcases le_total a 1.59 with h₄|h₄
  · exact .inr (narrow₃ h₃ h₄ hab p e)
  rcases le_total a 1.73 with h₅|h₅
  · have z := wide₁ h₄ h₅ hab p
    norm_num at z
    linarith
  rcases le_total a 1.86 with h₆|h₆
  · have z := wide₂ h₅ h₆ hab p
    norm_num at z
    linarith
  rcases le_total a 2.163 with h₇|h₇
  · have z := wide₃ h₆ h₇ hab p
    norm_num at z
    linarith
  nlinarith [(show 2.163 ≤ b from h₇.trans hab)]

#print axioms stableTen

end Rectangle.Stability

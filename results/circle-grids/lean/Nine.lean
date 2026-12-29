import Margin

namespace Rectangle.Stability

variable {a b : ℝ}

theorem almostSquare (p : Box 9 a b) (ha : 1.54 ≤ a) (hab : a ≤ b)
    (e : (1+a)*(1+b) < 9.00005) :
    Close p 2 2 ((1+a)*(1+b)-9) := by
  have ha' : a ≤ 2.001 := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ a-2.001 by linarith) (show 0 ≤ b-2.001 by linarith)]
  obtain ⟨s,ea,eb⟩ := envelope (v:=2.544) (z:=2.001) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ha ha' (by linarith) e
  have hs := s.lo
  have hs' := s.hi
  unfold mix at ea eb
  obtain ⟨g⟩ := cells p (m:=2+1) (k:=2+1)
    (w:=mix s (1.54/3) 0.667) (h:=mix s 0.848 0.667)
    (by decide) (by decide) (by unfold mix; linarith) (by unfold mix; linarith)
    (by norm_num; unfold mix; linarith) (by norm_num; unfold mix; linarith)
    (by endpoints)
  have x₁ := (g.xStep (by decide) g.y0 (d:=mix s 0.529 0.745)
    (by endpoints)).mono (v:=mix s 0.482 0.511) (by norm_num; unfold mix; linarith)
  have y₁ := (g.yStep (by decide) x₁ (d:=mix s 0.876 0.859)
    (by endpoints)).mono (v:=mix s 0.792 0.283) (by norm_num; unfold mix; linarith)
  have x₂ := (g.xStep (by decide) y₁ (d:=mix s 0.610 0.959)
    (by endpoints)).mono (v:=mix s 0.320 0.083) (by norm_num; unfold mix; linarith)
  have y₂ := g.yStep (by decide) x₂ (d:=mix s 0.947 0.996) (by endpoints)
  exact squareClose g ha ha' (g.x0.mono (by unfold mix; linarith))
    (y₂.mono (by norm_num; unfold mix; linarith)) e

theorem stableNine (p : Box 9 a b) (ha : 0 ≤ a) (hab : a ≤ b)
    (e : (1+a)*(1+b) < 9.00005) :
    Close p 0 8 ((1+a)*(1+b)-9) ∨ Close p 2 2 ((1+a)*(1+b)-9) := by
  rcases le_total a (1/16) with h₀|h₀
  · left
    simpa using row p (k:=8) (by decide) (by decide) (by decide) ha h₀ hab (by norm_num; linarith)
  rcases le_total a 0.88 with h₁|h₁
  · exact (stacked (k:=8) (v:=7.471) (z:=3.788) p (by decide)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) h₀ h₁ hab (by norm_num) e).elim
  rcases le_total a 0.91 with h₂|h₂
  · have z := transition h₁ h₂ hab p
    norm_num at z
    linarith
  rcases le_total a 1.04 with h₃|h₃
  · have z := fiveRows h₂ h₃ hab p
    norm_num at z
    linarith
  rcases le_total a 1.54 with h₄|h₄
  · have z := middle h₃ h₄ hab p
    norm_num at z
    linarith
  exact .inr (almostSquare p h₄ hab e)

#print axioms stableNine

end Rectangle.Stability

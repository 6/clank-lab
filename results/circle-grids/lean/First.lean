import Near

namespace Rectangle.Stability

theorem control {a b : ℝ} (p : Box 8 a b)
    (ha : 0.98 ≤ a) (ha' : a ≤ 1.02)
    (e : (1+a)*(1+b) < 8.00005) : Close p 1 3 ((1+a)*(1+b)-8) := by
  have hb : b ≤ 3.044 := by
    by_contra! z
    nlinarith only [e, ha, z, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr z.le)]
  obtain ⟨g⟩ := cells p (m:=1+1) (k:=3+1) (w:=0.51) (h:=0.761)
    (by decide) (by decide) (by norm_num) (by norm_num) (by norm_num; linarith)
    (by norm_num; linarith) (by norm_num)
  have x₁ := (g.xStep (by decide) g.y0 (d:=0.648) (by norm_num)).mono
    (v:=0.372) (by norm_num; linarith)
  have y₁ := (g.yStep (by decide) x₁ (d:=0.928) (by norm_num)).mono
    (v:=0.26) (by norm_num; linarith)
  have x₂ := (g.xStep (by decide) y₁ (d:=0.965) (by norm_num)).mono
    (v:=0.055) (by norm_num; linarith)
  have y₂ := g.yStep (by decide) x₂ (d:=0.998) (by norm_num)
  simpa only [Nat.cast_ofNat] using closeGrid g (by decide) (by decide)
    (by decide) (x₂.mono (by norm_num)) (y₂.mono (by norm_num; linarith))

#print axioms control

end Rectangle.Stability

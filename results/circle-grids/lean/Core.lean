import Near

namespace Rectangle.Stability

variable {a b w h : ℝ} {k n : ℕ}

theorem row (p : Box n a b) (hn : 1*(k+1) = n) (hk : k ≤ 9) (hl : 8 ≤ k)
    (ha : 0 ≤ a) (ha' : a ≤ 1/16) (hab : a ≤ b)
    (e : (1+a)*(1+b) < (n : ℝ)+0.00005) :
    Close p 0 k ((1+a)*(1+b)-n) := by
  have : NeZero n := ⟨by omega⟩
  have hn' : (n : ℝ) = (k : ℝ)+1 := by simpa using congrArg (fun i : ℕ => (i : ℝ)) hn.symm
  have hb : b < k+0.00005 := by nlinarith only [e,ha,mul_nonneg ha (ha.trans hab),hn']
  have hk' : (k : ℝ) ≤ 9 := by exact_mod_cast hk
  have hl' : (8 : ℝ) ≤ k := by exact_mod_cast hl
  obtain ⟨g⟩ := cells p (m:=0+1) (k:=k+1) (h:=0.92)
    (by decide) (by omega) ha (by norm_num) (by norm_num)
    (by push_cast; linarith) (by nlinarith)
  have sx := g.x0.mono (show a ≤ 1/8 by linarith)
  have sy := g.yStep hn sx (d:=0.99) (by norm_num)
  exact closeGrid g hn (by decide) (by omega) sx (sy.mono (by linarith))

theorem stacked {N l u v z : ℝ} (p : Box (k+1) a b) (hk : 0 < k)
    (hlu : l < u) (hvz : z ≤ v)
    (hl : N ≤ (1+l)*(1+v)) (hu : N ≤ (1+u)*(1+z))
    (d₁ : l^2+(v/k)^2 < 1) (d₂ : u^2+(z/k)^2 < 1)
    (ha : l ≤ a) (ha' : a ≤ u) (hab : a ≤ b) (hp : 0 < l)
    (e : (1+a)*(1+b) < N) : False := by
  obtain ⟨s,ea,eb⟩ := envelope hlu hvz hl hu ha ha' (by linarith) e
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have hb : 0 ≤ b := by linarith
  obtain ⟨i,j,hn,hy⟩ := collision hk (show 0 ≤ b/k by positivity) (by omega : k < k+1)
    p.y (fun i => ⟨(p.hy i).1, by rw [mul_div_cancel₀ _ hk'.ne']; exact (p.hy i).2⟩)
  have hx : |p.x i-p.x j| ≤ a := by
    rw [abs_le]; constructor <;> linarith only [p.hx i,p.hx j]
  have ht := mix_open s d₁ d₂
  rw [← ea, ← mixDiv] at ht
  linarith only [ht, p.sep i j hn, small_sq hx, small_sq hy,
    pow_le_pow_left₀ (show 0 ≤ b/k by positivity)
      (div_le_div_of_nonneg_right eb.le hk'.le) 2]

theorem chord {x : ℝ} (hl : 0 ≤ x) (hu : x ≤ 0.667) :
    x^2 + (1-2*x/5)^2 ≤ 1 := by nlinarith

theorem squareClose {p : Box 9 a b} (g : Cells (2+1) (2+1) p w h)
    (ha : 1.54 ≤ a) (ha' : a ≤ 2.001)
    (sx : Across g.c p.x 0.667) (sy : Across g.r p.y 0.667)
    (e : (1+a)*(1+b) < 9.00005) : Close p 2 2 ((1+a)*(1+b)-9) := by
  obtain ⟨X,hx,hsx,hminx⟩ := worst g.c p.x
  obtain ⟨Y,hy,hsy,hminy⟩ := worst g.r p.y
  have u := hminx _ (g.xStep (by decide) hsy (chord hy (hminy _ sy)))
  have v := hminy _ (g.yStep (by decide) hsx (chord hx (hminx _ sx)))
  norm_num at u v
  have hz : 2*X/5+Y/25 ≤ 6*(a-2)/5+(b-2) := by linarith
  have hz' : 6*(a-2)/5+(b-2) < 0.001 := by
    by_contra! r
    linarith only [e, ha, mul_le_mul_of_nonneg_left r (show 0 ≤ 1+a by linarith),
      mul_nonneg (sub_nonneg.mpr ha') (show 0 ≤ a-1.5 by linarith),ha']
  have t := closeGrid g (by decide) (by decide) (by decide)
    (hsx.mono (by linarith)) (hsy.mono (by linarith))
  norm_num at t
  exact t

end Rectangle.Stability

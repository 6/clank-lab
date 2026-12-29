import Rectangle.Rigid
import Rectangle.Interpolate

namespace Rectangle
variable {a b h w : ℝ} {p : Box 9 a b}

theorem chord_gap {t : ℝ} (hl : 0 ≤ t) (hu : t ≤ 2/3) :
    t^2 + (1-2*t/5)^2 ≤ 1 := by nlinarith

theorem nearSquare (g : Cells (2+1) (2+1) p w h)
    (ha : 1.54 ≤ a) (ha' : a ≤ 2) (sy : Across g.r p.y (2/3))
    (sx : Across g.c p.x (2/3)) : 9 ≤ (1+a)*(1+b) := by
  obtain ⟨X,hx,hsx,hminx⟩ := worst g.c p.x
  obtain ⟨Y,hy,hsy,hminy⟩ := worst g.r p.y
  have u := hminx _ (g.xStep (by decide) hsy (chord_gap hy (hminy _ sy)))
  have v := hminy _ (g.yStep (by decide) hsx (chord_gap hx (hminx _ sx)))
  norm_num at u v
  have z : 0 ≤ 6*(a-2)/5 + (b-2) := by linarith
  nlinarith only [mul_nonneg (show 0 ≤ 1+a by linarith) z,
    mul_nonneg (show 0 ≤ a-1.5 by linarith) (sub_nonneg.mpr ha')]

theorem square : Region 9 1.54 2 := by
  intro a b ha ha' hab p
  by_contra! e
  norm_num at e
  obtain ⟨s,ea,eb⟩ := envelope (v:=2.544) (z:=2.001) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ha ha' (by linarith) e
  have hs := s.lo
  have hs' := s.hi
  unfold mix at ea eb
  obtain ⟨g⟩ := cells p (m:=2+1) (k:=2+1)
    (w:=mix s (1.54/3) (2/3)) (h:=mix s 0.848 0.667)
    (by decide) (by decide) (by unfold mix; linarith) (by unfold mix; linarith)
    (by norm_num; unfold mix; linarith) (by norm_num; unfold mix; linarith)
    (mix_open s (by norm_num) (by norm_num))
  have x₁ := (g.xStep (by decide) g.y0 (d:=mix s 0.529 0.745)
    (mix_disk s (by norm_num) (by norm_num))).mono (v:=mix s 0.482 0.510)
    (by norm_num; unfold mix; linarith)
  have y₁ := (g.yStep (by decide) x₁ (d:=mix s 0.876 0.860)
    (mix_disk s (by norm_num) (by norm_num))).mono (v:=mix s 0.792 0.281)
    (by norm_num; unfold mix; linarith)
  have x₂ := (g.xStep (by decide) y₁ (d:=mix s 0.610 0.959)
    (mix_disk s (by norm_num) (by norm_num))).mono (v:=mix s 0.320 0.082)
    (by norm_num; unfold mix; linarith)
  have y₂ := g.yStep (by decide) x₂ (d:=mix s 0.947 0.996)
    (mix_disk s (by norm_num) (by norm_num))
  exact e.not_ge (nearSquare g ha ha' (y₂.mono (by norm_num; unfold mix; linarith))
    (g.x0.mono (by unfold mix; linarith)))

theorem middle : Region 9 1.04 1.54 := by
  intro a b ha ha' hab p
  by_contra! e
  norm_num at e
  obtain ⟨s,ea,eb⟩ := envelope (v:=3.412) (z:=2.544) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ha ha' (by linarith) e
  have hs := s.lo
  have hs' := s.hi
  unfold mix at ea eb
  obtain ⟨g⟩ := cells p (m:=2) (k:=4) (w:=mix s 0.52 0.77) (h:=mix s 0.853 0.636)
    (by decide) (by decide) (by unfold mix; linarith) (by unfold mix; linarith)
    (by norm_num; unfold mix; linarith) (by norm_num; unfold mix; linarith)
    (mix_open s (by norm_num) (by norm_num))
  exact g.noRoom (by decide)

end Rectangle

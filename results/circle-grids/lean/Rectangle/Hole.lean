import Rectangle.Spreads
import Rectangle.Interpolate

namespace Rectangle
variable {a b w h d u v : ℝ} {p : Box 9 a b}

theorem pair_span {f : Fin 5 → ℝ} {r : Fin 5}
    (lo : 0 ≤ f 0) (hi : f 4 ≤ b)
    (basic : ∀ i j, i < j → u ≤ f j - f i)
    (extra : ∀ i j, i < j → i ≠ r → j ≠ r → v ≤ f j - f i) :
    2*u+2*v ≤ b := by
  have h01 := basic 0 1 (by decide)
  have h12 := basic 1 2 (by decide)
  have h23 := basic 2 3 (by decide)
  have h34 := basic 3 4 (by decide)
  fin_cases r
  · linarith [extra 1 2 (by decide) (by decide) (by decide),
      extra 2 3 (by decide) (by decide) (by decide)]
  · linarith [extra 2 3 (by decide) (by decide) (by decide),
      extra 3 4 (by decide) (by decide) (by decide)]
  · linarith [extra 0 1 (by decide) (by decide) (by decide),
      extra 3 4 (by decide) (by decide) (by decide)]
  · linarith [extra 0 1 (by decide) (by decide) (by decide),
      extra 1 2 (by decide) (by decide) (by decide)]
  · linarith [extra 0 1 (by decide) (by decide) (by decide),
      extra 1 2 (by decide) (by decide) (by decide)]

theorem hole (g : Cells 2 5 p w h)
    (hd : h^2+d^2 ≤ 1) (hu : w^2+u^2 ≤ 1)
    (hv : (a-d)^2+v^2 ≤ 1) : 2*u+2*v ≤ b := by
  obtain ⟨c,r,fill⟩ := g.oneHole (by decide)
  have hc : c.rev ≠ c := by fin_cases c <;> decide
  choose f hf using fun i => fill c.rev i (Or.inl hc)
  have yn (i j) (he : i < j) : g.r (f i) < g.r (f j) := by
    rw [(hf i).2,(hf j).2]; exact he
  have floor (i j) (he : i < j) {t z : ℝ}
      (dx : |p.x (f j)-p.x (f i)| ≤ t) (hz : t^2+z^2 ≤ 1) :
      z ≤ p.y (f j)-p.y (f i) := by
    have hne : f j ≠ f i := fun e => (yn i j he).ne' (congrArg _ e)
    have hy := gap (p.sep _ _ hne) dx hz
    rwa [abs_of_nonneg (sub_nonneg.mpr (g.yord _ _ (yn i j he)))] at hy
  have side (i) (hgood : i ≠ r) :
      (c < c.rev → d ≤ p.x (f i)) ∧ (c.rev < c → p.x (f i) ≤ a-d) := by
    obtain ⟨j,hj,hjr⟩ := fill c i (Or.inr hgood)
    have hne : f i ≠ j :=
      fun e => hc ((hf i).1.symm.trans ((congrArg _ e).trans hj))
    have ds := p.sep _ _ hne
    rw [add_comm] at ds
    have z := gap ds (g.y0 _ _ ((hf i).2.trans hjr.symm)) hd
    constructor
    · intro e
      have hle := g.xord j (f i) (by rw [hj,(hf i).1]; exact e)
      rw [abs_of_nonneg (sub_nonneg.mpr hle)] at z
      linarith only [z,(p.hx j).1]
    · intro e
      have hle := g.xord (f i) j (by rw [hj,(hf i).1]; exact e)
      rw [abs_of_nonpos (sub_nonpos.mpr hle)] at z
      linarith only [z,(p.hx j).2]
  apply pair_span (f:=fun i => p.y (f i)) (r:=r) (p.hy _).1 (p.hy _).2
  · intro i j he
    exact floor i j he (g.x0 _ _ ((hf j).1.trans (hf i).1.symm)) hu
  · intro i j he ei ej
    apply floor i j he _ hv
    rw [abs_le]
    rcases lt_or_gt_of_ne hc with h1 | h2
    · constructor <;> linarith only [(side i ei).2 h1,(side j ej).2 h1,
        (p.hx (f i)).1,(p.hx (f j)).1]
    · constructor <;> linarith only [(side i ei).1 h2,(side j ej).1 h2,
        (p.hx (f i)).2,(p.hx (f j)).2]

theorem fiveRows : Region 9 0.91 1.04 := by
  intro a b ha ha' hab p
  by_contra! e
  norm_num at e
  obtain ⟨s,ea,eb⟩ := envelope (v:=3.713) (z:=3.412) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ha ha' (by linarith) e
  have hs := s.lo
  have hs' := s.hi
  unfold mix at ea eb
  obtain ⟨g⟩ := cells p (m:=2) (k:=5) (w:=mix s 0.455 0.52) (h:=mix s 0.7426 0.6824)
    (by decide) (by decide) (by unfold mix; linarith) (by unfold mix; linarith)
    (by norm_num; unfold mix; linarith) (by norm_num; unfold mix; linarith)
    (mix_open s (by norm_num) (by norm_num))
  have z := hole g (d:=mix s 0.669 0.73) (u:=mix s 0.89 0.854) (v:=mix s 0.97 0.95)
    (mix_disk s (by norm_num) (by norm_num)) (mix_disk s (by norm_num) (by norm_num))
    (by rw [show a-mix s 0.669 0.73 = mix s 0.241 0.31 by unfold mix; linarith]
        exact mix_disk s (by norm_num) (by norm_num))
  unfold mix at z
  linarith

end Rectangle

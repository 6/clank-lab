import Rectangle.Cells

namespace Rectangle

structure Weight where
  t : ℝ
  lo : 0 ≤ t
  hi : t ≤ 1

def mix (s : Weight) (x y : ℝ) : ℝ := (1-s.t)*x + s.t*y

variable {x y x' y' l u v z a b N : ℝ}

theorem mix_le (s : Weight) (h : x ≤ x') (g : y ≤ y') :
    mix s x y ≤ mix s x' y' :=
  add_le_add (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr s.hi))
    (mul_le_mul_of_nonneg_left g s.lo)

theorem mix_const (s : Weight) (x : ℝ) : mix s x x = x := by unfold mix; ring

theorem mix_sq (s : Weight) (x y : ℝ) : (mix s x y)^2 ≤ mix s (x^2) (y^2) := by
  have w := mul_nonneg (mul_nonneg s.lo (sub_nonneg.mpr s.hi)) (sq_nonneg (x-y))
  unfold mix
  linarith only [w]

theorem mix_disk (s : Weight) (h : x^2 + y^2 ≤ 1) (g : x'^2 + y'^2 ≤ 1) :
    (mix s x x')^2 + (mix s y y')^2 ≤ 1 := by
  have t := mix_le s h g
  rw [mix_const] at t
  have m := mix_sq s x x'
  have n := mix_sq s y y'
  unfold mix at *
  linarith only [m,n,t]

theorem mix_open (s : Weight) (h : x^2 + y^2 < 1) (g : x'^2 + y'^2 < 1) :
    (mix s x x')^2 + (mix s y y')^2 < 1 := by
  have ht : mix s (x^2+y^2) (x'^2+y'^2) < 1 := by
    unfold mix
    rcases eq_or_lt_of_le s.lo with e|e
    · simpa [← e] using h
    · nlinarith only [mul_lt_mul_of_pos_left g e,
        mul_le_mul_of_nonneg_left h.le (sub_nonneg.mpr s.hi)]
  have m := mix_sq s x x'
  have n := mix_sq s y y'
  unfold mix at *
  linarith only [m,n,ht]

/-- A chord between outer estimates of the hyperbola bounds every
potential counterexample on the whole interval. -/
theorem envelope (hlu : l < u) (hvz : z ≤ v)
    (hl : N ≤ (1+l)*(1+v)) (hu : N ≤ (1+u)*(1+z))
    (ha : l ≤ a) (ha' : a ≤ u) (hp : 0 < 1+a) (hc : (1+a)*(1+b) < N) :
    ∃ s : Weight, a = mix s l u ∧ b < mix s v z := by
  have hd := sub_pos.mpr hlu
  let s : Weight := ⟨(a-l)/(u-l), div_nonneg (sub_nonneg.mpr ha) hd.le,
    (div_le_one hd).mpr (by linarith)⟩
  have e : a = mix s l u := by
    unfold mix s
    dsimp
    field_simp
    ring
  have ht := mix_le s hl hu
  rw [mix_const] at ht
  have hq : N ≤ (1+a)*(1+mix s v z) := by
    have w := mul_nonneg (mul_nonneg s.lo (sub_nonneg.mpr s.hi))
      (mul_nonneg hd.le (sub_nonneg.mpr hvz))
    rw [e]
    unfold mix at *
    linarith only [ht,w]
  refine ⟨s,e,?_⟩
  exact lt_of_add_lt_add_left (lt_of_mul_lt_mul_left (hc.trans_le hq) hp.le)

end Rectangle

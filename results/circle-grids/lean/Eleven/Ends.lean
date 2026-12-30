import Eleven.Cover
import Rectangle.Interpolate

namespace Eleven
open Rectangle

/-- Horizontal steps are r√3 and vertical steps are r. -/
private def col (i : I) : ℤ :=
  if i.val < 4 then 0 else if i.val < 7 then 1 else 2

private def level (i : I) : ℤ :=
  if i.val < 4 then 2*i.val else if i.val < 7 then 2*((i.val : ℤ)-4)+1
  else 2*((i.val : ℤ)-7)

theorem sharp (r : ℝ) (hr : 0 < r) :
    ∃ W H x y, Packing (n := 11) r W H x y ∧ W*H = area r := by
  have bx : ∀ i, 0 ≤ col i ∧ col i ≤ 2 := by decide
  have by' : ∀ i, 0 ≤ level i ∧ level i ≤ 6 := by decide
  have bs : ∀ i j, i ≠ j → 4 ≤ 3*(col i-col j)^2 + (level i-level j)^2 := by decide
  let x (i : I) := r + (col i : ℝ)*(r*√3)
  let y (i : I) := r + (level i : ℝ)*r
  refine ⟨2*r*(1+√3),8*r,x,y,packing_iff.mpr ⟨hr,?_,?_,?_⟩,by unfold area; ring⟩
  · intro i
    have t : 0 ≤ (col i : ℝ) ∧ (col i : ℝ) ≤ 2 := by exact_mod_cast bx i
    have g : 0 ≤ r*√3 := by positivity
    unfold x
    constructor <;> linarith only [mul_nonneg t.1 g,mul_le_mul_of_nonneg_right t.2 g]
  · intro i
    have t : 0 ≤ (level i : ℝ) ∧ (level i : ℝ) ≤ 6 := by exact_mod_cast by' i
    unfold y
    constructor <;> linarith only [mul_nonneg t.1 hr.le,mul_le_mul_of_nonneg_right t.2 hr.le]
  · intro i j h
    have t : (4:ℝ) ≤ 3*((col i : ℝ)-col j)^2 + ((level i : ℝ)-level j)^2 := by
      exact_mod_cast bs i j h
    unfold x y
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    linear_combination r^2 * t - (r*((col i : ℝ)-col j))^2 * hs

theorem thin {a b : ℝ} (p : Box 11 a b) (sm : Small a b)
    (ha : 0 ≤ a) (hu : a ≤ 7/8) : False := by
  obtain ⟨s,ea,eb⟩ := envelope (v:=9.93) (z:=4.83) (by norm_num : (0:ℝ) < 7/8)
    (by norm_num) (by norm_num) (by norm_num) ha hu (by linarith) (small_upper sm)
  have hb := (p.hy 0).1.trans (p.hy 0).2
  obtain ⟨i,j,hn,hy⟩ := collision (by decide : 0 < 10) (show 0 ≤ b/10 by positivity)
    (by decide : 10 < 11) p.y (fun i => ⟨(p.hy i).1,by push_cast; linarith [(p.hy i).2]⟩)
  have hx : |p.x i-p.x j| ≤ a := by
    rw [abs_le]; constructor <;> linarith only [p.hx i,p.hx j]
  have t := mix_open s (by norm_num : (0:ℝ)^2 + (9.93/10)^2 < 1)
    (by norm_num : (7/8:ℝ)^2 + (4.83/10)^2 < 1)
  rw [← ea] at t
  have hh : b/10 ≤ mix s (9.93/10) (4.83/10) := by
    unfold mix at eb ⊢
    linarith
  linarith only [p.sep i j hn, small_sq hx, small_sq (hy.trans hh), t]

end Eleven

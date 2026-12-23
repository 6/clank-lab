import Gasull.Normal

/-! Ordering of the curvature coefficient on the two branches. -/

open Set Real

namespace Gasull

/-- The two roots of the quadratic part in the slope variable. -/
noncomputable def root0 (a b k : ℝ) : ℝ := k/b + a
noncomputable def rootS (a b k l : ℝ) : ℝ :=
  root0 a b k - (1 + root0 a b k^2)/(k/b + l)

noncomputable def slope (a b k t : ℝ) : ℝ :=
  (-b*sin t + (k + a*b)*cos t)/lin a b k t

noncomputable def scale (a b k l : ℝ) : ℝ := (k/b + l)/((1 + root0 a b k^2)^2*b^2)

/-- `K` as a cubic in the slope. -/
noncomputable def cubic (a s0 s1 S : ℝ) : ℝ :=
  (1 + S^2)*(2*S - s0 - s1) - (S + a)*(S - s0)*(S - s1)

theorem slope_sub_root0 {a b k t : ℝ} (hb : b ≠ 0) (hM : lin a b k t ≠ 0) :
    slope a b k t - root0 a b k = -(1 + root0 a b k^2)*(b*sin t)/lin a b k t := by
  unfold slope root0 at *
  field_simp
  unfold lin
  ring

theorem slope_sub_rootS {a b k l t : ℝ} (hb : b ≠ 0) (hM : lin a b k t ≠ 0)
    (hH : k/b + l ≠ 0) (hs : sin t ≠ 0) :
    slope a b k t - rootS a b k l
      = -(1 + root0 a b k^2)*(b*quad a l t)/(sin t*lin a b k t*(k/b + l)) := by
  have h := slope_sub_root0 hb hM
  have e : lin a b k t = b*(k/b + l)*sin t - b*quad a l t/sin t := by
    unfold lin quad; field_simp; ring
  have h2 : slope a b k t - rootS a b k l
      = (slope a b k t - root0 a b k) + (1 + root0 a b k^2)/(k/b + l) := by unfold rootS; ring
  rw [h2, h]
  generalize root0 a b k = s0 at *
  generalize k/b + l = H at *
  have e' : b*quad a l t = (b*H*sin t - lin a b k t)*sin t := by rw [e]; field_simp; ring
  rw [e']
  field_simp
  ring

theorem cur_eq {a b k l t : ℝ} (hb : b ≠ 0) (hM : lin a b k t ≠ 0) (hH : k/b + l ≠ 0)
    (hs : sin t ≠ 0) (hC : quad a l t ≠ 0) :
    cur a b k l t = scale a b k l*cubic a (root0 a b k) (rootS a b k l) (slope a b k t) := by
  have h0 := slope_sub_root0 hb hM
  have h1 := slope_sub_rootS hb hM hH hs
  have hp : (0:ℝ) < 1 + root0 a b k^2 := by positivity
  have hsq : 1 + slope a b k t^2 = (1 + root0 a b k^2)*b^2/lin a b k t^2 := by
    have := sin_sq_add_cos_sq t
    unfold slope root0
    field_simp
    unfold lin
    linear_combination (b^2 + (k + a*b)^2)*this
  have e2 : 2*slope a b k t - root0 a b k - rootS a b k l
      = -(1 + root0 a b k^2)*b*(sin t^2*(k/b+l) + quad a l t)/(sin t*lin a b k t*(k/b + l)) := by
    rw [show 2*slope a b k t - root0 a b k - rootS a b k l
      = (slope a b k t - root0 a b k) + (slope a b k t - rootS a b k l) by ring, h0, h1]
    generalize k/b + l = H at *
    field_simp
    ring
  unfold cubic
  rw [hsq, e2, h0, h1, scale]
  have e3 : (2*(l - a)*sin t*cos t - (cos t^2 - sin t^2))*lin a b k t*sin t
      = b*(sin t^2*(k/b+l) + quad a l t)
        + 2*(-b*sin t + (k + a*b)*cos t)*quad a l t*sin t := by
    have := sin_sq_add_cos_sq t
    unfold lin quad
    field_simp
    linear_combination (b*sin t*(2*l-a) + k*sin t - b*cos t)*this
  have e4 : cur a b k l t = (slope a b k t - a)*quad a l t/lin a b k t^2
      - (2*(l - a)*sin t*cos t - (cos t^2 - sin t^2))/lin a b k t^2 := by
    unfold cur slope; field_simp; ring
  have e5 : (2*(l - a)*sin t*cos t - (cos t^2 - sin t^2))
      = (b*(sin t^2*(k/b+l) + quad a l t)
        + 2*(-b*sin t + (k + a*b)*cos t)*quad a l t*sin t)/(lin a b k t*sin t) := by
    rw [← e3]; field_simp
  have e6 : (-b*sin t + (k + a*b)*cos t) = slope a b k t*lin a b k t := by
    unfold slope; field_simp
  rw [e4, e5, e6]
  generalize slope a b k t = S at *
  generalize root0 a b k = s0 at *
  generalize lin a b k t = M at *
  generalize quad a l t = C at *
  generalize k/b + l = H at *
  field_simp
  ring

theorem cubic_sub0 (a s0 s1 S : ℝ) : cubic a s0 s1 S - cubic a s0 s1 s0
    = (S - s0)*(S^2 + 2 + s0^2 + (s0 - a)*(S - s1)) := by unfold cubic; ring

theorem cubic_subS (a s0 s1 S : ℝ) : cubic a s0 s1 S - cubic a s0 s1 s1
    = (S - s1)*(S^2 + 2 + s1^2 + (s1 - a)*(S - s0)) := by unfold cubic; ring

end Gasull

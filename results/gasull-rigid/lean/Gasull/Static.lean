import Gasull.Arcs

/-! Comparison of the two logarithmic coordinates at a fixed angle. -/

open Set Filter Topology Real

namespace Gasull

/-- The positive solution of `x - 1/x = v`. -/
noncomputable def root (v : ℝ) : ℝ := (v + √(v^2 + 4))/2

theorem root_pos (v : ℝ) : 0 < root v := by
  have h : |v| < √(v^2 + 4) := by
    rw [← sqrt_sq_eq_abs]; exact sqrt_lt_sqrt (sq_nonneg v) (by linarith)
  have := neg_abs_le v
  unfold root; linarith

theorem root_sq (v : ℝ) : root v^2 = v*root v + 1 := by
  have h := sq_sqrt (show 0 ≤ v^2 + 4 by positivity)
  unfold root; nlinarith

theorem root_eq (v : ℝ) : root v - 1/root v = v := by
  have h := root_pos v
  have h2 := root_sq v
  field_simp; linarith

theorem root_unique {x v : ℝ} (hx : 0 < x) (h : x - 1/x = v) : x = root v := by
  have h1 := root_pos v
  have h2 := root_eq v
  by_contra hne
  rcases lt_or_gt_of_ne hne with h3 | h3
  · have := one_div_lt_one_div_of_lt hx h3; linarith
  · have := one_div_lt_one_div_of_lt h1 h3; linarith

theorem root_strictMono : StrictMono root := by
  intro v w h
  by_contra hn
  have h1 := one_div_le_one_div_of_le (root_pos w) (not_lt.1 hn)
  have := root_eq v; have := root_eq w
  linarith [not_lt.1 hn]

theorem le_root (v : ℝ) : v ≤ root v := by
  have := root_eq v; have := one_div_pos.2 (root_pos v); linarith

theorem hasDerivAt_root (v : ℝ) : HasDerivAt root (root v^2/(root v^2 + 1)) v := by
  have h0 : (0:ℝ) < v^2 + 4 := by positivity
  have h1 : HasDerivAt (fun v : ℝ => v^2 + 4) (2*v) v := by
    simpa using ((hasDerivAt_id v).pow 2).add_const 4
  have h := ((hasDerivAt_id v).add (h1.sqrt h0.ne')).div_const 2
  refine h.congr_deriv ?_
  have hs : √(v^2 + 4) = 2*root v - v := by unfold root; ring
  have hp := sqrt_pos.2 h0
  rw [hs] at hp ⊢
  have e := root_sq v
  have hr := root_pos v
  field_simp
  nlinarith

/-- `p log (u - r) + q log (u + 1/r)`, with `p = r²/(1+r²)` and `q = 1/(1+r²)`. -/
noncomputable def lg (r u : ℝ) : ℝ := (r^2*log (u - r) + log (u + 1/r))/(1 + r^2)

/-- The same for the opposite arc. -/
noncomputable def lg' (r u : ℝ) : ℝ := (log (u - 1/r) + r^2*log (u + r))/(1 + r^2)

theorem hasDerivAt_lg {r u : ℝ} (hr : 0 < r) (h : r < u) :
    HasDerivAt (lg r) (1/(u + (1/r - r) - 1/u)) u := by
  have hu : 0 < u := hr.trans h
  have h1 : 0 < u - r := sub_pos.2 h
  have h2 : 0 < u + 1/r := by positivity
  have d := (((((hasDerivAt_id u).sub_const r).log h1.ne').const_mul (r^2)).add
    (((hasDerivAt_id u).add_const (1/r)).log h2.ne')).div_const (1 + r^2)
  refine d.congr_deriv ?_
  have e : u + (1/r - r) - 1/u = (u - r)*(u + 1/r)/u := by field_simp; ring
  rw [e]; simp only [id]; field_simp; ring

theorem hasDerivAt_lg' {r u : ℝ} (hr : 0 < r) (h : 1/r < u) :
    HasDerivAt (lg' r) (1/(u - (1/r - r) - 1/u)) u := by
  have hu : 0 < u := (one_div_pos.2 hr).trans h
  have h1 : 0 < u - 1/r := sub_pos.2 h
  have h2 : 0 < u + r := by positivity
  have d := ((((hasDerivAt_id u).sub_const (1/r)).log h1.ne').add
    ((((hasDerivAt_id u).add_const r).log h2.ne').const_mul (r^2))).div_const (1 + r^2)
  refine d.congr_deriv ?_
  have e : u - (1/r - r) - 1/u = (u - 1/r)*(u + r)/u := by field_simp; ring
  rw [e]; simp only [id]
  obtain ⟨A, hA⟩ : ∃ A, A = u - 1/r := ⟨_, rfl⟩
  rw [← hA] at h1 ⊢
  have hA' : u = A + 1/r := by rw [hA]; ring
  have hr' : r*A = r*u - 1 := by rw [hA]; field_simp
  field_simp
  linear_combination r*hr'

theorem gt_of_rho {r u : ℝ} (hr : 0 < r) (hu : 0 < u) (h : 0 < u + (1/r - r) - 1/u) : r < u := by
  have e : u + (1/r - r) - 1/u = (u - r)*((u + 1/r)/u) := by field_simp; ring
  rw [e] at h
  exact sub_pos.1 (pos_of_mul_pos_left h (by positivity))

theorem gt_of_rho' {r u : ℝ} (hr : 0 < r) (hu : 0 < u) (h : 0 < u - (1/r - r) - 1/u) :
    1/r < u := by
  have e : u - (1/r - r) - 1/u = (u - 1/r)*((u + r)/u) := by field_simp; ring
  rw [e] at h
  exact sub_pos.1 (pos_of_mul_pos_left h (by positivity))

/-- `log ρ ≤ lg`, by concavity of the logarithm. -/
theorem log_le_lg {r u : ℝ} (hr : 0 < r) (h : r < u) :
    log (u + (1/r - r) - 1/u) ≤ lg r u := by
  have hu : 0 < u := hr.trans h
  have h1 : 0 < u - r := sub_pos.2 h
  have h2 : 0 < u + 1/r := by positivity
  have e : u + (1/r - r) - 1/u = (u - r)*(u + 1/r)/u := by field_simp; ring
  rw [e, log_div (by positivity) hu.ne', log_mul h1.ne' h2.ne', lg, le_div_iff₀ (by positivity)]
  have l1 := log_le_sub_one_of_pos (div_pos h1 hu)
  have l2 := log_le_sub_one_of_pos (div_pos h2 hu)
  rw [log_div h1.ne' hu.ne'] at l1
  rw [log_div h2.ne' hu.ne'] at l2
  have l3 := mul_le_mul_of_nonneg_left l2 (sq_nonneg r)
  have e2 : ((u - r)/u - 1) + r^2*((u + 1/r)/u - 1) = 0 := by field_simp; ring
  nlinarith

/-- At equal `ρ` the first arc has the larger logarithmic coordinate. -/
theorem lg'_le_lg {r u v : ℝ} (hr : 0 < r) (hb : 0 ≤ 1/r - r) (hu : 0 < u) (hv : 0 < v)
    (h : 0 < u + (1/r - r) - 1/u) (he : u + (1/r - r) - 1/u = v - (1/r - r) - 1/v) :
    lg' r v ≤ lg r u := by
  set b := 1/r - r with hbd
  set ρ := u + b - 1/u with hρ
  have hu' : u = root (ρ - b) := root_unique hu (by rw [hρ]; ring)
  have hv' : v = root (ρ + b) := root_unique hv (by rw [he]; ring)
  have e1 : ∀ x, root (x - b) + b - 1/root (x - b) = x := fun x => by
    have := root_eq (x - b); linarith
  have e2 : ∀ x, root (x + b) - b - 1/root (x + b) = x := fun x => by
    have := root_eq (x + b); linarith
  let N := fun x => lg r (root (x - b)) - lg' r (root (x + b))
  have g1 : ∀ x, 0 < x → r < root (x - b) := fun x hx =>
    gt_of_rho hr (root_pos _) (by rw [← hbd, e1]; exact hx)
  have g2 : ∀ x, 0 < x → 1/r < root (x + b) := fun x hx =>
    gt_of_rho' hr (root_pos _) (by rw [← hbd, e2]; exact hx)
  have hd : ∀ x, 0 < x → HasDerivAt N
      (1/(root (x - b) + (1/r - r) - 1/root (x - b))*(root (x - b)^2/(root (x - b)^2 + 1))
        - 1/(root (x + b) - (1/r - r) - 1/root (x + b))*(root (x + b)^2/(root (x + b)^2 + 1))) x :=
    fun x hx => by
      have d1 := (hasDerivAt_lg hr (g1 x hx)).comp x ((hasDerivAt_root (x - b)).comp_sub_const x b)
      have d2 := (hasDerivAt_lg' hr (g2 x hx)).comp x ((hasDerivAt_root (x + b)).comp_add_const x b)
      exact d1.sub d2
  have hanti : AntitoneOn N (Ioi 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioi 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt)
      fun x hx => ?_
    have hx : 0 < x := interior_subset hx
    rw [(hd x hx).deriv, ← hbd, e1, e2, ← mul_sub]
    refine mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 ?_)
    have h1 := root_pos (x - b)
    have h2 : root (x - b) ≤ root (x + b) := root_strictMono.monotone (by linarith)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_self_le_mul_self h1.le h2]
  let g := fun σ : ℝ => (log (1 + r*σ) + r^2*log (1 - σ/r))/(1 + r^2)
  have hlow : ∀ x, 0 < x → g (1/root (x + b)) ≤ N x := by
    intro x hx
    have h1 := log_le_lg hr (g1 x hx)
    rw [← hbd, e1] at h1
    have hU := root_pos (x + b)
    have hU' := g2 x hx
    have p1 : 0 < root (x + b) - 1/r := sub_pos.2 hU'
    have p2 : 0 < root (x + b) + r := by positivity
    have h2 : log x = log (root (x + b) - 1/r) + log (root (x + b) + r) - log (root (x + b)) := by
      rw [← log_mul p1.ne' p2.ne', ← log_div (by positivity) hU.ne']
      congr 1
      have := e2 x
      field_simp at this ⊢
      nlinarith [hbd, show b*r = 1 - r^2 by rw [hbd]; field_simp]
    have h3 : 1 + r*(1/root (x + b)) = (root (x + b) + r)/root (x + b) := by field_simp
    have h4 : 1 - 1/root (x + b)/r = (root (x + b) - 1/r)/root (x + b) := by field_simp
    have h5 : g (1/root (x + b)) = log x - lg' r (root (x + b)) := by
      simp only [g, lg']
      rw [h3, h4, log_div p2.ne' hU.ne', log_div p1.ne' hU.ne', h2]
      field_simp; ring
    simp only [N]; linarith
  have hlim : Tendsto (fun x => g (1/root (x + b))) atTop (𝓝 0) := by
    have t1 : Tendsto (fun x => root (x + b)) atTop atTop :=
      tendsto_atTop_mono (fun x => le_root _) (tendsto_atTop_add_const_right _ b tendsto_id)
    have t2 : Tendsto (fun x => 1/root (x + b)) atTop (𝓝 0) := by
      simp only [one_div]; exact t1.inv_tendsto_atTop
    have c : ContinuousAt g 0 := by
      have c1 : ContinuousAt (fun σ : ℝ => log (1 + r*σ)) 0 :=
        ContinuousAt.log (by fun_prop) (by simp)
      have c2 : ContinuousAt (fun σ : ℝ => log (1 - σ/r)) 0 :=
        ContinuousAt.log (by fun_prop) (by simp)
      exact (c1.add (c2.const_mul _)).div_const _
    have hg0 : g 0 = 0 := by simp [g]
    have := c.tendsto.comp t2
    rw [hg0] at this
    exact this
  have hfin : 0 ≤ N ρ := by
    refine le_of_tendsto hlim ?_
    filter_upwards [eventually_ge_atTop ρ] with x hx
    exact (hlow x (h.trans_le hx)).trans (hanti h (h.trans_le hx) hx)
  simp only [N, ← hu', ← hv'] at hfin
  linarith

/-- When `r ≤ 1`, `lg` grows at least like `p log ρ`. -/
theorem lg_sub_ge {r u v : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hu : r < u) (huv : u ≤ v) :
    r^2/(1 + r^2)*(log (v + (1/r - r) - 1/v) - log (u + (1/r - r) - 1/u)) ≤ lg r v - lg r u := by
  have key : ∀ x, r < x → log (x + (1/r - r) - 1/x) = log (x - r) + log (x + 1/r) - log x := by
    intro x hx
    have hx0 : 0 < x := hr.trans hx
    have h1 : 0 < x - r := sub_pos.2 hx
    have h2 : 0 < x + 1/r := by positivity
    rw [← log_mul h1.ne' h2.ne', ← log_div (by positivity) hx0.ne']
    congr 1; field_simp; ring
  rw [key u hu, key v (hu.trans_le huv), lg, lg, ← sub_div, div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hu0 : 0 < u := hr.trans hu
  have h1 := log_le_log (show 0 < u + 1/r by positivity) (show u + 1/r ≤ v + 1/r by linarith)
  have h2 := log_le_log hu0 huv
  have h3 : r^2 ≤ 1 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.2 h3) (sub_nonneg.2 h1), mul_nonneg (sq_nonneg r) (sub_nonneg.2 h2)]

end Gasull

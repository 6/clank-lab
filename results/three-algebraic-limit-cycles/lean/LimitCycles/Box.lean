import LimitCycles.Oval
import LimitCycles.Polynomials

/-! From sign certificates on a box to the data of an oval. -/

open Set MvPolynomial

namespace AlgebraicLimitCycles

/-- The polynomial vector field with components `P`, `Q`. -/
noncomputable def field (P Q : MvPolynomial (Fin 2) ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (eval ![p.1, p.2] P, eval ![p.1, p.2] Q)

theorem contDiff_field (P Q : MvPolynomial (Fin 2) ℝ) : ContDiff ℝ 1 (field P Q) :=
  (contDiff_eval P).prodMk (contDiff_eval Q)

/-- The box `|x - mx| ≤ rx`, `|y - my - al (x - mx)| ≤ ry`. -/
def box (mx rx my al ry : ℝ) : Set (ℝ × ℝ) :=
  {p | |p.1 - mx| ≤ rx ∧ |p.2 - my - al * (p.1 - mx)| ≤ ry}

variable {mx rx my al ry : ℝ}

theorem box_coords (hrx : 0 < rx) (hry : 0 < ry) {p : ℝ × ℝ} (hp : p ∈ box mx rx my al ry) :
    ∃ u v : ℝ, u ^ 2 ≤ 1 ∧ v ^ 2 ≤ 1 ∧ p.1 = mx + rx * u ∧ p.2 = my + al * (rx * u) + ry * v := by
  refine ⟨(p.1 - mx) / rx, (p.2 - my - al * (p.1 - mx)) / ry, ?_, ?_, ?_, ?_⟩
  · rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hrx]; exact (div_le_one hrx).2 hp.1
  · rw [sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hry]; exact (div_le_one hry).2 hp.2
  · field_simp; ring
  · field_simp; ring

theorem mem_box (hrx : 0 < rx) (hry : 0 < ry) {u v : ℝ} (hu : u ^ 2 ≤ 1) (hv : v ^ 2 ≤ 1) :
    ((mx + rx * u, my + al * (rx * u) + ry * v) : ℝ × ℝ) ∈ box mx rx my al ry := by
  rw [sq_le_one_iff_abs_le_one] at hu hv
  constructor
  · have : mx + rx * u - mx = rx * u := by ring
    simp only [this, abs_mul, abs_of_pos hrx]; nlinarith
  · have : my + al * (rx * u) + ry * v - my - al * (mx + rx * u - mx) = ry * v := by ring
    simp only [this, abs_mul, abs_of_pos hry]; nlinarith

theorem box_compact (hrx : 0 < rx) (hry : 0 < ry) : IsCompact (box mx rx my al ry) := by
  have : box mx rx my al ry = (fun w : ℝ × ℝ => (mx + rx * w.1, my + al * (rx * w.1) + ry * w.2)) ''
      (Icc (-1) 1 ×ˢ Icc (-1) 1) := by
    ext p; constructor
    · intro hp
      obtain ⟨u, v, hu, hv, h1, h2⟩ := box_coords hrx hry hp
      rw [sq_le_one_iff_abs_le_one, abs_le] at hu hv
      exact ⟨(u, v), ⟨hu, hv⟩, Prod.ext h1.symm h2.symm⟩
    · rintro ⟨w, ⟨h1, h2⟩, rfl⟩
      exact mem_box hrx hry ((sq_le_one_iff_abs_le_one _).2 (abs_le.2 h1))
        ((sq_le_one_iff_abs_le_one _).2 (abs_le.2 h2))
  rw [this]
  exact (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)

theorem box_convex : Convex ℝ (box mx rx my al ry) := by
  intro p hp q hq a b ha hb hab
  obtain rfl : b = 1 - a := by linarith
  have h1 := abs_le.1 hp.1
  have h2 := abs_le.1 hp.2
  have h3 := abs_le.1 hq.1
  have h4 := abs_le.1 hq.2
  constructor
  · have e : (a • p + (1 - a) • q).1 - mx = a * (p.1 - mx) + (1 - a) * (q.1 - mx) := by simp; ring
    rw [e, abs_le]; constructor <;> nlinarith [h1.1, h1.2, h3.1, h3.2]
  · have e : (a • p + (1 - a) • q).2 - my - al * ((a • p + (1 - a) • q).1 - mx) =
        a * (p.2 - my - al * (p.1 - mx)) + (1 - a) * (q.2 - my - al * (q.1 - mx)) := by simp; ring
    rw [e, abs_le]; constructor <;> nlinarith [h2.1, h2.2, h4.1, h4.2]

theorem mem_interior_box (hrx : 0 < rx) (hry : 0 < ry) {u v : ℝ} (hu : u ^ 2 < 1) (hv : v ^ 2 < 1) :
    ((mx + rx * u, my + al * (rx * u) + ry * v) : ℝ × ℝ) ∈ interior (box mx rx my al ry) := by
  let O : Set (ℝ × ℝ) := {p | |p.1 - mx| < rx ∧ |p.2 - my - al * (p.1 - mx)| < ry}
  have c1 : Continuous fun p : ℝ × ℝ => |p.1 - mx| := by fun_prop
  have c2 : Continuous fun p : ℝ × ℝ => |p.2 - my - al * (p.1 - mx)| := by fun_prop
  have hO : IsOpen O := (isOpen_lt c1 continuous_const).inter (isOpen_lt c2 continuous_const)
  refine interior_maximal (fun p hp => ⟨hp.1.le, hp.2.le⟩ : O ⊆ box mx rx my al ry) hO ?_
  rw [sq_lt_one_iff_abs_lt_one] at hu hv
  constructor
  · have : mx + rx * u - mx = rx * u := by ring
    simp only [this, abs_mul, abs_of_pos hrx]; nlinarith
  · have : my + al * (rx * u) + ry * v - my - al * (mx + rx * u - mx) = ry * v := by ring
    simp only [this, abs_mul, abs_of_pos hry]; nlinarith

theorem eq_one_or_neg_one {t : ℝ} (h : t ^ 2 = 1) : t = 1 ∨ t = -1 := by
  have : (t - 1) * (t + 1) = 0 := by linarith [h, sq t, mul_self_sub_one t]
  rcases mul_eq_zero.1 this with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- The sign conditions checked for one oval. The point with box coordinates `(u, v)` is
`(mx + rx u, my + al rx u + ry v)`. -/
structure BoxData (mx rx my al ry : ℝ) where
  rx_pos : 0 < rx
  ry_pos : 0 < ry
  /-- box coordinates of the centre -/
  u₀ : ℝ
  v₀ : ℝ
  hu₀ : u₀ ^ 2 ≤ 1
  hv₀ : v₀ ^ 2 ≤ 1
  /-- the sign of `f` on the boundary -/
  s : ℝ
  right : ∀ v : ℝ, v ^ 2 ≤ 1 → 0 < s * fR (mx + rx * 1) (my + al * (rx * 1) + ry * v)
  left : ∀ v : ℝ, v ^ 2 ≤ 1 → 0 < s * fR (mx + rx * (-1)) (my + al * (rx * (-1)) + ry * v)
  top : ∀ u : ℝ, u ^ 2 ≤ 1 → 0 < s * fR (mx + rx * u) (my + al * (rx * u) + ry * 1)
  bottom : ∀ u : ℝ, u ^ 2 ≤ 1 → 0 < s * fR (mx + rx * u) (my + al * (rx * u) + ry * (-1))
  centre : s * fR (mx + rx * u₀) (my + al * (rx * u₀) + ry * v₀) < 0
  turn : ∀ u v : ℝ, u ^ 2 ≤ 1 → v ^ 2 ≤ 1 →
    fR (mx + rx * u) (my + al * (rx * u) + ry * v) = 0 →
    0 < (mx + rx * u - (mx + rx * u₀)) * qR (mx + rx * u) (my + al * (rx * u) + ry * v) -
      (my + al * (rx * u) + ry * v - (my + al * (rx * u₀) + ry * v₀)) *
        pR (mx + rx * u) (my + al * (rx * u) + ry * v)
  σ : ℝ
  /-- `y (x² - 1)` keeps one sign on the box -/
  side : ∀ u v : ℝ, u ^ 2 ≤ 1 → v ^ 2 ≤ 1 →
    0 < σ * (-(((mx + rx * u) ^ 2 - 1) * (my + al * (rx * u) + ry * v)))
  /-- the auxiliary polynomial, in box coordinates -/
  w : MvPolynomial (Fin 2) ℝ
  positive : ∀ u v : ℝ, u ^ 2 ≤ 1 → v ^ 2 ≤ 1 →
    fR (mx + rx * u) (my + al * (rx * u) + ry * v) = 0 →
    0 < kR (mx + rx * u) (my + al * (rx * u) + ry * v) +
      (eval ![u, v] (pderiv 0 w) * (pR (mx + rx * u) (my + al * (rx * u) + ry * v) / rx) +
       eval ![u, v] (pderiv 1 w) * ((qR (mx + rx * u) (my + al * (rx * u) + ry * v) -
        al * pR (mx + rx * u) (my + al * (rx * u) + ry * v)) / ry))

/-- The curve, as a function on the plane. -/
noncomputable def curve (p : ℝ × ℝ) : ℝ := eval ![p.1, p.2] fP
/-- The cofactor, as a function on the plane. -/
noncomputable def cofactor (p : ℝ × ℝ) : ℝ := eval ![p.1, p.2] kP

theorem curve_flow (p : ℝ × ℝ) :
    fderiv ℝ curve p (field pP qP p) = cofactor p * curve p := by
  have h := congrArg (eval ![p.1, p.2]) invariant
  simp only [map_add, map_mul] at h
  unfold curve cofactor
  rw [fderiv_eval]; simp only [field]; linarith

/-- The data of the oval in the box. -/
noncomputable def BoxData.toOval (B : BoxData mx rx my al ry) :
    OvalData (field pP qP) curve cofactor (box mx rx my al ry) where
  compact := box_compact B.rx_pos B.ry_pos
  convex := box_convex
  inside := by
    rintro ⟨x, y⟩ hp h0
    obtain ⟨u, v, hu, hv, h1, h2⟩ := box_coords B.rx_pos B.ry_pos hp
    simp only at h1 h2
    subst h1 h2
    rw [curve, eval_fP] at h0
    refine mem_interior_box B.rx_pos B.ry_pos (lt_of_le_of_ne hu fun h => ?_)
      (lt_of_le_of_ne hv fun h => ?_)
    · rcases eq_one_or_neg_one h with rfl | rfl
      · have := B.right v hv; rw [h0] at this; simp at this
      · have := B.left v hv; rw [h0] at this; simp at this
    · rcases eq_one_or_neg_one h with rfl | rfl
      · have := B.top u hu; rw [h0] at this; simp at this
      · have := B.bottom u hu; rw [h0] at this; simp at this
  nonempty := by
    have hv := abs_le.1 ((sq_le_one_iff_abs_le_one _).1 B.hv₀)
    let g : ℝ → ℝ := fun v => B.s * fR (mx + rx * B.u₀) (my + al * (rx * B.u₀) + ry * v)
    have hg : Continuous g := by unfold g fR; fun_prop
    obtain ⟨v, hv1, hv0⟩ := intermediate_value_Icc hv.2 hg.continuousOn
      ⟨B.centre.le, (B.top _ B.hu₀).le⟩
    have hs : B.s ≠ 0 := by
      intro h; have := B.centre; rw [h] at this; simp at this
    refine ⟨_, mem_box B.rx_pos B.ry_pos B.hu₀
      ((sq_le_one_iff_abs_le_one v).2 (abs_le.2 ⟨by linarith [hv1.1, hv.1], hv1.2⟩)), ?_⟩
    rw [curve, eval_fP]
    exact (mul_eq_zero.1 hv0).resolve_left hs
  c := (mx + rx * B.u₀, my + al * (rx * B.u₀) + ry * B.v₀)
  turn := by
    rintro ⟨x, y⟩ hp h0
    obtain ⟨u, v, hu, hv, h1, h2⟩ := box_coords B.rx_pos B.ry_pos hp
    simp only at h1 h2
    subst h1 h2
    rw [curve, eval_fP] at h0
    have := B.turn u v hu hv h0
    simpa only [field, eval_pP, eval_qP] using this
  c_mem := mem_box B.rx_pos B.ry_pos B.hu₀ B.hv₀
  σ := B.σ
  radial := by
    rintro ⟨x, y⟩ hp h0
    obtain ⟨u, v, hu, hv, h1, h2⟩ := box_coords B.rx_pos B.ry_pos hp
    simp only at h1 h2
    have hs := B.side u v hu hv
    have ht := B.turn u v hu hv
    rw [← h1, ← h2] at hs ht
    rw [curve, eval_fP] at h0
    have ht := ht h0
    unfold curve
    rw [fderiv_eval]
    simp only [Prod.fst_sub, Prod.snd_sub, fx_eq, fy_eq]
    set a := x - (mx + rx * B.u₀)
    set b := y - (my + al * (rx * B.u₀) + ry * B.v₀)
    have hy : y ≠ 0 := by rintro rfl; simp at hs
    have hm := mul_pos hs ht
    unfold fR at h0
    unfold pR qR at hm
    refine (mul_pos_iff_of_pos_right (b := y ^ 2) (by positivity)).1 ?_
    refine lt_of_lt_of_eq hm ?_
    linear_combination (B.σ * y * (-2 * a - 3 * b)) * h0
  W := fun p => eval ![(p.1 - mx) / rx, (p.2 - my - al * (p.1 - mx)) / ry] B.w
  smoothW := (contDiff_eval B.w).comp (f := fun p : ℝ × ℝ =>
    ((p.1 - mx) / rx, (p.2 - my - al * (p.1 - mx)) / ry)) (by fun_prop)
  positive := by
    rintro ⟨x, y⟩ hp h0
    obtain ⟨u, v, hu, hv, h1, h2⟩ := box_coords B.rx_pos B.ry_pos hp
    simp only at h1 h2
    have hrx := B.rx_pos.ne'
    have hry := B.ry_pos.ne'
    rw [curve, eval_fP] at h0
    have hpos := B.positive u v hu hv
    rw [← h1, ← h2] at hpos
    have hpos := hpos h0
    let A : ℝ × ℝ → ℝ × ℝ := fun p => ((p.1 - mx) / rx, (p.2 - my - al * (p.1 - mx)) / ry)
    have hA : HasFDerivAt A ((rx⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        (ry⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ - al • ContinuousLinearMap.fst ℝ ℝ ℝ))) (x, y) := by
      have f1 := hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, y))
      have f2 := hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (x, y))
      have g1 := (f1.sub_const mx).const_mul rx⁻¹
      have g2 := ((f2.sub_const my).sub ((f1.sub_const mx).const_mul al)).const_mul ry⁻¹
      have e : A = fun p : ℝ × ℝ => (rx⁻¹ * (p.1 - mx), ry⁻¹ * (p.2 - my - al * (p.1 - mx))) := by
        funext p; simp only [A, div_eq_inv_mul]
      rw [e]; exact g1.prodMk g2
    have hAp : A (x, y) = (u, v) := by
      refine Prod.ext ?_ ?_
      · change (x - mx) / rx = u; rw [h1]; field_simp; ring
      · change (y - my - al * (x - mx)) / ry = v; rw [h1, h2]; field_simp; ring
    have hW := (hAp ▸ hasFDerivAt_eval B.w (u, v) :
      HasFDerivAt (fun p : ℝ × ℝ => eval ![p.1, p.2] B.w) _ (A (x, y))).comp (x, y) hA
    have hfd := hW.fderiv
    change 0 < cofactor (x, y) + fderiv ℝ ((fun p : ℝ × ℝ => eval ![p.1, p.2] B.w) ∘ A) (x, y) _
    rw [hfd, cofactor, eval_kP]
    refine lt_of_lt_of_eq hpos ?_
    simp only [field, eval_pP, eval_qP, hAp]
    simp
    ring

end AlgebraicLimitCycles

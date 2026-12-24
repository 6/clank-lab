import CriticalAngle.Cited

/-! # From the cited theorems to the inputs of `main_of_cited`: the shape of the shock

Proved here: `ExistenceAboveCriticalAngle`, `GraphStructure`, `FootTendsToVertex`, `ShockTrace`, and
the passage between `region F` and `Ω` near the vertex. -/

open Set Filter Topology Complex

namespace CriticalAngle

open WedgeShock hiding dot
open DetachedShock

variable {D : Data} {θ : ℝ}

theorem θd_mem (localTheory : Cited.LocalTheory) (D : Data) : D.θd ∈ Ioo 0 (Real.pi / 2) := by
  obtain ⟨θ', h, -⟩ := localTheory D
  rw [D.θd_eq_of_localTheory h]; exact h.1

theorem twoStateAngles_nonempty (localTheory : Cited.LocalTheory) (D : Data) : D.twoStateAngles.Nonempty := by
  obtain ⟨θ', ⟨h0, ha, -⟩, -⟩ := localTheory D
  exact ⟨θ', h0, fun θ hθ => by
    obtain ⟨q, q', hne, hq⟩ := ha θ hθ
    exact ⟨q, q', hne, (hq q).2 (Or.inl rfl), (hq q').2 (Or.inr rfl)⟩⟩

theorem dot_dir (θ : ℝ) (x : ℂ) : dot (wedgeDir θ) x = x.re * Real.cos θ + x.im * Real.sin θ := by
  simp only [dot, wedgeDir]; ring

theorem dot_nor (θ : ℝ) (x : ℂ) :
    dot (wedgeNormal θ) x = -(x.re * Real.sin θ) + x.im * Real.cos θ := by
  simp only [dot, wedgeNormal]; ring

theorem coordT_eq (θ : ℝ) (x : ℂ) : coordT θ x = dot (wedgeDir θ) (fold x) := by
  rw [dot_dir]; rfl

theorem coordS_eq (θ : ℝ) (x : ℂ) : coordS θ x = dot (wedgeNormal θ) (fold x) := by
  rw [dot_nor]; rfl

theorem fold_of_nonneg {x : ℂ} (h : 0 ≤ x.im) : fold x = x :=
  Complex.ext rfl (abs_of_nonneg h)

theorem norm_fold (x : ℂ) : ‖fold x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm,
    normSq_apply, normSq_apply]
  simp [fold]

theorem dist_fold_le (x y : ℂ) : dist (fold x) (fold y) ≤ dist x y := by
  rw [Complex.dist_eq_re_im, Complex.dist_eq_re_im]
  refine Real.sqrt_le_sqrt (add_le_add le_rfl ?_)
  exact sq_le_sq.2 (abs_abs_sub_abs_le x.im y.im)

theorem continuous_fold : Continuous fold :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by simpa using dist_fold_le x y).continuous

theorem abs_dot_dir_le (θ : ℝ) (x : ℂ) : |dot (wedgeDir θ) x| ≤ ‖x‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [dot_dir, Complex.sq_norm, normSq_apply]
  nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (x.re * Real.sin θ - x.im * Real.cos θ)]

theorem abs_dot_nor_le (θ : ℝ) (x : ℂ) : |dot (wedgeNormal θ) x| ≤ ‖x‖ := by
  refine abs_le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [dot_nor, Complex.sq_norm, normSq_apply]
  nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (x.re * Real.cos θ + x.im * Real.sin θ)]

/-- The point with coordinates `(T, S)`. -/
noncomputable def pt (θ T S : ℝ) : ℂ :=
  ⟨T * Real.cos θ - S * Real.sin θ, T * Real.sin θ + S * Real.cos θ⟩

theorem dir_pt (θ T S : ℝ) : dot (wedgeDir θ) (pt θ T S) = T := by
  rw [dot_dir]; simp only [pt]; linear_combination T * Real.sin_sq_add_cos_sq θ

theorem nor_pt (θ T S : ℝ) : dot (wedgeNormal θ) (pt θ T S) = S := by
  rw [dot_nor]; simp only [pt]; linear_combination S * Real.sin_sq_add_cos_sq θ

/-- `T(P₁)`. -/
noncomputable def T₁ (R : Admissible D θ) : ℝ := dot (wedgeDir θ) R.P₁

/-- `T(P₂)`. -/
noncomputable def T₂ (R : Admissible D θ) : ℝ := dot (wedgeDir θ) R.P₂

theorem T₂_eq (R : Admissible D θ) : T₂ R = R.P₂.re * Real.cos θ := by
  rw [T₂, dot_dir, R.P₂_im]; ring

theorem fold_P₂ (R : Admissible D θ) : fold R.P₂ = R.P₂ := fold_of_nonneg R.P₂_im.ge

theorem _root_.CriticalAngle.Admissible.P₁_im_nonneg (R : Admissible D θ) : 0 ≤ R.P₁.im := by
  have hcl : IsClosed {x : ℂ | 0 ≤ x.im} := isClosed_le continuous_const continuous_im
  exact closure_minimal (fun x hx => (R.shock_Lam hx).1.le) hcl R.P₁_mem_closure

/-- What is used of [B] Corollary 8.2.14, for the raw data `F` of `R`. -/
structure Shape (R : Admissible D θ) (F : Flow) (g : ℝ → ℝ) : Prop where
  smooth : ContDiff ℝ 1 g
  lt : T₂ R < T₁ R
  mem : ∀ x, x ∈ R.Γshock ↔ dot (wedgeDir θ) x ∈ Ioo (T₂ R) (T₁ R) ∧
    dot (wedgeNormal θ) x = g (dot (wedgeDir θ) x)
  slope : ∀ T ∈ Ioo (T₂ R) (T₁ R),
    dot (eS₁ D θ R.q₂) (wedgeNormal θ) / dot (eS₁ D θ R.q₂) (wedgeDir θ) ≤ deriv g T ∧
      deriv g T ≤ Real.cos θ / Real.sin θ
  above : ∀ T ∈ Ioo (T₂ R) (T₁ R), max 0 (-(T * Real.tan θ)) < g T
  right : ∀ x ∈ R.Ω, T₂ R < dot (wedgeDir θ) x
  Om : ∀ x, dot (wedgeDir θ) x ∈ Ioo (T₂ R) (T₁ R) →
    (x ∈ R.Ω ↔ max 0 (-(dot (wedgeDir θ) x * Real.tan θ)) < dot (wedgeNormal θ) x ∧
      dot (wedgeNormal θ) x < g (dot (wedgeDir θ) x))
  eq : ∀ T ∈ Ico (T₂ R) (T₁ R), F.f T = g T
  start : g (T₂ R) = -(R.P₂.re * Real.sin θ)

theorem Shape.exists (cited : Cited.Near) (hθ : θ ∈ Ioo D.θd (Real.pi / 2)) {R : Admissible D θ} {F : Flow}
    (h : Unfolds R F) : ∃ g, Shape R F g := by
  obtain ⟨g, h1, h2, h3, -, h5, h6, h8, h7⟩ := cited.shock_is_graph D hθ R
  have h5' : g (T₂ R) = -(R.P₂.re * Real.sin θ) := by
    rw [T₂, ← h5, dot_nor, R.P₂_im]; ring
  refine ⟨g, h1, h2, h3, fun T hT => ⟨(h6 T hT).1, (h6 T hT).2.1⟩, fun T hT => (h6 T hT).2.2, h8, h7,
    fun T hT => ?_, h5'⟩
  rcases hT.1.eq_or_lt with he | hlt
  · have := h.start
    rw [coordS_eq, coordT_eq, fold_P₂] at this
    rw [← he, h5', T₂, ← this, dot_nor, R.P₂_im]; ring
  · have hm : pt θ T (g T) ∈ R.Γshock := (h3 _).2 (by rw [dir_pt, nor_pt]; exact ⟨⟨hlt, hT.2⟩, rfl⟩)
    have hi : 0 ≤ (pt θ T (g T)).im := (R.shock_Lam hm).1.le
    have := ((h.shock _).1 hm).2.2.2
    rw [coordS_eq, coordT_eq, fold_of_nonneg hi, dir_pt, nor_pt] at this
    exact this.symm

/-- Every admissible solution has a raw form. -/
theorem exists_unfolds (cited : Cited.Near) (hθ : θ ∈ Ioo D.θd (Real.pi / 2)) (R : Admissible D θ) :
    ∃ F : Flow, F.θ = θ ∧ Unfolds R F := by
  obtain ⟨g, h1, h2, h3, -, h5, -, -, -⟩ := cited.shock_is_graph D hθ R
  refine ⟨⟨θ, g, -R.P₂.re, fun x => R.φ (fold x) - D.φ₁ 0⟩, rfl, rfl, rfl, fun x => ?_, ?_,
    fun x => rfl⟩
  · constructor
    · intro hx
      have hi := (R.shock_Lam hx).1
      obtain ⟨h8, h9⟩ := (h3 x).1 hx
      rw [coordS_eq, coordT_eq, coordT_eq, coordT_eq, fold_P₂, fold_of_nonneg hi.le,
        fold_of_nonneg ((R.P₁_im_nonneg))]
      exact ⟨hi, h8.1, h8.2, h9⟩
    · rintro ⟨hi, h8, h9, h10⟩
      rw [coordS_eq, coordT_eq, fold_of_nonneg hi.le] at h10
      rw [coordT_eq, coordT_eq, fold_P₂, fold_of_nonneg hi.le] at h8
      rw [coordT_eq, coordT_eq, fold_of_nonneg hi.le, fold_of_nonneg R.P₁_im_nonneg] at h9
      exact (h3 x).2 ⟨⟨h8, h9⟩, h10⟩
  · rw [coordS_eq, coordT_eq, fold_P₂]; exact h5

end CriticalAngle

import NBody.Frame

/-!
# Coordinates from an adapted orthonormal frame
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 1024

namespace NBody

open Set MeasureTheory Filter Module
open scoped RealInnerProductSpace Topology

namespace Matching
variable {ι : Type} [Fintype ι] (μ : Matching ι) (m : ι → ℝ)

/-- Labels of the prescribed members: further pairs, center of mass, gap, distinguished pair. -/
abbrev Label := (μ.F ⊕ Unit) ⊕ (Unit ⊕ Unit)

/-- The prescribed coefficients. -/
def coef : μ.Label → ι → ℝ
  | .inl (.inl f) => pairCoef m f.1.1 f.1.2
  | .inl (.inr _) => fun _ => 1 / √(∑ a, m a)
  | .inr (.inl _) => fun a => 1 / √(μ.gapWeight m) * μ.gapCoef m a
  | .inr (.inr _) => pairCoef m μ.i μ.j

variable {m}

include μ in
lemma total_pos (hm : ∀ i, 0 < m i) : 0 < ∑ a, m a :=
  Finset.sum_pos (fun a _ => hm a) ⟨μ.i, Finset.mem_univ _⟩

lemma gapWeight_pos (hm : ∀ i, 0 < m i) : 0 < μ.gapWeight m := by
  have := μ.mateMass_pos hm
  have := hm μ.i
  have := hm μ.j
  unfold gapWeight
  positivity

lemma pairCoef_disjoint {a b c e : ι} (h₁ : c ≠ a) (h₂ : c ≠ b) (h₃ : e ≠ a) (h₄ : e ≠ b) :
    pairCoef m a b c = pairCoef m a b e := by
  simp [pairCoef, h₁, h₂, h₃, h₄]

/-- Each prescribed vector, other than a given pair itself, is constant on that pair. -/
lemma coef_pair {f : ι × ι} (hf : f ∈ μ.F) {x : μ.Label} (hx : x ≠ .inl (.inl ⟨f,hf⟩)) :
    μ.coef m x f.1 = μ.coef m x f.2 := by
  rcases x with (⟨g,hg⟩ | _) | (_ | _)
  · have hn : f ≠ g := fun h => hx (by subst h; rfl)
    obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := μ.disj f hf g hg hn
    exact pairCoef_disjoint h₁ h₂ h₃ h₄
  · rfl
  · simp only [coef, μ.gapCoef_pair m hf]
  · obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := μ.away f hf
    exact pairCoef_disjoint h₁ h₂ h₃ h₄

lemma coef_dist {x : μ.Label} (hx : x ≠ .inr (.inr ())) :
    μ.coef m x μ.i = μ.coef m x μ.j := by
  rcases x with (⟨g,hg⟩ | _) | (_ | _)
  · obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := μ.away g hg
    exact pairCoef_disjoint h₁.symm h₃.symm h₂.symm h₄.symm
  · rfl
  · simp only [coef, μ.gapCoef_dist m]
  · exact absurd rfl hx

lemma orthonormal_coef (hm : ∀ i, 0 < m i) : Orthonormal ℝ fun x => prof m (μ.coef m x) := by
  have hpair (f : ι × ι) (hf : f ∈ μ.F) (x : μ.Label) (hx : x ≠ .inl (.inl ⟨f,hf⟩)) :
      ⟪prof m (pairCoef m f.1 f.2), prof m (μ.coef m x)⟫ = 0 := by
    rw [pairCoef_inner hm, μ.coef_pair hf hx, sub_self, mul_zero]
  have hdist (x : μ.Label) (hx : x ≠ .inr (.inr ())) :
      ⟪prof m (pairCoef m μ.i μ.j), prof m (μ.coef m x)⟫ = 0 := by
    rw [pairCoef_inner hm, μ.coef_dist hx, sub_self, mul_zero]
  have hgap : ⟪prof m (μ.coef m (.inl (.inr ()))), prof m (μ.coef m (.inr (.inl ())))⟫ = 0 := by
    rw [prof_inner hm]
    calc
      _ = (1 / √(∑ a, m a) * (1 / √(μ.gapWeight m))) * ∑ a, m a * μ.gapCoef m a := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by simp only [coef]; ring
      _ = 0 := by rw [μ.gap_center hm, mul_zero]
  constructor
  · rintro ((⟨g,hg⟩ | _) | (_ | _))
    · exact pairCoef_norm hm (μ.ne g hg)
    · have hp := μ.total_pos hm
      have h : ‖prof m (μ.coef m (.inl (.inr ())))‖^2 = 1 := by
        rw [← real_inner_self_eq_norm_sq, prof_inner hm]
        simp only [coef, ← Finset.sum_mul]
        have := Real.mul_self_sqrt hp.le
        field_simp
        linarith
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
    · have hp := μ.gapWeight_pos hm
      have he : prof m (μ.coef m (.inr (.inl ()))) =
          (1 / √(μ.gapWeight m)) • prof m (μ.gapCoef m) := by
        ext a
        simp only [prof, coef, PiLp.smul_apply, smul_eq_mul]
        ring
      have h : ‖prof m (μ.coef m (.inr (.inl ())))‖^2 = 1 := by
        rw [he, norm_smul, mul_pow, μ.gap_norm_sq hm, Real.norm_eq_abs, sq_abs, div_pow,
          Real.sq_sqrt hp.le, one_pow, one_div, inv_mul_cancel₀ hp.ne']
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h
    · exact pairCoef_norm hm μ.hij
  · intro x y hxy
    rcases x with (⟨f,hf⟩ | _) | (_ | _)
    · exact hpair f hf y hxy.symm
    · rcases y with (⟨g,hg⟩ | _) | (_ | _)
      · rw [real_inner_comm]; exact hpair g hg _ hxy
      · exact absurd rfl hxy
      · exact hgap
      · rw [real_inner_comm]; exact hdist _ hxy
    · rcases y with (⟨g,hg⟩ | _) | (_ | _)
      · rw [real_inner_comm]; exact hpair g hg _ hxy
      · rw [real_inner_comm]; exact hgap
      · exact absurd rfl hxy
      · rw [real_inner_comm]; exact hdist _ hxy
    · exact hdist y hxy.symm

lemma card_le (hm : ∀ i, 0 < m i) : μ.F.card + 3 ≤ Fintype.card ι := by
  have h := (μ.orthonormal_coef hm).linearIndependent.fintype_card_le_finrank
  simp at h
  omega

/-- The number of outer vectors other than the gap. -/
def rest : ℕ := Fintype.card ι - 3 - μ.F.card

/-- Labels of a full basis. The gap is the last outer vector. -/
abbrev Full := (μ.F ⊕ Unit) ⊕ (Fin (μ.rest + 1) ⊕ Unit)

lemma card_full (hm : ∀ i, 0 < m i) : Fintype.card μ.Full = Fintype.card ι := by
  have h := μ.card_le hm
  have he (n : ℕ) : Fintype.card ((μ.F ⊕ Unit) ⊕ (Fin (n+1) ⊕ Unit)) = μ.F.card + n + 3 := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin,
      Fintype.card_unit]
    omega
  have h' : Fintype.card μ.Full = μ.F.card + μ.rest + 3 := by
    convert he μ.rest
  rw [h', rest]
  omega

/-- The place of a prescribed label in the full basis. -/
def place : μ.Label → μ.Full := Sum.map id (Sum.map (fun _ => Fin.last _) id)

lemma place_injective : Function.Injective μ.place := by
  refine Function.injective_id.sumMap (Function.Injective.sumMap ?_ Function.injective_id)
  exact fun _ _ _ => rfl

lemma exists_basis (hm : ∀ i, 0 < m i) :
    ∃ b : OrthonormalBasis μ.Full ℝ (EuclideanSpace ℝ ι),
      ∀ x, b (μ.place x) = prof m (μ.coef m x) := by
  have hc := μ.card_le hm
  have hi := μ.place_injective
  let v : μ.Full → EuclideanSpace ℝ ι := Function.extend μ.place (fun x => prof m (μ.coef m x)) 0
  have hv : Orthonormal ℝ ((range μ.place).domRestrict v) := by
    have h := (μ.orthonormal_coef hm).comp (Equiv.ofInjective _ hi).symm (Equiv.injective _)
    convert h using 1
    funext ⟨y,x,hx⟩
    subst hx
    have : (Equiv.ofInjective _ hi).symm ⟨μ.place x, x, rfl⟩ = x := by
      rw [Equiv.symm_apply_eq]
      rfl
    simp [v, hi.extend_apply, this]
  obtain ⟨b,hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by
    rw [finrank_euclideanSpace, ← μ.card_full hm])
  refine ⟨b, fun x => ?_⟩
  rw [hb _ (mem_range_self x)]
  exact hi.extend_apply _ _ x

/-- A chosen adapted basis. -/
def basis (hm : ∀ i, 0 < m i) : OrthonormalBasis μ.Full ℝ (EuclideanSpace ℝ ι) :=
  (μ.exists_basis hm).choose

lemma basis_place (hm : ∀ i, 0 < m i) (x : μ.Label) :
    μ.basis hm (μ.place x) = prof m (μ.coef m x) := (μ.exists_basis hm).choose_spec x

variable [Setting]

/-- The component of a configuration along a basis vector. -/
def comp (hm : ∀ i, 0 < m i) (q : Config ι) (x : μ.Full) : Space :=
  ∑ a, (√(m a) * μ.basis hm x a) • q a

lemma comp_place (hm : ∀ i, 0 < m i) (q : Config ι) (x : μ.Label) :
    μ.comp hm q (μ.place x) = ∑ a, (m a * μ.coef m x a) • q a := by
  simp only [comp, basis_place, prof]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, Real.mul_self_sqrt (hm a).le]

lemma inner_toLp (v : EuclideanSpace ℝ ι) (g : ι → ℝ) :
    ⟪v, (WithLp.toLp 2 g : EuclideanSpace ℝ ι)⟫ = ∑ a, v a * g a := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

/-- Splitting of every bilinear expression. -/
lemma comp_bilinear (hm : ∀ i, 0 < m i) (q u : Config ι) (x y : Space) :
    ∑ s, ⟪μ.comp hm q s, x⟫ * ⟪μ.comp hm u s, y⟫ = ∑ a, m a * (⟪q a, x⟫ * ⟪u a, y⟫) := by
  let f (q : Config ι) (x : Space) : EuclideanSpace ℝ ι := WithLp.toLp 2 fun a => √(m a) * ⟪q a, x⟫
  have h (q : Config ι) (x : Space) (s : μ.Full) :
      ⟪μ.comp hm q s, x⟫ = ⟪μ.basis hm s, f q x⟫ := by
    simp only [comp, sum_inner, real_inner_smul_left, f, inner_toLp]
    exact Finset.sum_congr rfl fun a _ => by ring
  have he := (μ.basis hm).sum_inner_mul_inner (f q x) (f u y)
  simp only [h]
  rw [show (∑ s, ⟪μ.basis hm s, f q x⟫ * ⟪μ.basis hm s, f u y⟫) =
    ∑ s, ⟪f q x, μ.basis hm s⟫ * ⟪μ.basis hm s, f u y⟫ from
      Finset.sum_congr rfl fun s _ => by rw [real_inner_comm (f q x)], he]
  simp only [f, inner_toLp]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := Real.mul_self_sqrt (hm a).le
  linear_combination (⟪q a, x⟫ * ⟪u a, y⟫) * this

lemma norm_sq_sum (x : Space) :
    ‖x‖^2 = ∑ c, ⟪x, EuclideanSpace.basisFun (Fin Setting.d) ℝ c⟫ *
      ⟪x, EuclideanSpace.basisFun (Fin Setting.d) ℝ c⟫ := by
  have h := (EuclideanSpace.basisFun (Fin Setting.d) ℝ).sum_inner_mul_inner x x
  rw [← real_inner_self_eq_norm_sq, ← h]
  exact Finset.sum_congr rfl fun c _ => by rw [real_inner_comm x]

lemma comp_norm (hm : ∀ i, 0 < m i) (q : Config ι) :
    ∑ s, ‖μ.comp hm q s‖^2 = ∑ a, m a * ‖q a‖^2 := by
  simp only [norm_sq_sum, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := (Finset.univ : Finset ι))]
  exact Finset.sum_congr rfl fun c _ => μ.comp_bilinear hm q q _ _

lemma comp_wedge (hm : ∀ i, 0 < m i) (q u : Config ι) (x y : Space) :
    ∑ s, wedge (μ.comp hm q s) (μ.comp hm u s) x y = totalSpin m q u x y := by
  simp only [wedge, totalSpin, Finset.sum_sub_distrib, μ.comp_bilinear hm, mul_sub]

end Matching

end NBody

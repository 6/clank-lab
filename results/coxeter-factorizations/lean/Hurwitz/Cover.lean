import Hurwitz.Sect

/-! The quotient map as a covering over the complement of the discriminant. -/

open Metric Set Filter Complex Topology MvPolynomial

set_option linter.unusedSectionVars false

namespace CaseFree

/-- What the analytic part of the proof uses about the group and its invariants. -/
structure Inv (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  n : ℕ
  h : ℕ
  W : Subgroup (V ≃ₗᵢ[ℂ] V)
  fin : Finite W
  f : V → Fin n → ℂ
  d : Fin n → ℕ
  Δ : MvPolynomial (Fin n) ℂ
  npos : 0 < n
  rank : Module.finrank ℂ V = n
  smooth : ContDiff ℂ 1 f
  hom : ∀ (t : ℂ) x i, f (t • x) i = t ^ d i * f x i
  two_le : ∀ i, 2 ≤ d i
  d_le : ∀ i, d i ≤ h
  inv : ∀ g ∈ W, ∀ x, f (g x) = f x
  orb : ∀ x y, f x = f y → ∃ g ∈ W, g x = y
  bij : ∀ x, eval (f x) Δ ≠ 0 → Function.Bijective (fderiv ℂ f x)
  wt : ∀ (t : ℂ) a, eval (fun i => t ^ d i * a i) Δ = t ^ (n * h) * eval a Δ
  v : V
  c : V ≃ₗᵢ[ℂ] V
  hc : c ∈ W
  hcv : c v = exp (2 * Real.pi * I / h) • v
  reg : eval (f v) Δ ≠ 0

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable (S : Inv V)

namespace Inv

lemma hpos : 0 < S.h := by
  have := S.two_le ⟨0, S.npos⟩; have := S.d_le ⟨0, S.npos⟩; omega

/-- The value of the discriminant at `f x`. -/
def Reg (a : Fin S.n → ℂ) : Prop := eval a S.Δ ≠ 0

lemma isOpen_reg : IsOpen {a | S.Reg a} :=
  isOpen_ne_fun (MvPolynomial.continuous_eval S.Δ) continuous_const

lemma f_cont : Continuous S.f := S.smooth.continuous

lemma f_zero : S.f 0 = 0 := by
  funext i
  have := S.hom 0 0 i
  rwa [zero_smul, zero_pow (by have := S.two_le i; omega), zero_mul] at this

lemma f_ne_zero {x : V} (hx : x ≠ 0) : S.f x ≠ 0 := by
  intro h
  obtain ⟨g, -, hg⟩ := S.orb 0 x (by rw [S.f_zero, h])
  exact hx (by rw [← hg, map_zero])

/-- A local homeomorphism at regular points. -/
lemma exists_homeo {x : V} (hx : S.Reg (S.f x)) :
    ∃ φ : OpenPartialHomeomorph V (Fin S.n → ℂ), x ∈ φ.source ∧ ⇑φ = S.f := by
  have : CompleteSpace V := FiniteDimensional.complete ℂ V
  let e : V ≃L[ℂ] (Fin S.n → ℂ) :=
    (LinearEquiv.ofBijective (fderiv ℂ S.f x).toLinearMap (S.bij x hx)).toContinuousLinearEquiv
  have h1 : HasFDerivAt S.f (e : V →L[ℂ] (Fin S.n → ℂ)) x :=
    (S.smooth.differentiable (by simp) x).hasFDerivAt
  exact ⟨S.smooth.contDiffAt.toOpenPartialHomeomorph S.f h1 (by simp),
    S.smooth.contDiffAt.mem_toOpenPartialHomeomorph_source h1 (by simp),
    S.smooth.contDiffAt.toOpenPartialHomeomorph_coe h1 (by simp)⟩

/-- `W` acts freely on regular vectors. -/
lemma free {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ S.W) {x : V} (hx : S.Reg (S.f x)) (h : g x = x) : g = 1 := by
  obtain ⟨φ, hφ, hφf⟩ := S.exists_homeo hx
  have h1 : ∀ᶠ y in 𝓝 x, g y = y := by
    have h2 : ∀ᶠ y in 𝓝 x, y ∈ φ.source := φ.open_source.mem_nhds hφ
    have h3 : ∀ᶠ y in 𝓝 x, g y ∈ φ.source :=
      (g.continuous.tendsto x).eventually (by rw [h]; exact h2)
    filter_upwards [h2, h3] with y h4 h5
    exact φ.injOn h5 h4 (by rw [hφf]; exact S.inv g hg y)
  have h2 : ∀ᶠ u in 𝓝 (0 : V), g u = u := by
    have : Tendsto (fun u => x + u) (𝓝 0) (𝓝 x) := by
      have h0 : Continuous fun u : V => x + u := by fun_prop
      simpa using h0.tendsto 0
    filter_upwards [this.eventually h1] with u hu
    rw [map_add, h] at hu; exact add_left_cancel hu
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
  ext u
  by_cases hu : u = 0
  · simp [hu]
  · have hn : 0 < ‖u‖ := norm_pos_iff.2 hu
    have h4 := @h3 (((ε / (2 * ‖u‖) : ℝ) : ℂ) • u) (by
      rw [dist_zero_right, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have : ε / (2 * ‖u‖) * ‖u‖ = ε / 2 := by field_simp
      rw [this]; linarith)
    rw [map_smul] at h4
    exact smul_right_injective V (r := ((ε / (2 * ‖u‖) : ℝ) : ℂ))
      (by exact_mod_cast (by positivity : ε / (2 * ‖u‖) ≠ 0)) h4

lemma free' {g g' : V ≃ₗᵢ[ℂ] V} (hg : g ∈ S.W) (hg' : g' ∈ S.W) {x : V} (hx : S.Reg (S.f x))
    (h : g x = g' x) : g = g' := by
  have h1 : (g'⁻¹ * g) x = x := by
    change g'.symm (g x) = x
    rw [h, LinearIsometryEquiv.symm_apply_apply]
  have := S.free (S.W.mul_mem (S.W.inv_mem hg') hg) hx h1
  rwa [inv_mul_eq_one, eq_comm] at this

/-- Linear growth of `f`. -/
lemma exists_lower : ∃ m, 0 < m ∧ ∀ x : V, 1 ≤ ‖x‖ → m * ‖x‖ ≤ ‖S.f x‖ := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  rcases (sphere (0 : V) 1).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx => ?_⟩
    exfalso
    have hn : 0 < ‖x‖ := by linarith
    have : ((‖x‖⁻¹ : ℝ) : ℂ) • x ∈ sphere (0 : V) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ hn.ne']
    rw [he] at this; exact this
  · obtain ⟨u, hu, hmin⟩ := (isCompact_sphere (0 : V) 1).exists_isMinOn hne S.f_cont.norm.continuousOn
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu
    refine ⟨‖S.f u‖, norm_pos_iff.2 (S.f_ne_zero hu0), fun x hx => ?_⟩
    have hn : 0 < ‖x‖ := by linarith
    set w := ((‖x‖⁻¹ : ℝ) : ℂ) • x with hw
    have hws : w ∈ sphere (0 : V) 1 := by
      rw [mem_sphere_zero_iff_norm, hw, norm_smul, Complex.norm_real, norm_inv, norm_norm,
        inv_mul_cancel₀ hn.ne']
    have hxw : x = ((‖x‖ : ℝ) : ℂ) • w := by
      rw [hw, smul_smul, ← ofReal_mul, mul_inv_cancel₀ hn.ne', ofReal_one, one_smul]
    have h1 : ‖S.f u‖ ≤ ‖S.f w‖ := hmin hws
    have h2 : ‖S.f w‖ ≤ ‖S.f x‖ / ‖x‖ := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      rw [le_div_iff₀ hn]
      refine le_trans ?_ (norm_le_pi_norm (S.f x) i)
      have h2 : S.f x i = ((‖x‖ : ℝ) : ℂ) ^ S.d i * S.f w i := by
        conv_lhs => rw [hxw]
        exact S.hom _ _ _
      rw [h2, norm_mul, norm_pow, Complex.norm_real, norm_norm, mul_comm]
      gcongr
      exact le_self_pow₀ hx (by have := S.two_le i; omega)
    rw [← le_div_iff₀ hn]; exact h1.trans h2

lemma isClosedMap : IsClosedMap S.f := by
  have : ProperSpace V := FiniteDimensional.proper ℂ V
  obtain ⟨m, hm, h⟩ := S.exists_lower
  have : IsProperMap S.f := by
    refine isProperMap_iff_tendsto_cocompact.2 ⟨S.f_cont, ?_⟩
    rw [← cobounded_eq_cocompact, ← cobounded_eq_cocompact]
    refine tendsto_norm_atTop_iff_cobounded.1 (tendsto_atTop_mono' _ ?_
      ((tendsto_norm_cobounded_atTop (E := V)).const_mul_atTop hm))
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop 1] with x hx using h x hx
  exact this.isClosedMap

lemma isCovering : IsCoveringMapOn S.f {a | S.Reg a} := by
  have := S.fin
  refine S.isClosedMap.isCoveringMapOn_of_isLocalHomeomorphOn (fun a _ => ?_) fun x hx => ?_
  · rcases (S.f ⁻¹' {a}).eq_empty_or_nonempty with h | ⟨x, hx⟩
    · rw [h]; exact finite_empty
    · refine ((Set.finite_range fun g : S.W => (g : V ≃ₗᵢ[ℂ] V) x)).subset fun y hy => ?_
      obtain ⟨g, hg, h⟩ := S.orb x y (by rw [show S.f x = a from hx, show S.f y = a from hy])
      exact ⟨⟨g, hg⟩, h⟩
  · obtain ⟨φ, h1, h2⟩ := S.exists_homeo (x := x) hx
    exact ⟨φ, h1, h2.symm⟩

/-- Lifts exist over convex open sets. -/
lemma lift_exists {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {C : Set A} (ho : IsOpen C)
    (hc : Convex ℝ C) {φ : A → Fin S.n → ℂ} (hφ : ContinuousOn φ C) (hr : ∀ a ∈ C, S.Reg (φ a))
    {a₀ : A} (ha₀ : a₀ ∈ C) {x₀ : V} (hx₀ : S.f x₀ = φ a₀) :
    ∃ L : A → V, ContinuousOn L C ∧ L a₀ = x₀ ∧ ∀ a ∈ C, S.f (L a) = φ a := by
  classical
  have : ContractibleSpace C := hc.contractibleSpace ⟨a₀, ha₀⟩
  have : LocallyPathConnectedSpace C := ho.locallyPathConnectedSpace
  have hcov := S.isCovering.isCoveringMap_restrictPreimage
  let ψ : C(C, {a | S.Reg a}) :=
    ⟨fun a => ⟨φ a, hr a a.2⟩, (continuousOn_iff_continuous_domRestrict.1 hφ).subtype_mk _⟩
  obtain ⟨F, ⟨hF0, hF⟩, -⟩ := hcov.existsUnique_continuousMap_lifts ψ ⟨a₀, ha₀⟩
    ⟨x₀, by change S.Reg (S.f x₀); rw [hx₀]; exact hr _ ha₀⟩ (Subtype.ext hx₀)
  refine ⟨fun a => if h : a ∈ C then (F ⟨a, h⟩ : V) else 0, ?_, ?_, fun a ha => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    refine (continuous_subtype_val.comp F.continuous).congr fun a => ?_
    simp [Set.domRestrict]
  · simp only [ha₀, dite_true, hF0]
  · simp only [ha, dite_true]
    exact congrArg Subtype.val (congrFun hF ⟨a, ha⟩)

/-- Lifts are unique on preconnected sets. -/
lemma lift_unique {A : Type*} [TopologicalSpace A] {C : Set A} (hc : IsPreconnected C)
    {e e' : A → V} (he : ContinuousOn e C) (he' : ContinuousOn e' C)
    (hr : ∀ a ∈ C, S.Reg (S.f (e a))) (hf : ∀ a ∈ C, S.f (e a) = S.f (e' a)) {a₀ : A}
    (ha₀ : a₀ ∈ C) (h₀ : e a₀ = e' a₀) : ∀ a ∈ C, e a = e' a := by
  have hloc : ∀ a ∈ C, ∀ᶠ b in 𝓝[C] a, (e a = e' a ↔ e b = e' b) := by
    intro a ha
    by_cases h : e a = e' a
    · obtain ⟨φ, h1, h2⟩ := S.exists_homeo (hr a ha)
      have h3 := (he a ha).eventually (φ.open_source.mem_nhds h1)
      have h4 := (he' a ha).eventually (φ.open_source.mem_nhds (h ▸ h1))
      filter_upwards [h3, h4, self_mem_nhdsWithin] with b h5 h6 h7
      exact iff_of_true h (φ.injOn h5 h6 (by rw [h2]; exact hf b h7))
    · filter_upwards [((he a ha).prodMk (he' a ha)).eventually (isOpen_ne_fun continuous_fst
        continuous_snd |>.mem_nhds h)] with b hb
      exact iff_of_false h hb
  intro a ha
  have := hc.induction₂' (fun a b => (e a = e' a ↔ e b = e' b))
    (fun a ha => by filter_upwards [hloc a ha] with b hb using ⟨hb, hb.symm⟩)
    (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) ha₀ ha
  exact this.1 h₀

/-- Two lifts on a preconnected set differ by an element of `W`. -/
lemma lift_ratio {A : Type*} [TopologicalSpace A] {C : Set A} (hc : IsPreconnected C)
    {e e' : A → V} (he : ContinuousOn e C) (he' : ContinuousOn e' C)
    (hr : ∀ a ∈ C, S.Reg (S.f (e a))) (hf : ∀ a ∈ C, S.f (e a) = S.f (e' a)) {a₀ : A}
    (ha₀ : a₀ ∈ C) : ∃ g ∈ S.W, ∀ a ∈ C, e' a = g (e a) := by
  obtain ⟨g, hg, h⟩ := S.orb _ _ (hf a₀ ha₀)
  refine ⟨g, hg, fun a ha => ?_⟩
  refine (S.lift_unique hc (e := fun a => g (e a)) (g.continuous.comp_continuousOn he) he'
    (fun a ha => ?_) (fun a ha => ?_) ha₀ h a ha).symm
  · rw [S.inv g hg]; exact hr a ha
  · rw [S.inv g hg]; exact hf a ha

end Inv

end CaseFree

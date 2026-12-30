/-
Copyright (c) 2026. Released under the Apache 2.0 license.

The band along a curve that bounds a disk with a product neighborhood.
-/
import Arcs

open Set Topology

namespace DiskGraphs

universe u

variable {S M : Type u} [TopologicalSpace S] [T2Space S] [TopologicalSpace M] {i : C(S, M)}

/-- The point of the boundary circle of the unit disk with a given parameter. -/
noncomputable def rim (θ : UnitAddCircle) : Disk2 :=
  ⟨(AddCircle.toCircle θ : ℂ), by rw [mem_closedBall_zero_iff, Circle.norm_coe]⟩

theorem rim_norm (θ : UnitAddCircle) : ‖(rim θ : ℂ)‖ = 1 := Circle.norm_coe _

theorem rim_embedding : IsClosedEmbedding rim := by
  refine Continuous.isClosedEmbedding ?_ fun a b e => ?_
  · exact (continuous_subtype_val.comp AddCircle.continuous_toCircle).subtype_mk _
  · exact AddCircle.injective_toCircle one_ne_zero (Subtype.ext (congrArg (fun z : Disk2 => (z : ℂ)) e))

theorem rim_surj {z : Disk2} (h : ‖(z : ℂ)‖ = 1) : ∃ θ, rim θ = z := by
  let c : Circle := ⟨(z : ℂ), mem_sphere_zero_iff_norm.2 h⟩
  refine ⟨(AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).symm c, Subtype.ext ?_⟩
  have := (AddCircle.homeomorphCircle (one_ne_zero (α := ℝ))).apply_symm_apply c
  rw [AddCircle.homeomorphCircle_apply] at this
  exact congrArg (fun c : Circle => (c : ℂ)) this

omit [T2Space S] in
/-- A curve that bounds a disk with a product neighborhood has a neighborhood on the surface
that is a product. -/
theorem exists_band (hi : IsEmbedding i) {g : Loop S} (h : Bounds i g) :
    ∃ G : UnitAddCircle × Ioo (-1 : ℝ) 1 → S, IsOpenEmbedding G ∧
      range (fun θ => G (θ, mid)) = range g := by
  obtain ⟨B, hB, h1, h2⟩ := h
  have inS : ∀ q : UnitAddCircle × Ioo (-1 : ℝ) 1, ∃ s, i s = B (rim q.1, q.2) := fun q =>
    (h1 _ _).2 (rim_norm _)
  choose G hG using inS
  have e : (i : S → M) ∘ G = B ∘ Prod.map rim id := funext hG
  have em : IsEmbedding ((i : S → M) ∘ G) := by
    rw [e]; exact hB.isEmbedding.comp (rim_embedding.isEmbedding.prodMap IsEmbedding.id)
  have cG : Continuous G := hi.continuous_iff.2 em.continuous
  refine ⟨G, ⟨em.of_comp cG i.continuous, ?_⟩, ?_⟩
  · have : range G = i ⁻¹' range B := by
      ext s
      constructor
      · rintro ⟨q, rfl⟩; exact ⟨_, (hG q).symm⟩
      · rintro ⟨⟨z, t⟩, hz⟩
        obtain ⟨θ, rfl⟩ := rim_surj ((h1 z t).1 ⟨s, hz.symm⟩)
        exact ⟨(θ, t), hi.injective ((hG _).trans hz)⟩
    rw [this]; exact hB.isOpen_range.preimage i.continuous
  · ext s
    constructor
    · rintro ⟨θ, rfl⟩
      have : B (rim θ, mid) ∈ range (i.comp g) := by
        rw [← h2]; exact ⟨rim θ, rim_norm θ, rfl⟩
      obtain ⟨c, hc⟩ := this
      exact ⟨c, hi.injective (hc.trans (hG (θ, mid)).symm)⟩
    · rintro ⟨c, rfl⟩
      have : i (g c) ∈ range (i.comp g) := ⟨c, rfl⟩
      rw [← h2] at this
      obtain ⟨z, hz, e⟩ := this
      obtain ⟨θ, rfl⟩ := rim_surj hz
      exact ⟨θ, hi.injective ((hG _).trans e)⟩

/-- Moving and stretching the first coordinate. -/
noncomputable def affine (c κ : ℝ) (hκ : κ ≠ 0) : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun q := (c + κ * q.1, q.2)
  invFun q := ((q.1 - c) / κ, q.2)
  left_inv q := by ext <;> simp [hκ]
  right_inv q := by ext <;> simp [mul_div_cancel₀ _ hκ]
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A strip along most of the curve. The parameter runs from `0` to `1 / κ` around the curve. -/
theorem band_strip (hi : IsEmbedding i) {g : Loop S} (h : Bounds i g) :
    ∃ y₀ : Loop S, y₀.Simple ∧ range y₀ = range g ∧ ∀ (a δ : ℝ), 0 < δ → δ < 1 / 4 →
      ∃ Φ : OpenPartialHomeomorph (ℝ × ℝ) S,
        (∀ x ∈ Icc (0 : ℝ) 1, (x, (0 : ℝ)) ∈ Φ.source) ∧
        ∀ x : ℝ, (x, (0 : ℝ)) ∈ Φ.source → Φ (x, 0) = y₀ ((a + δ + (1 - 2 * δ) * x : ℝ)) := by
  obtain ⟨G, hG, hr⟩ := exists_band hi h
  refine ⟨⟨fun θ => G (θ, mid), hG.continuous.comp (by fun_prop)⟩, fun a b e => ?_, hr,
    fun a δ δ0 δ1 => ?_⟩
  · exact congrArg Prod.fst (hG.injective e)
  haveI : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩
  have κ0 : 0 < 1 - 2 * δ := by linarith
  haveI : Nonempty (Ioo (-1 : ℝ) 1) := ⟨mid⟩
  let hI := (isOpen_Ioo (a := (-1 : ℝ)) (b := 1)).isOpenEmbedding_subtypeVal
  let I := hI.toOpenPartialHomeomorph (Subtype.val : Ioo (-1 : ℝ) 1 → ℝ)
  have Is : ∀ t : ℝ, t ∈ I.symm.source ↔ t ∈ Ioo (-1 : ℝ) 1 := fun t => by
    change t ∈ I.target ↔ _
    rw [show I.target = Subtype.val '' (univ : Set (Ioo (-1 : ℝ) 1)) from rfl, image_univ,
      Subtype.range_coe]
  have I0 : I.symm 0 = mid := hI.toOpenPartialHomeomorph_left_inv (x := mid)
  let A := affine (a + δ) (1 - 2 * δ) κ0.ne'
  let D := (AddCircle.openPartialHomeomorphCoe (1 : ℝ) a).prod I.symm
  let Φ := (A.toOpenPartialHomeomorph.trans D).trans (hG.toOpenPartialHomeomorph G)
  have Φs : ∀ q, q ∈ Φ.source ↔ A q ∈ D.source := fun q => by
    simp [Φ, OpenPartialHomeomorph.trans_source]
  refine ⟨Φ, fun x hx => (Φs _).2 ⟨?_, (Is 0).2 (by norm_num)⟩, fun x _ => ?_⟩
  · change a + δ + (1 - 2 * δ) * x ∈ Ioo a (a + 1)
    constructor
    · nlinarith [hx.1]
    · nlinarith [hx.2]
  · change G (((a + δ + (1 - 2 * δ) * x : ℝ) : UnitAddCircle), I.symm 0) = _
    rw [I0]; rfl

end DiskGraphs

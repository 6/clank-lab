import Mathlib.Analysis.CStarAlgebra.Hom

/-! A sequence of automorphisms of a C*-algebra that converges in norm on
a dense set, together with its inverses, converges everywhere to an
automorphism. This constructs both the infinite-volume time evolution
and the uniform on-site rotations from finite volumes. -/
namespace NJL.Limit
open Filter Topology
noncomputable section
variable {A : Type} [CStarAlgebra A]

theorem dist_map (T : A ≃⋆ₐ[ℂ] A) (X Y : A) : dist (T X) (T Y) = dist X Y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, StarAlgEquiv.norm_map]

theorem converges {T : ℕ → A ≃⋆ₐ[ℂ] A} {D : Set A} (dense : Dense D)
    (h : ∀ X ∈ D, ∃ Y, Tendsto (fun n => T n X) atTop (𝓝 Y)) (X : A) :
    ∃ Y, Tendsto (fun n => T n X) atTop (𝓝 Y) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨Z, hZ, hd⟩ := dense.exists_dist_lt X (show 0 < ε / 3 by linarith)
  obtain ⟨Y, hY⟩ := h Z hZ
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hY.cauchySeq (ε / 3) (by linarith)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := dist_map (T n) X Z
  have h2 := dist_map (T N) Z X
  rw [dist_comm Z X] at h2
  linarith [dist_triangle4 (T n X) (T n Z) (T N Z) (T N X), hN n hn]

/-- The limiting automorphism and its inverse. -/
theorem automorphism (T : ℕ → A ≃⋆ₐ[ℂ] A) {D : Set A} (dense : Dense D)
    (forward : ∀ X ∈ D, ∃ Y, Tendsto (fun n => T n X) atTop (𝓝 Y))
    (backward : ∀ X ∈ D, ∃ Y, Tendsto (fun n => (T n).symm X) atTop (𝓝 Y)) :
    ∃ Φ : A ≃⋆ₐ[ℂ] A, (∀ X, Tendsto (fun n => T n X) atTop (𝓝 (Φ X))) ∧
      ∀ X, Tendsto (fun n => (T n).symm X) atTop (𝓝 (Φ.symm X)) := by
  choose f hf using converges dense forward
  choose g hg using converges (T := fun n => (T n).symm) dense backward
  have fg (X : A) : f (g X) = X := by
    refine tendsto_nhds_unique (hf (g X)) (tendsto_iff_dist_tendsto_zero.mpr ?_)
    refine (tendsto_iff_dist_tendsto_zero.mp (hg X)).congr fun n => ?_
    rw [← dist_map (T n), StarAlgEquiv.apply_symm_apply, dist_comm]
  have gf (X : A) : g (f X) = X := by
    refine tendsto_nhds_unique (hg (f X)) (tendsto_iff_dist_tendsto_zero.mpr ?_)
    refine (tendsto_iff_dist_tendsto_zero.mp (hf X)).congr fun n => ?_
    rw [← dist_map (T n).symm, StarAlgEquiv.symm_apply_apply, dist_comm]
  refine ⟨{ toFun := f
            invFun := g
            left_inv := gf
            right_inv := fg
            map_mul' := fun X Y => tendsto_nhds_unique (hf _)
              (((hf X).mul (hf Y)).congr fun n => (map_mul (T n) X Y).symm)
            map_add' := fun X Y => tendsto_nhds_unique (hf _)
              (((hf X).add (hf Y)).congr fun n => (map_add (T n) X Y).symm)
            map_star' := fun X => tendsto_nhds_unique (hf _)
              ((hf X).star.congr fun n => (map_star (T n) X).symm)
            map_smul' := fun c X => tendsto_nhds_unique (hf _)
              (((hf X).const_smul c).congr fun n => (map_smul (T n) c X).symm) }, hf, hg⟩

/-- If the finite automorphisms eventually agree on X, the limit has that value. -/
theorem value {T : ℕ → A ≃⋆ₐ[ℂ] A} {Φ : A → A} {X Y : A}
    (h : Tendsto (fun n => T n X) atTop (𝓝 (Φ X))) (e : ∀ᶠ n in atTop, T n X = Y) : Φ X = Y :=
  tendsto_nhds_unique h (tendsto_const_nhds.congr' (e.mono fun _ h => h.symm))

#print axioms automorphism
end
end NJL.Limit

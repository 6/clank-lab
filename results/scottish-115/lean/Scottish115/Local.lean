import Scottish115.Radial

noncomputable section
open Set Topology Filter
open scoped ContDiff
namespace Scottish115.Ribbon
open Hopf

variable {g : ℝ → V}

def diskMap (g : ℝ → V) := rad ∘ strip g

/-- Openness at a point, with arbitrary neighborhoods. -/
def OpenAt (f : X → M) (x : X) := ∀ U ∈ 𝓝 x, f '' U ∈ 𝓝 (f x)

theorem openAt_of_cone {e : OpenPartialHomeomorph Cone V} (he : (e : Cone → V) = cone g)
    {x : X} (hx : (x,1) ∈ e.source) (hn : strip g x ≠ 0) : OpenAt (diskMap g) x := by
  intro U hU
  have h := e.image_mem_nhds hx (prod_mem_nhds hU (Ioi_mem_nhds zero_lt_one))
  rw [he, show cone g (x,1) = strip g x by simp [cone]] at h
  let f := fun u : M => ‖strip g x‖ • u.val
  have hf : Continuous f := by unfold f; fun_prop
  have hm : f (diskMap g x) = strip g x := restore _
  rw [← hm] at h
  apply mem_of_superset (hf.continuousAt.preimage_mem_nhds h)
  rintro y ⟨⟨z,r⟩,⟨hz,hr⟩,hzy⟩
  change r • strip g z = ‖strip g x‖ • y.val at hzy
  have hp : 0 < r := hr
  have eq : strip g z = (r⁻¹ * ‖strip g x‖) • y.val := by
    rw [mul_smul, ← hzy, inv_smul_smul₀ hp.ne']
  refine ⟨z,hz,?_⟩
  rw [diskMap, Function.comp_apply, eq]
  exact rad_of_ray (mul_pos (inv_pos.mpr hp) (norm_pos_iff.mpr hn))

theorem local_injection {t : ℝ} (h : ContDiff ℝ ∞ g) (hn : g t ≠ 0)
    (hi : ∀ c : ℂ, deriv g t ≠ c • g t) :
    ∃ W ∈ 𝓝 ((t,0) : X), InjOn (diskMap g) W := by
  obtain ⟨e,he,hmem⟩ := cone_homeo h t hn hi
  let lift := fun x : X => (x, ‖g t‖ * ‖strip g x‖⁻¹)
  have hl : ContinuousAt lift (t,0) := continuousAt_id.prodMk
    (continuousAt_const.mul ((smooth_strip h).continuous.continuousAt.norm.inv₀
      (by simp [hn])))
  have hm : lift (t,0) ∈ e.source := by
    simpa [lift, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hn)] using hmem
  let W := lift ⁻¹' e.source ∩ {x | strip g x ≠ 0}
  have hw : W ∈ 𝓝 ((t,0) : X) := inter_mem (hl.preimage_mem_nhds
    (e.open_source.mem_nhds hm)) ((smooth_strip h).continuous.continuousAt.eventually_ne
      (by simp [hn]))
  have eq (x : X) (hx : x ∈ W) :
      e (lift x) = ‖g t‖ • (diskMap g x).val := by
    rw [he, diskMap, Function.comp_apply, rad_val hx.2]
    exact mul_smul _ _ _
  refine ⟨W,hw,fun x hx y hy heq => ?_⟩
  have H : lift x = lift y := e.injOn hx.1 hy.1 (by rw [eq x hx,eq y hy,heq])
  exact congrArg Prod.fst H

theorem local_properties {t : ℝ} (h : ContDiff ℝ ∞ g) (hn : g t ≠ 0)
    (hi : ∀ c : ℂ, deriv g t ≠ c • g t) :
    ∀ᶠ x in 𝓝 ((t,0) : X), strip g x ≠ 0 ∧ ContinuousAt (diskMap g) x ∧ OpenAt (diskMap g) x := by
  obtain ⟨e,he,hmem⟩ := cone_homeo h t hn hi
  have hm : ∀ᶠ x in 𝓝 ((t,0) : X), (x,1) ∈ e.source :=
    (continuousAt_id.prodMk continuousAt_const).preimage_mem_nhds (e.open_source.mem_nhds hmem)
  have hne : strip g (t,0) ≠ 0 := by simpa using hn
  filter_upwards [hm,(smooth_strip h).continuous.continuousAt.eventually_ne hne] with x hx hnx
  exact ⟨hnx, (rad_cont hnx).comp ((smooth_strip h).continuous.continuousAt),
    openAt_of_cone he hx hnx⟩

end Scottish115.Ribbon

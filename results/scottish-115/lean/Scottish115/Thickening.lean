import Scottish115.Collar

noncomputable section
open Set Topology Filter
namespace Scottish115.Ribbon
open Hopf
variable {p q : S3} {T : S3 ≃ₜ S3} {Q : ℕ} {B : Base p q T Q}

namespace Curves.Width
variable {C : Curves B} {c : ∀ m : Mark p q, Path m.val (T m.val)} {τ : ℝ}
variable (W : C.Width c τ)

def scale (z : Disk) := W.d • z.val

theorem disk_le (z : Disk) : ‖z.val‖ ≤ 1 := by
  simpa only [Metric.mem_closedBall,dist_zero_right] using z.prop

theorem scale_norm (z : Disk) : ‖W.scale z‖ = W.d * ‖z.val‖ := by
  rw [scale,norm_smul,Real.norm_eq_abs,abs_of_pos W.pos]

theorem scale_le (z : Disk) : ‖W.scale z‖ ≤ W.d := by
  rw [W.scale_norm]
  exact mul_le_of_le_one_right W.pos.le (disk_le z)

theorem scale_onto {v : D₂} (h : ‖v‖ < W.d) : ∃ z, W.scale z = v := by
  refine ⟨⟨W.d⁻¹ • v, ?_⟩, smul_inv_smul₀ W.pos.ne' v⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr W.pos), inv_mul_le_iff₀ W.pos, mul_one]
  exact h.le

def ψ (s : ℝ) (z : Slice p q) : S3 := B.H (C.chart z.1 s (W.scale z.2))

private theorem joinMaps {A Y Z R : Type} [TopologicalSpace A] [DiscreteTopology A]
    [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace R]
    (f : Y → (A × Z) → R) (hf : ∀ a, Continuous (fun u : Y × Z => f u.1 (a,u.2))) :
    Continuous (Function.uncurry f) := by
  have hc : Continuous (fun v : A × (Y × Z) => f v.2.1 (v.1,v.2.2)) :=
    continuous_prod_of_discrete_left.mpr hf
  exact hc.comp (show Continuous (fun v : Y × A × Z => (v.2.1,v.1,v.2.2)) by fun_prop)

theorem cont : Continuous (Function.uncurry W.ψ) := by
  apply joinMaps
  intro m
  let L := fun u : ℝ × Disk => (u.1,W.scale u.2)
  have hl : Continuous L := by unfold L scale; fun_prop
  have hs : Continuous (strip (C.g m) ∘ L) := (smooth_strip (C.smooth m)).continuous.comp hl
  have h : Continuous (rad ∘ strip (C.g m) ∘ L) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have hn : (strip (C.g m) ∘ L) x ≠ 0 := W.ne _ (W.scale_le x.2) m x.1
    exact (rad_cont hn).comp (f := strip (C.g m) ∘ L) hs.continuousAt
  exact B.H.continuous.comp h

theorem fibers (s t : ℝ) (z w : Slice p q) :
    W.ψ s z = W.ψ t w ↔ z = w ∧ Modulo Q s t := by
  constructor
  · intro e
    obtain ⟨hm,hd,h⟩ := W.sep _ _ (W.scale_le z.2) (W.scale_le w.2)
      z.1 w.1 s t (B.H.injective e)
    have hd' : z.2.val = w.2.val := by
      simpa only [scale,inv_smul_smul₀ W.pos.ne'] using
        congrArg (fun v : D₂ => W.d⁻¹ • v) hd
    exact ⟨Prod.ext hm (Subtype.ext hd'),h⟩
  · rintro ⟨rfl,h⟩
    exact congrArg B.H (C.periodic _ h _)

theorem translate (s : ℝ) (z : Slice p q) : T (W.ψ s z) = W.ψ (s+1) z := by
  apply B.H.symm.injective
  rw [B.law,ψ,ψ,B.H.symm_apply_apply,B.H.symm_apply_apply]
  have hs := C.shift_strip z.1 s (W.scale z.2) 1
  rw [Int.cast_one,mul_one] at hs
  simp only [chart,diskMap,Function.comp_apply,hs,
    rad_phase B.θ (W.ne _ (W.scale_le z.2) z.1 s)]

theorem inner (s : ℝ) (z : Slice p q) (hz : ‖z.2.val‖ < 1) :
    W.ψ s z ∈ interior (range (Function.uncurry W.ψ)) := by
  have h : ‖W.scale z.2‖ < W.d := by
    rw [W.scale_norm]
    exact mul_lt_of_lt_one_right W.pos hz
  obtain ⟨t,ht,hm⟩ := modulo_rep (show 0 < (Q:ℝ) by exact_mod_cast B.pos) s 0
  rw [(W.fibers s t z z).mpr ⟨rfl,hm⟩,mem_interior_iff_mem_nhds]
  let U := {x : X | ‖x.2‖ < W.d}
  have hu : U ∈ 𝓝 (t,W.scale z.2) :=
    (isOpen_lt continuous_snd.norm continuous_const).mem_nhds h
  have he := B.H.isOpenMap.image_mem_nhds (W.opens _ h.le z.1 t ht U hu)
  refine mem_of_superset he ?_
  rintro _ ⟨_,⟨⟨a,b⟩,hb,rfl⟩,rfl⟩
  obtain ⟨u,rfl⟩ := W.scale_onto (v := b) hb
  exact ⟨(a,z.1,u), rfl⟩

def tubes : Tubes T Q (Slice p q) where
  ψ := W.ψ
  chart := W.cont
  weight z := 1 - ‖z.2.val‖
  cont := by fun_prop
  bounds z := ⟨sub_nonneg.mpr (disk_le _), sub_le_self _ (norm_nonneg _)⟩
  outside := (interior (range (Function.uncurry W.ψ)))ᶜ
  closed := isOpen_interior.isClosed_compl
  cover x := by
    by_cases h : x ∈ interior (range (Function.uncurry W.ψ))
    · obtain ⟨⟨s,z⟩,e⟩ := interior_subset h
      exact Or.inr ⟨s,z,e.symm⟩
    · exact Or.inl h
  boundary s z hz := sub_eq_zero.mpr
    (le_antisymm (le_of_not_gt (fun h => hz (W.inner s z h))) (disk_le _))
  eq_iff := W.fibers
  translate := W.translate

theorem marked (m : Mark p q) : W.tubes.Marked m.val := by
  let z : Disk := ⟨0,by simp⟩
  refine ⟨(m,z),?_,?_⟩
  · change 1 - ‖(0:D₂)‖ = 1
    simp
  · change B.H (C.chart m 0 (W.d • (0:D₂))) = m.val
    simp [C.start]

end Curves.Width
end Scottish115.Ribbon

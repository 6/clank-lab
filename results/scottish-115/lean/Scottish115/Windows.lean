import Scottish115.Shear
import Scottish115.Rapid

/-! An open relation between a point on a moving fibre and a destination.
It is invariant under common phase in the first argument. This deals with
a zero first coordinate, where the shear has no transverse effect. -/

noncomputable section
open Set Filter Topology
namespace Scottish115.Hopf

structure Goal where
  good : M → M → Prop
  op : IsOpen {v : M × M | good v.1 v.2}
  invariant : ∀ x y s, good x y → good (rot s x) y

namespace Goal

def reaches (W : Goal) (H : M ≃ₜ M) : Prop :=
  ∀ x y, ∃ t, W.good (H (rot t x)) y

def allow (W : Goal) : Goal where
  good x y := ∃ a, W.good (twist a x) y
  op := by
    simp only [ofPred_exists]
    exact isOpen_iUnion fun a => W.op.preimage
      ((cont_twist (continuous_const (y := a)) continuous_fst).prodMk continuous_snd)
  invariant x y s := by
    rintro ⟨a, ha⟩
    exact ⟨a, by rw [twist_rot]; exact W.invariant _ _ _ ha⟩

def changeBasis (W : Goal) : Goal where
  good x y := W.good (mix x) y
  op := W.op.preimage ((cont_mix.comp continuous_fst).prodMk continuous_snd)
  invariant x y s h := by rw [mix_rot]; exact W.invariant _ _ _ h

def near (η : ℝ) : Goal where
  good x y := ∃ s, dist (rot s x) y < η
  op := by
    simp only [ofPred_exists]
    exact isOpen_iUnion fun s =>
      isOpen_lt ((rot_cont (continuous_const (y := s)) continuous_fst).dist continuous_snd)
        continuous_const
  invariant x y s := by
    rintro ⟨t, ht⟩
    exact ⟨t-s, by rw [← rot_add, sub_add_cancel]; exact ht⟩

variable {H : M ≃ₜ M} {k : ℕ} (W : Goal)

private theorem at_pole (x y : M) (a t : ℝ) (hg : W.good (twist a (H (rot t x))) y)
    (hz : z (H (rot t x)) = 0) :
    ∀ᶠ v : M × M in 𝓝 (x, y), ∀ b, W.good (twist b (H (rot t v.1))) v.2 := by
  have h (b : ℝ) : W.good (twist b (H (rot t x))) y := by
    rw [twist_pole _ hz] at hg ⊢
    simpa only [← rot_add, sub_add_cancel] using W.invariant _ _ (b-a) hg
  have hall : ∀ᶠ v : M × M in 𝓝 (x, y), ∀ b ∈ Icc (0:ℝ) 1,
      W.good (twist b (H (rot t v.1))) v.2 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro b _
    have hc : Continuous (fun p : (M × M) × ℝ =>
        (twist p.2 (H (rot t p.1.1)), p.1.2)) :=
      (cont_twist continuous_snd (H.continuous.comp
        (rot_cont continuous_const continuous_fst.fst))).prodMk continuous_fst.snd
    exact (W.op.preimage hc).eventually_mem (h b)
  filter_upwards [hall] with v hv b
  obtain ⟨c, hc, hm⟩ := modulo_rep zero_lt_one b 0
  rw [twist_mod hm]
  exact hv c (by simpa using hc)

theorem replace_angle (stage : Stage H (k*4)) (hk : 0 < k)
    (hit : W.allow.reaches H) : ∃ L : ℝ, W.reaches (H.trans (shear k L)) := by
  let P := fun (L : ℝ) (v : M × M) => ∃ t, W.good (shear k L (H (rot t v.1))) v.2
  suffices h : ∃ L, ∀ v, P L v by
    obtain ⟨L, hl⟩ := h
    exact ⟨L, fun x y => hl (x, y)⟩
  apply common_scale
  rintro ⟨x, y⟩
  obtain ⟨t, a, hg⟩ := hit x y
  by_cases hz : z (H (rot t x)) = 0
  · exact ⟨0, (W.at_pole x y a t hg hz).mono fun v hv L _ => ⟨t, hv _⟩⟩
  let f := fun (u : ℝ) (v : M × M) => drive k (H (rot u v.1))
  have hf : Continuous (fun p : ℝ × (M × M) => f p.1 p.2) :=
    (cont_drive k).comp (H.continuous.comp (rot_cont continuous_fst continuous_snd.fst))
  let g := fun (u : ℝ) (v : M × M) => W.good (twist a (H (rot u v.1))) v.2
  have hg' : ∀ᶠ p : ℝ × (M × M) in 𝓝 (t, (x, y)), g p.1 p.2 := by
    have hc : Continuous (fun p : ℝ × (M × M) =>
        (twist a (H (rot p.1 p.2.1)), p.2.2)) :=
      (cont_twist continuous_const (H.continuous.comp
        (rot_cont continuous_fst continuous_snd.fst))).prodMk continuous_snd.snd
    exact (W.op.preimage hc).eventually_mem hg
  obtain ⟨B, hb⟩ := rapid (x := (x,y)) (f := f) (g := g) hf (stage.varies hk x t hz) hg' a
  refine ⟨B, ?_⟩
  filter_upwards [hb] with v hv L hL
  obtain ⟨u, hu, hm⟩ := hv L hL
  exact ⟨u, by rw [shear_apply, twist_mod hm]; exact hu⟩

end Goal
end Scottish115.Hopf

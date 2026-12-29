import Scottish115.Action
import Scottish115.Windows

/-! An explicit fibre mover, avoiding packing, isotopy and lifting. -/
noncomputable section
open Set Complex
namespace Scottish115.Hopf

/-- Use three shears. Each loses a factor four in the order of the
subgroup still commuting with the map. -/
theorem projective {η : ℝ} (hη : 0 < η) {n : ℕ} (hn : 0 < n) :
    ∃ H : M ≃ₜ M, Stage H n ∧ (Goal.near η).reaches H := by
  let C := Goal.near η
  let B := C.allow.changeBasis
  let A := B.allow.changeBasis
  have hstart : A.allow.reaches (Homeomorph.refl M) := by
    intro x y
    obtain ⟨a, b, c, s, he⟩ := steer x y
    refine ⟨0, a, b, c, s, ?_⟩
    change dist (rot s (twist c (mix (twist b (mix (twist a (rot 0 x))))))) y < η
    rwa [rot_zero, he, dist_self]
  have st := start (n*4*4*4)
  obtain ⟨l, hl⟩ := A.replace_angle st (by positivity) hstart
  have st₁ := (st.sheared l).mixed
  obtain ⟨m, hm⟩ := B.replace_angle st₁ (by positivity) hl
  have st₂ := (st₁.sheared m).mixed
  obtain ⟨r, hr⟩ := C.replace_angle st₂ hn hm
  exact ⟨_, st₂.sheared r, hr⟩

private theorem fine_phase {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ x s t, |s-t| < δ → dist (rot s x) (rot t x) < η := by
  obtain ⟨δ, hd, h⟩ := Metric.continuousAt_iff.mp (phase_cont.continuousAt (x := 0)) η hη
  refine ⟨δ, hd, fun x s t hst => ?_⟩
  have he : phase s - phase t = (phase (s-t) - 1) * phase t := by
    rw [sub_mul, ← phase_add, sub_add_cancel, one_mul]
  have hb := h (x := s-t) (by simpa [Real.dist_eq] using hst)
  rw [phase_zero, dist_eq_norm] at hb
  rw [Subtype.dist_eq, dist_eq_norm, rot_val, rot_val, ← sub_smul, norm_smul, he]
  simpa using hb

private theorem grid_turn {n : ℕ} (hn : 0 < (n:ℝ)) (s : ℝ) :
    ∃ t : ℝ, phase t ^ n = 1 ∧ |t-s| < 1/(n:ℝ) := by
  refine ⟨(⌊n*s⌋:ℝ) / n, ?_, ?_⟩
  · rw [phase_pow, mul_div_cancel₀ _ hn.ne', phase_int]
  · rw [div_sub' hn.ne', abs_div, abs_of_pos hn, div_lt_div_iff_of_pos_right hn, abs_lt]
    constructor <;> linarith [Int.floor_le (n*s), Int.lt_floor_add_one (n*s)]

theorem spreads : Spreads := by
  intro a k hk η hη
  obtain ⟨δ, hd, hclose⟩ := fine_phase (by positivity : 0 < η/2)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hd
  let n := k*(j+1)
  have hn : 0 < n := by unfold n; positivity
  have hsmall : 1/(n:ℝ) < δ :=
    (one_div_le_one_div_of_le (by positivity : 0 < (j:ℝ)+1)
      (by exact_mod_cast Nat.le_mul_of_pos_left (j+1) hk : (j:ℝ)+1 ≤ n)).trans_lt hj
  obtain ⟨H, stage, near⟩ := projective (by positivity : 0 < η/2) hn
  refine ⟨H, stage.comm _ ?_, fun x y => ?_⟩
  · have hk' : (0:ℝ) < k := by exact_mod_cast hk
    rw [pow_mul, phase_pow, mul_div_cancel₀ _ hk'.ne']
    have hv : phase a = 1 := by simpa using phase_int (a:ℤ)
    rw [hv, one_pow]
  · obtain ⟨u, s, hu⟩ := near x y
    obtain ⟨t, ht, hts⟩ := grid_turn (n := n) (by exact_mod_cast hn) s
    refine ⟨t+u, ?_⟩
    rw [rot_add, stage.comm t ht]
    have hv := hclose (H (rot u x)) _ _ (hts.trans hsmall)
    exact (dist_triangle _ _ _).trans_lt ((add_lt_add hv hu).trans_eq (by ring))

theorem fibres : FibreMotion := fibre_motion spreads

end Scottish115.Hopf

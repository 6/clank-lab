import Scottish115.Phase

/-! The two complex coordinates and the common scalar action. -/

noncomputable section
open Set Complex
namespace Scottish115.Hopf

abbrev M := HopfSphere
def z (x : M) := x.val 0
def w (x : M) := x.val 1

theorem cont_z : Continuous z := (PiLp.continuous_apply _ _ _).comp continuous_subtype_val
theorem cont_w : Continuous w := (PiLp.continuous_apply _ _ _).comp continuous_subtype_val

theorem coords {x y : M} (hz : z x = z y) (hw : w x = w y) : x = y :=
  Subtype.ext (PiLp.ext (Fin.forall_fin_two.mpr ⟨hz, hw⟩))

theorem sphere (x : M) : ‖z x‖^2 + ‖w x‖^2 = 1 := by
  have hx : ‖x.val‖ = 1 := by simp
  have h := EuclideanSpace.norm_sq_eq x.val
  rw [hx, one_pow, Fin.sum_univ_two] at h
  exact h.symm

def point (u v : ℂ) (h : ‖u‖^2 + ‖v‖^2 = 1) : M := by
  refine ⟨WithLp.toLp 2 ![u, v], Metric.mem_sphere.mpr ?_⟩
  rw [dist_zero_right]
  apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (show (2:ℕ) ≠ 0 by decide)).mp
  simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] using h

@[simp] theorem point_z (u v : ℂ) (h) : z (point u v h) = u := rfl
@[simp] theorem point_w (u v : ℂ) (h) : w (point u v h) = v := rfl

theorem cont_coords {X : Type*} [TopologicalSpace X] (f : X → M)
    (hz : Continuous (fun t => z (f t))) (hw : Continuous (fun t => w (f t))) :
    Continuous f := by
  apply continuous_induced_rng.mpr
  change Continuous (fun t => (f t).val)
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℂ)).comp (f := fun t => (f t).val.ofLp)
  exact continuous_pi (Fin.forall_fin_two.mpr ⟨hz, hw⟩)

def rot (t : ℝ) (x : M) : M :=
  point (phase t * z x) (phase t * w x) (by simp [sphere])

@[simp] theorem rot_z (t : ℝ) (x : M) : z (rot t x) = phase t * z x := rfl
@[simp] theorem rot_w (t : ℝ) (x : M) : w (rot t x) = phase t * w x := rfl

theorem rot_val (t : ℝ) (x : M) : (rot t x).val = phase t • x.val := by
  apply PiLp.ext
  exact Fin.forall_fin_two.mpr ⟨rfl, rfl⟩

theorem cont_rot : Continuous (fun v : ℝ × M => rot v.1 v.2) :=
  cont_coords _ ((phase_cont.comp continuous_fst).mul (cont_z.comp continuous_snd))
    ((phase_cont.comp continuous_fst).mul (cont_w.comp continuous_snd))

theorem rot_cont {X : Type*} [TopologicalSpace X] {s : X → ℝ} {x : X → M}
    (hs : Continuous s) (hx : Continuous x) : Continuous (fun t => rot (s t) (x t)) :=
  cont_rot.comp (hs.prodMk hx)

@[simp] theorem rot_zero (x : M) : rot 0 x = x := by apply coords <;> simp

theorem rot_add (s t : ℝ) (x : M) : rot (s+t) x = rot s (rot t x) := by
  apply coords <;> simp [phase_add, mul_assoc]

theorem rot_mod {s t : ℝ} (h : Modulo 1 s t) (x : M) : rot s x = rot t x := by
  apply coords <;> simp [phase_mod h]

theorem rot_free {t : ℝ} {x : M} (h : rot t x = x) : ∃ i : ℤ, t = i := by
  apply phase_one
  have h₁ : phase t * z x = 1 * z x := by rw [← rot_z, h, one_mul]
  have h₂ : phase t * w x = 1 * w x := by rw [← rot_w, h, one_mul]
  by_cases hz : z x = 0
  · apply mul_right_cancel₀ _ h₂
    intro hw
    simpa [hz, hw] using sphere x
  · exact mul_right_cancel₀ hz h₁

def rotation (s : ℝ) : M ≃ₜ M where
  toFun := rot s
  invFun := rot (-s)
  left_inv x := by rw [← rot_add, neg_add_cancel, rot_zero]
  right_inv x := by rw [← rot_add, add_neg_cancel, rot_zero]
  continuous_toFun := rot_cont continuous_const continuous_id
  continuous_invFun := rot_cont continuous_const continuous_id

end Scottish115.Hopf

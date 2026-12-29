import Scottish115.Coordinates

/-! Pass from a fibre-moving homeomorphism on the standard sphere
to the uniform circle action required in Motion. -/
noncomputable section
open Set
namespace Scottish115.Hopf

def action (H : M ≃ₜ S3) (s : ℝ) : S3 ≃ₜ S3 :=
  (H.symm.trans (rotation s)).trans H

theorem action_eq (H : M ≃ₜ S3) (s : ℝ) (x : S3) :
    action H s x = H (rot s (H.symm x)) := rfl

def circle (H : M ≃ₜ S3) : Motion where
  R := action H
  cont := H.continuous.comp (rot_cont continuous_fst (H.symm.continuous.comp continuous_snd))
  zero x := by simp [action_eq]
  add s t x := by simp [action_eq, rot_add]
  integer k x := by
    rw [action_eq, rot_mod (t := 0) ⟨k, by simp⟩, rot_zero, H.apply_symm_apply]
  free s x h := by
    rw [action_eq] at h
    apply rot_free (x := H.symm x)
    exact H.injective (by rw [h, H.apply_symm_apply])
  model a k hk := by
    have hk' : (0:ℝ) < k := by exact_mod_cast hk
    refine ⟨H, phase (a/(k:ℝ)), ⟨k, hk, ?_⟩, fun x => ?_⟩
    · rw [phase_pow, mul_div_cancel₀ _ hk'.ne']
      simpa using phase_int (a:ℤ)
    · simp only [action_eq, H.symm_apply_apply, rot_val]

def Spreads : Prop :=
  ∀ (a k : ℕ), 0 < k → ∀ η : ℝ, 0 < η → ∃ B : M ≃ₜ M,
    (∀ x, B (rot (a/(k:ℝ)) x) = rot (a/(k:ℝ)) (B x)) ∧
    ∀ x y, ∃ t : ℝ, dist (B (rot t x)) y < η

theorem fibre_motion (spread : Spreads) : FibreMotion := by
  rintro f ⟨H, u, ⟨k, hk, hu⟩, hf⟩ η hη
  obtain ⟨a, ha, he⟩ := rational_phase hk hu
  obtain ⟨δ, hδ, closer⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous H.continuous) η hη
  obtain ⟨B, hb, hd⟩ := spread a k hk δ hδ
  let J := B.trans H
  refine ⟨circle J, a, k, hk, ha, ?_, fun x y => ?_⟩
  · ext x : 1
    obtain ⟨z, rfl⟩ := J.surjective x
    change action J _ (J z) = f (H (B z))
    rw [action_eq, J.symm_apply_apply, show J _ = H (B _) from rfl, hb]
    apply H.symm.injective
    apply Subtype.ext
    rw [H.symm_apply_apply, rot_val, he, hf]
  · obtain ⟨t, ht⟩ := hd (J.symm x) (H.symm y)
    obtain ⟨v, hv, hm⟩ := modulo_rep zero_lt_one t 0
    refine ⟨v, by simpa using hv, ?_⟩
    have h := closer ht
    rw [H.apply_symm_apply, rot_mod hm] at h
    exact h

end Scottish115.Hopf

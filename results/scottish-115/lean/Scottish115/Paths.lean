import Scottish115.Seams

/-! Perturb the old paths by a time-dependent rotation. Only the original
paths need a common modulus, even when the new period is large. -/

open Set
noncomputable section
namespace Scottish115.Motion
variable {p q : S3} (U : Motion) {α θ r : ℝ}

abbrev Paths (p q : S3) (f : S3 ≃ₜ S3) := ∀ m : Mark p q, Path m.val (f m.val)

def tune (α θ : ℝ) (c : Paths p q (U.R α)) : Paths p q (U.R θ) := fun m =>
  { toFun := fun t => U.R (t.val * (θ-α)) (c m t)
    continuous_toFun := U.cont.comp
      ((continuous_subtype_val.mul continuous_const).prodMk (c m).continuous)
    source' := by simp [U.zero]
    target' := by simp [← U.add] }

def Short (α : ℝ) (c : Paths p q (U.R α)) (r : ℝ) : Prop :=
  ∀ (m : Mark p q) (t : unitInterval) (i : ℤ), -2 ≤ i → i ≤ 1 →
    dist (U.R (i * α) (c m t)) m.val < r

theorem choose_paths (hp : ShortPath (U.R α) p r) (hq : ShortPath (U.R α) q r) :
    ∃ c : Paths p q (U.R α), U.Short α c r := by
  have hall (m : Mark p q) : ShortPath (U.R α) m.val r := by
    rcases m.property with h | h
    · rwa [h]
    · rwa [h]
  choose c hc using hall
  refine ⟨c, fun m t i hi hi' => ?_⟩
  obtain ⟨h₀, h₁, h₂, h₃⟩ := hc m t
  have cases : i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · rw [← U.neg, ← U.neg, ← U.add] at h₃
    rw [show ((-2:ℤ):ℝ)*α = -α + -α by push_cast; ring]
    exact h₃
  · simpa [U.neg] using h₂
  · simpa [U.zero] using h₀
  · simpa using h₁

theorem path_modulus {f : S3 ≃ₜ S3} (c : Paths p q f) {d : ℝ} (hd : 0 < d) :
    ∃ δ > 0, δ ≤ 1 ∧ ∀ (m : Mark p q) (u v : unitInterval),
      |u.val-v.val| < δ → dist (c m u) (c m v) < d := by
  have hall (m : Mark p q) := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (c m).continuous) d hd
  choose a ha hv using hall
  let m : Mark p q := ⟨p, Or.inl rfl⟩
  let n : Mark p q := ⟨q, Or.inr rfl⟩
  refine ⟨min 1 (min (a m) (a n)), lt_min one_pos (lt_min (ha _) (ha _)),
    min_le_left _ _, fun w u v huv => hv w ?_⟩
  rw [Subtype.dist_eq, Real.dist_eq]
  obtain ⟨hp, hq⟩ := lt_min_iff.mp (lt_min_iff.mp huv).2
  rcases w.property with h | h
  · rwa [show w = m from Subtype.ext h]
  · rwa [show w = n from Subtype.ext h]

theorem tune_close {d : ℝ} (hd : 0 < d) :
    ∃ ξ > 0, ∀ θ α : ℝ, |θ-α| < ξ → ∀ (c : Paths p q (U.R α)) m t,
      dist (U.tune α θ c m t) (c m t) < d := by
  obtain ⟨ξ, hξ, hmod⟩ := U.modulus hd
  refine ⟨ξ, hξ, fun θ α hθ c m t => ?_⟩
  change dist (U.R (t.val*(θ-α)) (c m t)) _ < d
  convert hmod (t.val*(θ-α)) 0 (c m t) (c m t) ?_ (by simpa using hξ) using 1
  · rw [U.zero]
  · rw [sub_zero, abs_mul, abs_of_nonneg t.property.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) t.property.2).trans_lt hθ

def Controls (d η : ℝ) : Prop :=
  ∀ s t x y, |s-t| < d → dist x y < d → dist (U.R s x) (U.R t y) < η

variable {d η δ P : ℝ} {U : Motion}

theorem Controls.close (h : U.Controls d η) (hd : 0 < d) (hη : 0 < η)
    (hθ : |θ-α| < d/2) : D (U.R θ) (U.R α) < η := by
  apply D_lt hη
  intro x b
  rw [U.signed, U.signed]
  apply h _ _ _ _ _ (by simpa using hd)
  rw [← mul_sub, abs_mul, abs_sign, one_mul]
  linarith

theorem Controls.near (h : U.Controls d η) (hd : 0 < d) (hη : η ≤ r)
    (hθ : |θ-α| < d/2) {c : Paths p q (U.R α)} (hc : U.Short α c r)
    (A : Tubes (U.R θ) P (Slice p q))
    (ha : ∀ (u : unitInterval) (z : Slice p q), dist (A.ψ u.val z) (c z.1 u) < d/4) :
    A.Near p q r := by
  intro z
  refine ⟨z.1.val, z.1.property, fun s hs => ?_⟩
  obtain ⟨i, t, hi, hi', rfl⟩ := four_arcs hs
  have hi'' : |(i:ℝ)| ≤ 2 := abs_le.mpr ⟨by exact_mod_cast hi,
    by exact_mod_cast (show i ≤ 2 by omega)⟩
  have hiθ : |i*θ - i*α| < d := by
    rw [← mul_sub, abs_mul]
    exact (mul_le_mul_of_nonneg_right hi'' (abs_nonneg _)).trans_lt (by linarith)
  rw [U.translated]
  have h₁ := h _ _ _ _ hiθ ((ha t z).trans (by linarith))
  have h₂ := hc z.1 t i hi hi'
  exact (dist_triangle _ _ _).trans_lt (by linarith)

theorem Controls.slip (h : U.Controls d (η/2)) (hd : 0 < d) (hη : 0 < η)
    (hδ : δ ≤ 1) {c : Paths p q (U.R α)}
    (hc : ∀ (m : Mark p q) (u v : unitInterval),
      |u.val-v.val| < δ → dist (c m u) (c m v) < d/4)
    (A : Tubes (U.R θ) P (Slice p q))
    (ha : ∀ (u : unitInterval) (z : Slice p q), dist (A.ψ u.val z) (c z.1 u) < d/4)
    {N : ℕ} (hN : ((N:ℝ)+1) * (8/(P-8)) < δ) : A.Slip N η := by
  intro s t z hst
  refine seam (f := fun u => A.ψ u z) hδ hη ?_ (hst.trans_lt hN)
  intro i u v huv
  rw [U.translated, U.translated]
  apply h _ _ _ _ (by simpa using hd)
  exact (dist_triangle4_right _ _ (c z.1 u) (c z.1 v)).trans_lt
    (by linarith [ha u z, ha v z, hc z.1 u v huv])

end Scottish115.Motion

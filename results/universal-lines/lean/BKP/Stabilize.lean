import Mathlib

/-! Increasing spans stabilize. -/

open Set

namespace BKP

theorem stabilize {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {l r : ℝ} (hlr : l < r) (D : Set ℝ) (f : ℝ → E) (g : ℝ → E →ₗ[ℝ] ℝ)
    (h : ∀ s ∈ D, ∀ u ∈ Ioo l r, s < u → g u (f s) = 0) :
    ∃ p, l ≤ p ∧ p < r ∧ ∀ s ∈ D, ∀ u ∈ Ioo p r, s ∈ Ioo p r → g u (f s) = 0 := by
  classical
  -- `W u` is the span of the vectors `f s` with `s ∈ D`, `s < u`.
  let W : ℝ → Submodule ℝ E := fun u => Submodule.span ℝ (f '' {s | s ∈ D ∧ s < u})
  have mono : ∀ u₁ u₂, u₁ ≤ u₂ → W u₁ ≤ W u₂ := fun u₁ u₂ h12 =>
    Submodule.span_mono (Set.image_mono fun s hs => ⟨hs.1, lt_of_lt_of_le hs.2 h12⟩)
  let d : ℝ → ℕ := fun u => Module.finrank ℝ (W u)
  have hne : (d '' Ioo l r).Nonempty := (nonempty_Ioo.mpr hlr).image d
  have hbdd : BddAbove (d '' Ioo l r) :=
    ⟨Module.finrank ℝ E, by
      rintro _ ⟨u, -, rfl⟩
      exact Submodule.finrank_le _⟩
  obtain ⟨p, hp, hpmax⟩ := Nat.sSup_mem hne hbdd
  have hle : ∀ u ∈ Ioo l r, d u ≤ d p := fun u hu => hpmax ▸ le_csSup hbdd ⟨u, hu, rfl⟩
  -- On `Ioo p r` the span is constant.
  have hconst : ∀ u ∈ Ioo p r, W u = W p := by
    intro u hu
    have hul : u ∈ Ioo l r := ⟨hp.1.trans hu.1, hu.2⟩
    exact (Submodule.eq_of_le_of_finrank_le (mono p u hu.1.le) (hle u hul)).symm
  -- `g u` vanishes on `W u`.
  have hvan : ∀ u ∈ Ioo l r, W u ≤ LinearMap.ker (g u) := by
    intro u hu
    rw [Submodule.span_le]
    rintro _ ⟨s, ⟨hsD, hsu⟩, rfl⟩
    exact h s hsD u hu hsu
  refine ⟨p, hp.1.le, hp.2, ?_⟩
  intro s hsD u hu hs
  set s' := (s + r) / 2 with hs'
  have hss' : s < s' := by rw [hs']; linarith [hs.2]
  have hs'J : s' ∈ Ioo p r := ⟨by linarith [hs.1], by rw [hs']; linarith [hs.2]⟩
  have hmem : f s ∈ W s' := Submodule.subset_span ⟨s, ⟨hsD, hss'⟩, rfl⟩
  rw [hconst s' hs'J, ← hconst u hu] at hmem
  exact hvan u ⟨hp.1.trans hu.1, hu.2⟩ hmem

end BKP

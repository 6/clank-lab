import Full

/- Lemma 4. Supply the rearrangement bound proved in ArcBound.lean. -/
open MeasureTheory Set Filter Topology Real
open scoped Classical
namespace Graham.TorusSmoothing
open Graham.TorusFourier
open Graham.PathLimit (Phi)

theorem smoothing
    {L H r : ℕ → ℝ}
    (hL : ∀ n, 0 < L n)
    (hH2 : ∀ n, 2 ≤ H n)
    (hH_top : Tendsto H atTop atTop)
    (hr_pos : ∀ n, 0 < r n)
    (hr_le : ∀ n, r n ≤ (H n) ^ (-(1 : ℝ) / 5))
    {f₁ f₂ f₃ : ℕ → T2 → ℝ}
    (hf₁ : ∀ n, Measurable (f₁ n)) (hf₁01 : ∀ n x, f₁ n x ∈ Set.Icc (0 : ℝ) 1)
    (hf₂ : ∀ n, Measurable (f₂ n)) (hf₂01 : ∀ n x, f₂ n x ∈ Set.Icc (0 : ℝ) 1)
    (hf₃ : ∀ n, Measurable (f₃ n)) (hf₃01 : ∀ n x, f₃ n x ∈ Set.Icc (0 : ℝ) 1)
    (hgap₁ : ∀ K : ℝ, 1 < K →
      Tendsto (fun n => ∑' k : Fin 2 → ℤ,
        if 1 / K ≤ r n * freqNorm (L n) k ∧ r n * freqNorm (L n) k ≤ K
        then energy (f₁ n) k else 0) atTop (𝓝 0))
    (hgap₂ : ∀ K : ℝ, 1 < K →
      Tendsto (fun n => ∑' k : Fin 2 → ℤ,
        if 1 / K ≤ r n * freqNorm (L n) k ∧ r n * freqNorm (L n) k ≤ K
        then energy (f₂ n) k else 0) atTop (𝓝 0))
    (hgap₃ : ∀ K : ℝ, 1 < K →
      Tendsto (fun n => ∑' k : Fin 2 → ℤ,
        if 1 / K ≤ (H n * r n) * freqNorm (L n) k ∧ (H n * r n) * freqNorm (L n) k ≤ K
        then energy (f₃ n) k else 0) atTop (𝓝 0))
    (hPhi_in : Tendsto (fun n =>
      (1 / (2 * Real.pi)) * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫ x : T2,
          Phi (f₁ n x)
              (f₂ n (shiftL (L n) (Complex.exp (Complex.I * (θ : ℂ))) x))
              (f₃ n (shiftL (L n) (Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x)))
      atTop (𝓝 0)) :
    Tendsto (fun n =>
      (1 / (2 * Real.pi)) * ∫ θ in Set.Ioo (0 : ℝ) (2 * Real.pi),
        ∫ x : T2,
          Phi (torusDiskAvg (L n) (r n) (f₁ n) x)
              (torusDiskAvg (L n) (r n) (f₂ n) (shiftL (L n) (Complex.exp (Complex.I * (θ : ℂ))) x))
              (torusDiskAvg (L n) (H n * r n) (f₃ n)
                (shiftL (L n) (Complex.I * (H n : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) x)))
      atTop (𝓝 0) :=
  eq1_torus_smoothing Graham.Pollard.arc_bound hL hH2 hH_top hr_pos hr_le
    hf₁ hf₁01 hf₂ hf₂01 hf₃ hf₃01 hgap₁ hgap₂ hgap₃ hPhi_in

end Graham.TorusSmoothing

/-- info: 'Graham.TorusSmoothing.smoothing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Graham.TorusSmoothing.smoothing

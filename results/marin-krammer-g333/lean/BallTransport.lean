import FrameArc

/- Identify ArcFlow endpoints on a regular ball
   without requiring a differentiable extension of the clamped path. -/
namespace Marin.Paths
open Rigidity Set Metric
open Explicit (Ix Mat)
open scoped unitInterval
noncomputable section
set_option maxHeartbeats 500000
local notation "A₀" => PowerSeries ℂ
local notation "cf" => PowerSeries.coeff ℂ

private lemma match_on_segment {a b : ℝ} {f g : ℝ → ℂ} (e : f a = g a)
    (d : ∀ s ∈ Icc a b, ∃ D, HasDerivWithinAt f D (Icc a b) s ∧
      HasDerivWithinAt g D (Icc a b) s) (t) (ht : t ∈ Icc a b) : f t = g t := by
  have k (s) (hs : s ∈ Icc a b) :
      HasDerivWithinAt (fun u => f u - g u) 0 (Icc a b) s := by
    obtain ⟨D,a,b⟩ := d s hs
    simpa only [sub_self] using a.sub b
  have eq := constant_of_has_deriv_right_zero (f := fun u => f u - g u)
    (fun s hs => (k s hs).continuousWithinAt)
    (fun s hs => (k s (mem_Icc_of_Ico hs)).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset (Icc_mem_nhdsGE hs.2) (Icc_subset_Icc_left hs.1))) t ht
  exact sub_eq_zero.mp (eq.trans (sub_eq_zero.mpr e))

lemma segment_unique {a b : ℝ} (le : a ≤ b) {A : ℝ → Mat ℂ} {U W : ℝ → Mat A₀}
    (u : ∀ t ∈ Icc a b, DAt U (hTimes (A t) * U t) t)
    (w : ∀ t ∈ Icc a b, ∀ n i j, HasDerivWithinAt (fun s => cf n (W s i j))
      (cf n ((hTimes (A t) * W t) i j)) (Icc a b) t)
    (start : U a = W a) : U b = W b := by
  have same (n : ℕ) (t) (ht : t ∈ Icc a b) : component n (U t) = component n (W t) := by
    induction n generalizing t with
    | zero =>
      ext i j
      apply match_on_segment (f := fun s => cf 0 (U s i j)) (g := fun s => cf 0 (W s i j))
        (by simp only [start]) _ t ht
      intro s hs
      refine ⟨_,(u s hs 0 i j).hasDerivWithinAt,?_⟩
      simpa only [component_base] using w s hs 0 i j
    | succ n ih =>
      ext i j
      apply match_on_segment (f := fun s => cf (n+1) (U s i j)) (g := fun s => cf (n+1) (W s i j))
        (by simp only [start]) _ t ht
      intro s hs
      refine ⟨_,(u s hs (n+1) i j).hasDerivWithinAt,?_⟩
      simpa only [component_step,ih s hs] using w s hs (n+1) i j
  ext i j n
  exact congrArg (fun M => M i j) (same n b (right_mem_Icc.mpr le))

lemma within_unique {A : ℝ → Mat ℂ} {U W : ℝ → Mat A₀}
    (u : ∀ t ∈ Icc (0:ℝ) 1, DAt U (hTimes (A t) * U t) t)
    (w : ∀ t ∈ Icc (0:ℝ) 1, ∀ n i j, HasDerivWithinAt (fun s => cf n (W s i j))
      (cf n ((hTimes (A t) * W t) i j)) (Icc 0 1) t)
    (start : U 0 = W 0) : U 1 = W 1 :=
  segment_unique zero_le_one u w start

theorem ball_transport {r : Root} (m : ℂ) {c : V} {ρ : ℝ} {x y : X} {p : Path x y} {L}
    (reg : ∀ z ∈ ball c ρ, Regular z) (h : Arc r p L) (inside : ∀ t, (p t).val ∈ ball c ρ) :
    flow (rate (residues m) L) 1 * ballSeries r m c x.val = ballSeries r m c y.val := by
  let A := rate (residues m) L
  let U := fun t => flow A t * ballSeries r m c x.val
  let W := fun s => ballSeries r m c (p.extend s).val
  have point (t : I) : W t = ballSeries r m c (p t).val := by
    dsimp only [W]
    rw [p.extend_extends t.property]
  have eq : U 1 = W 1 := by
    apply within_unique (A := A)
    · intro t _
      simpa only [mul_zero,add_zero,mul_assoc,U,A] using
        (DAt.flow (continuous_rate r (residues m) h) t).mul (DAt.const (ballSeries r m c x.val) t)
    · intro t ht n i j
      rw [point ⟨t,ht⟩]
      exact ball_arc m reg h inside ⟨t,ht⟩ n i j
    · simp [U,W,initial]
  simpa [U,A,W] using eq

#print axioms ball_transport
end
end Marin.Paths

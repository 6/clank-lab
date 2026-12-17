import Assembly

namespace KPR
open Filter Topology

/-- Real cusp approaches 0, with S z ≡ i modulo h. -/
noncomputable def cuspPoint (h : ℝ) (j : ℕ) : ℂ :=
  1 / ((j : ℂ) * h - Complex.I)

def Window (z w : ℕ → ℂ) (t : ℝ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop,
    ‖(w n - z n) / ((z n).im : ℂ) - (t : ℂ)‖ ≤ D * Real.sqrt (z n).im

theorem Window.limit {z w : ℕ → ℂ} {t : ℝ} (hw : Window z w t)
    (hs : Tendsto (fun n => (z n).im) atTop (𝓝 0)) :
    Tendsto (fun n => (w n - z n) / ((z n).im : ℂ)) atTop (𝓝 (t : ℂ)) := by
  obtain ⟨D,_,h⟩ := hw
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) h ?_)
  simpa using hs.sqrt.const_mul D

/-- In addition to the unit window, allow any fixed window factor
on any subsequence. The same H and base must work throughout. -/
structure Expansion (h : ℝ) (U : Pair) extends CuspData U where
  atCusp : z = cuspPoint h
  along : ∀ (j : ℕ → ℕ), Tendsto j atTop atTop → ∀ (t : ℝ) (w : ℕ → ℂ),
    Window (z ∘ j) w t →
    Tendsto (fun n => U false (w n) - base (j n) -
      H (-1 / w n - -1 / z (j n))) atTop (𝓝 0)

def SparseReturns (h : ℝ) : Prop :=
  ∀ (t : ℝ) (χ : Phase), (∀ i b, ‖χ i b‖ = 1) →
    ∃ (j : ℕ → ℕ) (w : ℕ → ℂ) (B : ℝ) (k : ℕ → ℕ),
      Tendsto j atTop atTop ∧ 1 ≤ B ∧
      Window (cuspPoint h ∘ j) w t ∧
      (∀ᶠ n in atTop, Path h B (cuspPoint h (j n)).im χ false (cuspPoint h (j n))
        false (w n) 1 (k n)) ∧
      Tendsto (fun n => (k n : ℝ) * toll (cuspPoint h (j n)).im) atTop (𝓝 0)

theorem Expansion.obstructs {h : ℝ} {U : Pair} (d : Expansion h U)
    (close : ∀ t : ℝ, ∃ (j : ℕ → ℕ) (w : ℕ → ℂ), Tendsto j atTop atTop ∧
      Window (cuspPoint h ∘ j) w t ∧
      Tendsto (fun n => ‖U false (cuspPoint h (j n)) - U false (w n)‖) atTop (𝓝 0)) :
    False := by
  obtain ⟨t,ht⟩ := d.toCuspData.profile.horizontal
  change d.H t ≠ d.H 0 at ht
  obtain ⟨j,w,hj,hw,near⟩ := close t
  rw [← d.atCusp] at hw near
  have small := d.small.comp hj
  have hs : Tendsto (fun n => (d.z (j n)).im) atTop (𝓝 0) := small
  have off := hw.limit small
  have move := cusp_shift (z := d.z ∘ j) (w := w) (fun n => d.pos (j n))
    small (d.dir.comp hj) off
  have atW := (d.along j hj t w hw).add ((d.cont t).tendsto.comp move)
  have limW : Tendsto (fun n => U false (w n) - d.base (j n)) atTop (𝓝 (d.H t)) := by
    simpa [Function.comp_def] using atW
  have atZ := d.toCuspData.profile.limit 0 d.z (Eventually.of_forall fun n => by
    simpa [Near, CuspData.profile] using (Real.rpow_pos_of_pos (d.pos n) ((3:ℝ)/2)).le)
    (by simp [CuspData.profile])
  have limZ : Tendsto (fun n => U false (d.z (j n)) - d.base (j n)) atTop (𝓝 (d.H 0)) := by
    simpa [CuspData.profile, Function.comp_def] using atZ.comp hj
  have also : Tendsto (fun n => ‖U false (d.z (j n)) - d.base (j n) -
      (U false (w n) - d.base (j n))‖) atTop (𝓝 0) := by
    simpa only [sub_sub_sub_cancel_right] using near
  have e := tendsto_nhds_unique (limZ.sub limW).norm also
  exact ht (sub_eq_zero.mp (norm_eq_zero.mp e)).symm

theorem incompatible {h : ℝ} {U : Pair} {χ : Phase} (d : Expansion h U)
    (tr : Transfer h U χ) (ret : SparseReturns h) : False := by
  obtain ⟨unit,per,step⟩ := tr
  apply d.obstructs
  intro t
  obtain ⟨j,w,B,k,hj,hB,hw,paths,cheap⟩ := ret t χ unit
  refine ⟨j,w,hj,hw,?_⟩
  rw [← d.atCusp] at paths cheap ⊢
  have hs : Tendsto (fun n => (d.z (j n)).im) atTop (𝓝 0) := d.small.comp hj
  obtain ⟨C,r,hC,hr,est⟩ := step B hB
  have bound := cheap.mul_const C
  rw [zero_mul] at bound
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ bound
  filter_upwards [paths, hs.eventually_lt tendsto_const_nhds hr] with n hp hn
  have b := (cost unit per (est _ (d.pos (j n)) hn) hp).2
  rw [mul_assoc, mul_comm (toll _)]
  simpa using b

structure SparseInputs : Prop where
  inversion : ∀ (h : ℝ) (d : Data), d.valid h →
    ∃ U χ, Transfer h U χ ∧ Nonempty (Expansion h U)
  words : ∀ (h : ℝ), 0 < h → ∀ n : ℕ,
    0 < h * |(col h n).2| → h * |(col h n).2| < 1 → SparseReturns h

theorem main_of_sparse (I : SparseInputs) : Claim := by
  have iff : ∀ q, Occurs q ↔ Allowed q := by
    intro q
    refine ⟨?_, fun hq => KPR_Lemma6 q (Or.symm hq)⟩
    rintro ⟨h,d,hd,rfl⟩
    by_contra bad
    obtain ⟨n, hn, hu⟩ := small_entry hd.1 bad
    obtain ⟨U, χ, tr, ⟨e⟩⟩ := I.inversion h d hd
    exact incompatible e tr (I.words h hd.1 n hn hu)
  exact ⟨iff, (iff _).mpr plus_allowed, fun h => minus_excluded ((iff _).mp h)⟩

#print axioms main_of_sparse
end KPR

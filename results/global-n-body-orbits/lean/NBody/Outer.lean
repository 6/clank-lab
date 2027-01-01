import NBody.Volume
import NBody.Window

/-!
# Volume of the outer variables

There are `k` outer vectors of size up to `A` and one further vector, listed last, of size up
to `D`. Two bounds hold for every `D`: apply the angular momentum bound to all `k+1` vectors, or
apply it to the first `k` vectors only and use the full volume for the last one.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NBody

set_option synthInstance.maxSize 1024

open Set MeasureTheory Metric Module
open scoped ENNReal RealInnerProductSpace

/-- The paper's `E_k = ∑_{j=1}^k min(j,d)`. -/
def sumMin (d k : ℕ) : ℕ := ∑ j ∈ Finset.range k, min (j+1) d

lemma sumMin_mono (d : ℕ) {k l : ℕ} (h : k ≤ l) : sumMin d k ≤ sumMin d l :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

lemma prod_const_radii (d k : ℕ) (x : ℝ) :
    ∏ i : Fin k, x ^ min (i.val+1) d = x ^ sumMin d k := by
  rw [Finset.prod_pow_eq_pow_sum, sumMin, Finset.sum_range]

variable [Setting]

local notation "δ" => Setting.d

/-- The allowed outer states. -/
def outerSet (k : ℕ) (A V D H : ℝ) : Set (Fin (k+1) → Space × Space) :=
  {z | (∀ i : Fin k, ‖(z i.castSucc).1‖ ≤ A) ∧ ‖(z (Fin.last k)).1‖ ≤ D ∧
    (∀ i, ‖(z i).2‖ ≤ V) ∧
    ∀ u w : Space, ‖u‖ = 1 → ‖w‖ = 1 → |∑ i, wedge (z i).1 (z i).2 u w| ≤ H}

lemma isClosed_outerSet (k : ℕ) (A V D H : ℝ) : IsClosed (outerSet k A V D H) := by
  simp only [outerSet, wedge, ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const)
    (IsClosed.inter (isClosed_le (by fun_prop) continuous_const) (IsClosed.inter
      (isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const) ?_))
  exact isClosed_iInter fun u => isClosed_iInter fun w => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_le (by fun_prop) continuous_const

lemma outer_all {H : ℝ} (hH : 0 ≤ H) (k : ℕ) {A V D : ℝ} (hA : 0 < A) (hV : 0 < V) (hD : 0 < D) :
    volume (outerSet k A V D H) ≤ ENNReal.ofReal
      (spinConst H δ (k+1) * ((A*V) ^ sumMin δ k * (D*V) ^ min (k+1) δ)) := by
  let R : Fin (k+1) → ℝ := Fin.snoc (fun _ : Fin k => A) D
  have hR : ∀ i, 0 < R i := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp [R, hA, hD]
  have h := volume_spinSet_le hH δ (k+1) Space finrank_space R V (fun _ _ => 0) hR hV
  rw [Fin.prod_univ_castSucc] at h
  simp only [R, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last,
    prod_const_radii] at h
  refine (measure_mono ?_).trans h
  rintro z ⟨h₁,h₂,h₃,h₄⟩
  refine ⟨fun i => ⟨?_, h₃ i⟩, fun u w hu hw => by simpa using h₄ u w hu hw⟩
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simpa [R] using h₂
  · simpa [R] using h₁ i

lemma outer_fixed {H : ℝ} (hH : 0 ≤ H) (k : ℕ) {A V D : ℝ} (hA : 0 < A) (hV : 0 < V)
    (hD : 0 < D) :
    volume (outerSet k A V D H) ≤ ENNReal.ofReal
      (spinConst H δ k * ballVolume δ ^ 2 * ((A*V) ^ sumMin δ k * (D*V) ^ δ)) := by
  have hc := spinConst_nonneg hH δ k
  have hb := ballVolume_nonneg δ
  have h₁ := volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) => Space × Space) (Fin.last k)
  rw [← h₁.symm.measure_preimage_equiv, Measure.volume_eq_prod,
    Measure.prod_apply ((MeasurableEquiv.measurable _) (isClosed_outerSet k A V D H).measurableSet)]
  calc
    _ ≤ ∫⁻ x : Space × Space, (closedBall (0:Space) D ×ˢ closedBall (0:Space) V).indicator
        (fun _ => ENNReal.ofReal (spinConst H δ k * (A*V) ^ sumMin δ k)) x := by
      refine lintegral_mono fun x => ?_
      have hs (y : Fin k → Space × Space) (hy : y ∈ Prod.mk x ⁻¹'
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => Space × Space) (Fin.last k)).symm ⁻¹'
            outerSet k A V D H)) : (Fin.snoc y x : Fin (k+1) → Space × Space) ∈ outerSet k A V D H := by
        have h' : (Fin.insertNth (Fin.last k) x y : Fin (k + 1) → Space × Space) ∈
          outerSet k A V D H := hy
        simpa using h'
      by_cases hx : x ∈ closedBall (0:Space) D ×ˢ closedBall (0:Space) V
      swap
      · rw [indicator_of_notMem hx, nonpos_iff_eq_zero]
        convert measure_empty (μ := (volume : Measure (Fin k → Space × Space)))
        refine eq_empty_of_forall_notMem fun y hy => hx ?_
        obtain ⟨_,h₂,h₃,_⟩ := hs y hy
        have h₄ := h₃ (Fin.last k)
        simp only [Fin.snoc_last] at h₂ h₄
        exact ⟨by simpa using h₂, by simpa using h₄⟩
      rw [indicator_of_mem hx]
      have h := volume_spinSet_le hH δ k Space finrank_space (fun _ => A) V
        (fun u w => -wedge x.1 x.2 u w) (fun _ => hA) hV
      rw [prod_const_radii] at h
      refine (measure_mono fun y hy => ?_).trans h
      obtain ⟨h₁,_,h₃,h₄⟩ := hs y hy
      refine ⟨fun i => ⟨by simpa using h₁ i, by simpa using h₃ i.castSucc⟩, fun u w hu hw => ?_⟩
      have := h₄ u w hu hw
      rw [Fin.sum_univ_castSucc] at this
      simpa using this
    _ = _ := by
      rw [lintegral_indicator (measurableSet_closedBall.prod measurableSet_closedBall),
        setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod,
        volume_closed_ball finrank_space _ hD.le, volume_closed_ball finrank_space _ hV.le,
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring

/-- Both bounds for the outer variables, with one constant. -/
theorem outer_volume {H : ℝ} (hH : 0 ≤ H) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ {A V D : ℝ}, 0 < A → 0 < V → 0 < D → volume (outerSet k A V D H) ≤ ENNReal.ofReal
      (C * ((A*V) ^ sumMin δ k * min ((D*V) ^ δ) ((D*V) ^ min (k+1) δ))) := by
  have h₁ := spinConst_nonneg hH δ k
  have h₂ := spinConst_nonneg hH δ (k+1)
  have hb := ballVolume_nonneg δ
  refine ⟨spinConst H δ k * ballVolume δ ^ 2 + spinConst H δ (k+1), by positivity,
    fun {A V D} hA hV hD => ?_⟩
  rcases le_total ((D*V) ^ δ) ((D*V) ^ min (k+1) δ) with h | h
  · rw [min_eq_left h]
    refine (outer_fixed hH k hA hV hD).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    linarith
  · rw [min_eq_right h]
    refine (outer_all hH k hA hV hD).trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
    exact le_add_of_nonneg_left (by positivity)

end NBody

import BKP.DensityAux2

/-! Smooth points of the direction curve are dense.

Three centers `c₀, c₁, c₂` to the left of a subinterval `J` are used.  Off the countable sets of `planar_countable`, the three planar tangents at `s ∈ J` pin down the
limit points of `unitDir v s` on the unit sphere of `(v s)ᗮ` (`smooth_of_three`). -/

open Set Filter Topology

namespace BKP

theorem smooth_dense {l r : ℝ} {v : ℝ → V4} (hv : ContinuousOn v (Ioo l r))
    (h4 : FourIndep (Ioo l r) v) {p q : ℝ} (hlp : l ≤ p) (hpq : p < q) (hqr : q ≤ r) :
    ∃ s ∈ Ioo p q, ∃ k, SmoothAt v s k := by
  set δ := (q - p) / 6 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hin : ∀ x, p < x → x < q → x ∈ Ioo l r := fun x h1 h2 =>
    ⟨lt_of_le_of_lt hlp h1, lt_of_lt_of_le h2 hqr⟩
  have hc0 := hin (p + δ) (by linarith) (by linarith)
  have hc1 := hin (p + 2 * δ) (by linarith) (by linarith)
  have hc2 := hin (p + 3 * δ) (by linarith) (by linarith)
  have hc3 := hin (p + 4 * δ) (by linarith) (by linarith)
  have hJ : Ioo (p + 5 * δ) q ⊆ Ioo l r := fun x hx => hin x (by linarith [hx.1]) hx.2
  have hout : ∀ i : ℕ, i ≤ 4 → p + i * δ ∉ Ioo (p + 5 * δ) q := fun i hi hx => by
    have : (i : ℝ) ≤ 4 := by exact_mod_cast hi
    nlinarith [hx.1]
  have o0 := hout 1 (by norm_num); have o1 := hout 2 (by norm_num)
  have o2 := hout 3 (by norm_num)
  simp only [Nat.cast_one, one_mul, Nat.cast_ofNat] at o0 o1 o2
  obtain ⟨C0, hC0, H0⟩ := chart hv h4 hJ hc0 hc1 hc2 hc3 (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) o0 o1 o2
  obtain ⟨C1, hC1, H1⟩ := chart hv h4 hJ hc1 hc0 hc2 hc3 (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) o1 o0 o2
  obtain ⟨C2, hC2, H2⟩ := chart hv h4 hJ hc2 hc0 hc1 hc3 (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) (by linarith) o2 o0 o1
  obtain ⟨s, hsJ, hsC⟩ : (Ioo (p + 5 * δ) q \ (C0 ∪ C1 ∪ C2)).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
    have h0 := MeasureTheory.measure_mono_null h ((hC0.union hC1).union hC2 |>.measure_zero MeasureTheory.volume)
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at h0
    linarith
  simp only [mem_union, not_or] at hsC
  have hs := hJ hsJ
  obtain ⟨F0, hF0c, hF0n, hF0d, hF0t⟩ := H0 s hsJ
  obtain ⟨F1, hF1c, hF1n, hF1d, hF1t⟩ := H1 s hsJ
  obtain ⟨F2, hF2c, hF2n, hF2d, hF2t⟩ := H2 s hsJ
  obtain ⟨K0, hK0R, hK0L⟩ := hF0t hsC.1.1
  obtain ⟨K1, hK1R, hK1L⟩ := hF1t hsC.1.2
  obtain ⟨K2, hK2R, hK2L⟩ := hF2t hsC.2
  have hsne : ∀ x : ℝ, x ∉ Ioo (p + 5 * δ) q → x ≠ s := fun x hx h => hx (h ▸ hsJ)
  have hu : det4 (![v (p + δ), v (p + 2 * δ), v (p + 3 * δ)] 0)
      (![v (p + δ), v (p + 2 * δ), v (p + 3 * δ)] 1)
      (![v (p + δ), v (p + 2 * δ), v (p + 3 * δ)] 2) (v s) ≠ 0 :=
    h4 _ hc0 _ hc1 _ hc2 s hs (by linarith) (by linarith) (hsne _ o0) (by linarith) (hsne _ o1)
      (hsne _ o2)
  have hn : ∀ᶠ t in 𝓝[≠] s, unitDir v s t ⬝ᵥ unitDir v s t = 1 ∧ unitDir v s t ⬝ᵥ v s = 0 := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioo_mem_nhds hs.1 hs.2)]
      with t hts ht
    exact unitDir_mem (dens_v_ne_zero h4 hs) (dens_proj_ne_zero h4 hs ht hts)
  obtain ⟨k, hkR, hkL⟩ := smooth_of_three (dens_v_ne_zero h4 hs) hu (F := ![F0, F1, F2])
    (fun j => by fin_cases j <;> assumption) (fun j => by fin_cases j <;> assumption)
    (fun j => by fin_cases j <;> assumption) hn ![K0, K1, K2]
    (fun j => by fin_cases j <;> assumption) (fun j => by fin_cases j <;> assumption)
  exact ⟨s, ⟨by linarith [hsJ.1], hsJ.2⟩, k, hkR, hkL⟩


end BKP

import Flight.Crossings
import NBody.NewtonOccupation

/-!
# Charging every regular prefix on the entire dyadic tail

The measure here is the volume on positions and velocities used by
`NBody.newton_occupation`. A change to momenta in estimating the spatial
integral must account for the masses separately.
-/

noncomputable section
namespace SixSeven.Flight

open NBody Set MeasureTheory Filter
open scoped ENNReal Topology

variable [Setting] {ι : Type*} [Fintype ι] {m : ι → ℝ} {T : ℝ}

/-- Existence of one compact regular prefix suffices. No measurability
of the set of initial states admitting such a prefix is assumed. -/
def paid (m : ι → ℝ) (T : ℝ) (G : FullPhase ι → ℝ≥0∞) (c : ℝ≥0∞) :
    Set (FullPhase ι) :=
  {z | ∃ (τ : ℝ) (q u : ℝ → Config ι), τ ∈ Icc 0 T ∧ (q 0, u 0) = z ∧
    Regular m q u (Icc 0 τ) ∧ c ≤ ∫⁻ t in Icc 0 τ, G (q t, u t)}

def tailBad (m : ι → ℝ) (T : ℝ) (G : ℝ → FullPhase ι → ℝ≥0∞) (r : ℝ) :=
  exceptions (fun v => paid m T (G v) (ENNReal.ofReal (v ^ (r / 3))))

variable {G : ℝ → FullPhase ι → ℝ≥0∞} {r C p v τ : ℝ}

theorem tailBad_limit (hm : ∀ i, 0 < m i) (hT : 0 ≤ T) (hC : 0 ≤ C) (hr : r < 0)
    (hg : ∀ᶠ v in atTop, Measurable (G v))
    (hc : ∀ᶠ v in atTop, (∫⁻ z, G v z) ≤ ENNReal.ofReal (C * (Real.log v ^ p * v ^ r))) :
    Tendsto (fun v => volume (tailBad m T G r v)) atTop (𝓝 0) := by
  apply dyadic_occupation_limit (p := p) hr (mul_nonneg hT hC)
  filter_upwards [hg, hc] with v hv h
  have ho := newton_occupation (T := T) hm hv
    (s := paid m T (G v) (ENNReal.ofReal (v ^ (r / 3))))
    (c := ENNReal.ofReal (v ^ (r / 3))) (fun _ hz => hz)
  refine ho.trans ?_
  rw [mul_comm _ (ENNReal.ofReal T), mul_assoc T C, ENNReal.ofReal_mul hT]
  exact mul_le_mul_right h _

theorem prefix_lt {q u : ℝ → Config ι} (hτ : τ ∈ Icc 0 T)
    (hq : Regular m q u (Icc 0 τ)) (hz : (q 0, u 0) ∉ tailBad m T G r v) (j : ℕ) :
    (∫⁻ t in Icc 0 τ, G (scale v j) (q t, u t)) <
      ENNReal.ofReal (scale v j ^ (r / 3)) := by
  refine lt_of_not_ge fun h => hz ?_
  exact mem_iUnion.mpr ⟨j, τ, q, u, hτ, rfl, hq, h⟩

/-- Passing to the open right endpoint does not need an extension of the orbit. -/
theorem full_integral_le {q u : ℝ → Config ι} (hτ : τ ∈ Ioc 0 T)
    (hq : Regular m q u (Ico 0 τ)) (hz : (q 0, u 0) ∉ tailBad m T G r v)
    (hv : 0 < v) (hr : r < 0) (j : ℕ) :
    (∫⁻ t in Ico 0 τ, G (scale v j) (q t, u t)) ≤ ENNReal.ofReal (v ^ (r / 3)) := by
  obtain ⟨b, hb, hb', hlim⟩ := exists_seq_strictMono_tendsto' hτ.1
  have he : Ico 0 τ = ⋃ i, Icc 0 (b i) := by
    apply Subset.antisymm
    · intro x hx
      obtain ⟨i, hi⟩ := (hlim.eventually_const_lt hx.2).exists
      exact mem_iUnion.mpr ⟨i, hx.1, hi.le⟩
    · exact iUnion_subset fun i => Icc_subset_Ico_right (hb' i).2
  have hd : Monotone fun i => Icc 0 (b i) :=
    fun _ _ h => Icc_subset_Icc_right (hb.monotone h)
  rw [he, setLIntegral_iUnion_of_directed _ hd.directed_le]
  refine iSup_le fun i => ?_
  exact (prefix_lt ⟨(hb' i).1.le, (hb' i).2.le.trans hτ.2⟩
    (hq.mono (Icc_subset_Ico_right (hb' i).2)) hz j).le.trans
    (ENNReal.ofReal_le_ofReal (threshold_le hv hr j))

/-- At no dyadic scale can a whole fast outgoing crossing occur off the
exceptional set when the threshold is smaller than its fixed payment. -/
theorem no_fast_crossing {q u : ℝ → Config ι} {s l : ℝ}
    (hτ : τ ∈ Icc 0 T) (hl : 0 ≤ l)
    (hq : Regular m q u (Icc 0 τ)) (hz : (q 0, u 0) ∉ tailBad m T G r v)
    (hv : 0 < v) (hr : r < 0) (hC : 0 < C)
    (hsmall : v ^ (r / 3) ≤ 1 / (8 * C)) (j : ℕ) (hs : 0 < s)
    (ht : s ≤ C * scale v j * (τ - l))
    (hf : ∀ t ∈ Ioc l τ, ENNReal.ofReal (weight s (scale v j) (scale v j / 2)) ≤
      G (scale v j) (q t, u t)) : False := by
  have hV := scale_pos hv j
  have h := crossing_payment hs hV hV hC ht hf
  rw [div_self hV.ne', one_pow] at h
  have hsub : Ioc l τ ⊆ Icc 0 τ := Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hl)
  exact (prefix_lt hτ hq hz j).not_ge
    ((ENNReal.ofReal_le_ofReal ((threshold_le hv hr j).trans hsmall)).trans
      (h.trans (lintegral_mono_set hsub)))

end SixSeven.Flight

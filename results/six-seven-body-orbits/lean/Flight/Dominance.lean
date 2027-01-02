import Flight.Speeds
import Flight.Alternatives

/-! # A measurable charge above every outgoing crossing on an ending orbit -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set Filter MeasureTheory
open scoped ENNReal Classical
set_option synthInstance.maxSize 4096

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {H c C M T : ℝ}

lemma dominates (hα : α = 1) (hl : Low n Setting.d) (hH : 1 ≤ H)
    (hM : 0 < M) (hT : 0 ≤ T) (hc : 0 < c) (hC : 0 < C) :
    ∀ᶠ v in atTop, ∀ x ∈ Ending m M T, x ∉ BoundedEnding hm M T →
    ∀ (τ : ℝ) (q u : ℝ → Config (Fin n)), (q 0,u 0) = x → Regular m q u (Icc 0 τ) →
    ∀ t∈Icc 0 τ, ConservedBounds m H (q t) (u t) → outgoing hm c C v d (q t,u t) →
    ENNReal.ofReal (weight (s n v) v ‖d.p hm (u t)‖) ≤ byTriple d hm H c C v (q t,u t) := by
  have hl' : 0 < c/2 := by positivity
  have hu' : 0 < C+c := by positivity
  filter_upwards [eventual_base,up_const (C+c) hu'.le,alternatives d hm hα hM hT hc hC hl' hu',
    in_tube d hm hα hc hC hl' hu',allow (n:=n) (d.my hm).μ_pos hC,outgoing_cone d hm hα hc hC]
    with v b hconst halt htube ha hcone x hx hex τ q u h₀ hr t ht he ho
  obtain ⟨U,hmU,hlo,hhi⟩ := select_speed b hc hC ho.2.2.2.2.2.2.2.2.1 ho.2.2.2.2.2.2.2.2.2
  have hb := speedBin hl b U
  obtain ⟨hw,hs,hp⟩ := hcone (q t,u t) (hr.free t ht) ho
  have htu := htube _ _ (hr.free t ht) ho _ hlo hhi
  have htr := physical d hm hC (zero_le_one.trans hH) he ho hb (ha _ hb) htu
    (scatter_norm hα hw hs hp).2
  have hz : Zone d hm H C v (q t,u t) := by
    obtain ⟨h₁,h₂,h₃⟩ := ho.2.2.2.2.2.2.1
    exact ⟨he,hr.free t ht,ho.1,ho.2.2.2.1,ho.2.2.2.2.1,⟨h₁,fun i hi => (h₃ i hi).1⟩,
      ⟨h₂,fun i hi => (h₃ i hi).2⟩,ho.2.2.2.2.2.1⟩
  have hmem : (q t,u t) ∈ window d hm H c C v (exponent v U) :=
    ⟨⟨hz,ho⟩,⟨hs,hp,htu⟩,subset_toMeasurable volume _ (htr.covers
      (halt x hx hex τ q u h₀ hr t ht ho _ hb.lo hb.hi hlo hhi))⟩
  unfold byTriple
  refine le_trans ?_ (Finset.single_le_sum (f := fun U => chargeBin d hm H c C v
    (exponent v U) (q t,u t)) (fun _ _ => bot_le) hmU)
  rw [chargeBin,indicator_of_mem hmem]
  exact ENNReal.ofReal_le_ofReal (weight_mono (Real.rpow_pos_of_pos b.pos _) b.pos
    (norm_nonneg _) (hhi.trans (b.le (b.um hconst (b.up _)) hb.p' (by linarith))))

end SixSeven.Flight.Twin

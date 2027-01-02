import Flight.Slab

/-! # Uniformity of the launch construction over arbitrarily high dyadic bins -/

noncomputable section
namespace SixSeven.Flight
open NBody Filter Set

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {B c C T K H : ℝ}

def CanLaunch (K H T c C v V : ℝ) : Prop :=
  ∃ B Δ, SlabParams d hm B V (qScale n v/2) (K*v) H Δ c C T ∧
    d.lower hm * (B/V^2) < h n v ∧ takeoff d hm B/V^2 ≤ h n v ∧
    d.upper hm * (2*s n v) ≤ qScale n v/2/2

theorem uniform_slab (hB : FastThreshold d hm B) (hK : 1 ≤ K)
    (hc' : c ≤ hardCoeff d hm)
    (hC : spinCost d hm B ≤ C) (hC' : 3 ≤ C) (hC₁ : 2*K ≤ C)
    (hC₂ : K + T*(2*K) ≤ C) (H : ℝ) :
    ∀ᶠ v in atTop, ∀ V : ℝ, 8*v ≤ V → CanLaunch d hm K H T c C v V := by
  let D := 2*travelCost d hm
  have hD : 0 < D := mul_pos two_pos (travel_pos d hm)
  obtain ⟨A,hA⟩ := exists_gt (max (max 0 (4*B)) (max (d.lower hm*B) (takeoff d hm B)))
  obtain ⟨E,hE⟩ := exists_gt (max 0 (max (8*D*K) (16*D*(∑ i,m i))))
  simp only [max_lt_iff] at hA hE
  have hs : -a n < -gamma n := by unfold a gamma; split <;> norm_num
  have hslow := eventually_power (by norm_num : (0.40:ℝ) < 1) (2*c)
  obtain ⟨b,hb⟩ := eventually_atTop.mp hslow
  have hp := hard_pos d hm
  filter_upwards [ejection_scales n hE.1 hA.1.1, eventually_ge_atTop 1,
    eventually_ge_atTop (H/hardCoeff d hm),eventually_ge_atTop b,
    eventually_power hs 2,eventually_power hs (8*d.upper hm)] with v he hv hvH hvb hq hu V hV
  have hv' := zero_lt_one.trans_le hv
  have hle : v ≤ V := by linarith
  have hV₀ := hv'.trans_le hle
  have hq₀ : 0 < qScale n v := Real.rpow_pos_of_pos hv' _
  have hs₀ : 0 < s n V := Real.rpow_pos_of_pos hV₀ _
  have hu₀ := upper_pos hm d
  have hK₀ := zero_lt_one.trans_le hK
  have hC₀ : 0 < C := by linarith
  have hr : s n V ≤ qScale n v/2 := (s_antitone n hv' hle).trans (by
    change 2*s n v ≤ qScale n v at hq
    linarith)
  have hr' : d.upper hm * (2*s n v) ≤ qScale n v/2/2 := by
    change 8*d.upper hm*s n v ≤ qScale n v at hu
    linarith
  obtain ⟨h₁,h₂,h₃,h₄,h₅,-,-⟩ := he V hV
  have h₆ := div_lt_div_of_pos_right hA.2.1 (by positivity : 0 < V^2)
  rw [mul_div_assoc] at h₆
  have h₇ := (div_lt_div_of_pos_right hA.2.2 (by positivity : 0 < V^2)).le
  refine ⟨B,D*s n V/V,⟨⟨hB,hV₀,?_,?_,?_,by positivity,?_,?_,?_,h₆.le.trans h₃,h₇.trans h₃⟩,
    hv.trans hle,h₁.le,hr,hC,hc',?_,hC',?_,?_⟩,h₆.trans_le h₂,h₇.trans h₂,hr'⟩
  · exact (div_le_iff₀' hp).mp (hvH.trans (hle.trans (by nlinarith)))
  · have ha := (div_lt_div_of_pos_right hA.1.2 (by positivity : 0 < V^2)).le.trans (h₃.trans hr)
    rw [mul_div_assoc] at ha
    linarith [hq₀]
  · exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (s_antitone n hv' hle) two_pos.le) hu₀.le).trans hr'
  · have hlt := div_lt_div_of_pos_right (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right hE.2.1 hv') hs₀) hV₀
    have ha := hlt.trans_le h₄
    rw [← mul_div_assoc,div_mul_eq_mul_div]
    rw [div_lt_iff₀ hV₀] at ha ⊢
    linarith
  · have ha := ((div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hE.2.2 hs₀)
      (by positivity : 0 < V*qScale n v^2)).le.trans h₅).trans
      (le_mul_of_one_le_left hv'.le hK)
    convert ha using 1
    field_simp
    ring
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by
      unfold D
      linarith [travel_pos d hm]) hs₀) hV₀
  · have h := hb V (hvb.trans hle)
    rw [Real.rpow_one] at h
    unfold speedCut
    linarith
  · exact le_trans (by rw [←mul_assoc]; exact mul_le_mul_of_nonneg_right hC₁ hv'.le)
      (mul_le_mul_of_nonneg_left hle hC₀.le)
  · exact le_trans (by convert mul_le_mul_of_nonneg_right hC₂ hv'.le using 1; ring)
      (mul_le_mul_of_nonneg_left hle hC₀.le)

open scoped Topology

theorem all_slab (hK : 1 ≤ K) (H T : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ v in atTop, ∀ d : Triple n, ∀ V : ℝ, 8*v ≤ V →
      CanLaunch d hm K H T c C v V := by
  choose B hB using fun d : Triple n => threshold_exists d hm
  have hc : ∀ᶠ c in 𝓝[>] (0 : ℝ), ∀ d : Triple n, c ≤ hardCoeff d hm :=
    eventually_all.mpr fun d => eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (hard_pos d hm))
  obtain ⟨c,hc,hc'⟩ := (hc.and self_mem_nhdsWithin).exists
  have hC : ∀ᶠ C : ℝ in atTop, ∀ d : Triple n, spinCost d hm (B d) ≤ C :=
    eventually_all.mpr fun _ => eventually_ge_atTop _
  obtain ⟨C,hC,h₁,h₂,h₃⟩ := (hC.and ((eventually_ge_atTop 3).and
    ((eventually_ge_atTop (2*K)).and (eventually_ge_atTop (K + T*(2*K)))))).exists
  exact ⟨c,C,hc',by linarith,eventually_all.mpr fun d =>
    uniform_slab d hm (hB d) hK (hc d) (hC d) h₁ h₂ h₃ H⟩

end SixSeven.Flight

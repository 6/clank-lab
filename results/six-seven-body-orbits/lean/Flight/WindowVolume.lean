import Flight.Merged

/-! # Two phase volumes on the same outer shell -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter MeasureTheory
open scoped ENNReal
set_option synthInstance.maxSize 4096

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {H C v P U R r B : ℝ}
local notation "D" => Setting.d

def spinBox (C B : ℝ) := D*(D*C)+2*B

lemma cut_test (hv : 1 ≤ v) (hc : 0 ≤ C) (hb : 0 ≤ B) (hr : r ≤ 1)
    {z : FullPhase (Fin n)} (h : Zone d hm H C v z) (hs : ShellState d hm R H B r z)
    (hp : ‖d.p hm z.2‖ * Real.sqrt ‖d.y hm z.1‖ ≤ P) :
    CutTest d hm H B v r P (spinBox C B * v^eps n) z := by
  refine ⟨hs.energy,hs.positive,hs.binary.trans hr,hs.third,hs.px,hp,fun a c ha hc' => ?_⟩
  have hf := form_bound h.2.2.2.2.2.2.2 a c ha hc'
  rw [d.spin_form] at hf
  have hw := (unit_wedge (d.x z.1) (d.px hm z.2) a c ha hc').trans
    (mul_le_mul_of_nonneg_left hs.px (by positivity))
  obtain ⟨h₁,h₂⟩ := cut_spin (n := n) hv hs.positive
  have hx := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ (D:ℝ)*(D*C))
  have hy := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2*B)
  unfold spinBox
  rw [abs_le] at hf hw ⊢
  simp only [div_eq_mul_inv] at hx hy ⊢
  constructor <;> linarith only [hf,hw,hx,hy]

def LocalVolumes (H C : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ v in atTop, ∀ U : ℝ, 0 < U → U < 1 →
    ∀ S : Set (FullPhase (Fin n)), MeasurableSet S →
    (∀ z ∈ S, Zone d hm H C v z ∧ separation d hm z.1 ≤ U) →
    ((∀ z ∈ S, d.S hm z.1 ≤ h n v) →
      volume S ≤ ENNReal.ofReal (A * h n v^(D+1) * v^rows n * U^(n-3))) ∧
    (∀ P : ℝ, 0 ≤ P → (∀ z ∈ S, ‖d.p hm z.2‖ * Real.sqrt ‖d.y hm z.1‖ ≤ P) →
      volume S ≤ ENNReal.ofReal (A * U^(n-3) * P * (v^eps n)^(D-1) *
        Real.sqrt (s n v) * v^loss n))

theorem local_volumes (hα : α = 1) (hl : Low n D) (hw : WindowLaw d hm)
    (hH : 1 ≤ H) (hC : 1 ≤ C) : LocalVolumes d hm H C := by
  have hH' := zero_lt_one.trans_le hH
  have hc := zero_lt_one.trans_le hC
  let B := momentumCap d hm H
  have hb : 0 ≤ B := cap_nonneg d hm H
  let J := spinBox C B
  have hj : 0 ≤ J := by unfold J spinBox; positivity
  let F := d.upper hm
  have hf : 0 < F := upper_pos hm d
  obtain ⟨L,hl',ht⟩ := merged_cut d hm hα hH'.le hC
  have hL := zero_lt_one.trans_le hl'
  obtain ⟨c,hc₀,hi⟩ := inner_volume d hm hH'.le hb
  obtain ⟨b,hb₀,hm₀⟩ := cut_volume d hm hH'.le hb hl
  obtain ⟨a,ha,ho⟩ := hw (enlarged H C) (by unfold enlarged; positivity)
  let A := c * F^(D+1) * a * C^rows n
  let E := b * a * L^rows n * J^(D-1) * Real.sqrt (2*F)
  have hA : 0 ≤ A := by unfold A; positivity
  have hE : 0 ≤ E := by unfold E; positivity
  have hlt : -SixSeven.a n < -gamma n := by unfold SixSeven.a gamma; split <;> norm_num
  have hlt' : -2+eps n < -gamma n := by unfold eps gamma; split <;> norm_num
  refine ⟨max A E,by positivity,?_⟩
  filter_upwards [ht,eventual_separation hm,eventually_power hlt (4*F),
    eventually_power hlt' (2*F),eventually_ge_atTop 1] with v ht he hsr hhr hv U hu hu' S hs hz
  have hv' := zero_lt_one.trans_le hv
  have hq := qScale_le_one n hv
  have hhv : 0 < h n v := Real.rpow_pos_of_pos hv' _
  have hsv : 0 < s n v := Real.rpow_pos_of_pos hv' _
  change 4*F*s n v ≤ qScale n v at hsr
  change 2*F*h n v ≤ qScale n v at hhr
  have shell (z) (hmem : z ∈ S) {r : ℝ} (hr : F * d.S hm z.1 ≤ r) (hr' : r ≤ qScale n v/2) :
      ShellState d hm (C*v) H B r z := by
    obtain ⟨⟨hcons,hfree,hcl,hrad,hsep,hpos,hvel,_⟩,_⟩ := hz z hmem
    exact shell_of_closest d hm hα hH'.le hfree hcl hsep (half_separated d hm he hrad le_rfl)
      hpos hvel hcons.energy hr (by linarith) hr'
  constructor
  · intro hsmall
    refine (hi (R := C*v) (by positivity : 0 ≤ F*h n v) S hs (fun z hmem =>
      shell z hmem (mul_le_mul_of_nonneg_left (hsmall z hmem) hf.le) (by linarith))
      ((measure_mono ?_).trans (ho (C*v) U (by positivity) hu))).trans ?_
    · rintro z ⟨w,hmem,rfl⟩
      obtain ⟨hw,hsep⟩ := hz w hmem
      exact merged_window d hm hv hc.le hu' hw hsep (merged_cap d hm hw)
    apply ENNReal.ofReal_le_ofReal
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left A E) (by positivity)) (by positivity)) (by positivity))
    unfold A
    rw [mul_pow,mul_pow]
    exact le_of_eq (by ring)
  intro P hp hp'
  have hr : 2*F*s n v ≤ qScale n v/2 := by linarith
  refine (hm₀ hv (by positivity : 0 ≤ 2*F*s n v) hp (by positivity : 0 ≤ J*v^eps n)
    (by positivity : 0 ≤ a * L^rows n * U^(n-3)) S hs ?_ ?_).trans ?_
  · intro z hmem
    apply cut_test d hm hv hc.le hb (by linarith : 2*F*s n v ≤ 1) (hz z hmem).1
      (shell z hmem ?_ hr) (hp' _ hmem)
    linarith [mul_le_mul_of_nonneg_left (hz z hmem).1.2.2.2.1 hf.le]
  · intro x hx hx'
    refine (measure_mono ?_).trans ((ho (L*cut v ‖x‖) U
      (mul_pos hL (zero_lt_one.trans_le (cut_one hv hx hx'))) hu).trans_eq ?_)
    · rintro z ⟨w,hmem,he,rfl⟩
      obtain ⟨hw,hsep⟩ := hz w hmem
      apply merged_window d hm hv hc.le hu' hw hsep
      rw [← he]
      exact ht _ _ hw
    rw [mul_pow]; congr 1; ring
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (le_max_right A E) (by positivity)) hp) (by positivity)) (by positivity)) (by positivity))
  unfold E
  rw [Real.sqrt_mul (by positivity : 0 ≤ 2*F),mul_pow]
  exact le_of_eq (by ring)

end SixSeven.Flight

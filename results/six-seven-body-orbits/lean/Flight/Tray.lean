import Flight.WindowVolume

/-! # One volume estimate with unrestricted motion below the inner scale -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter MeasureTheory
open scoped ENNReal
set_option synthInstance.maxSize 4096

def offset (n : ℕ) : ℝ := if n = 6 then -0.345 else 0.62

lemma tray_powers {n d : ℕ} (hl : Low n d) {v : ℝ} (hv : 1 ≤ v) :
    h n v^(d+1)*v^rows n ≤ v^offset n ∧
    (v^eps n)^(d-1) * Real.sqrt (s n v) * v^loss n ≤ v^offset n := by
  have hv' := zero_lt_one.trans_le hv
  rw [h,s,← Real.rpow_mul_natCast hv'.le,← Real.rpow_natCast,← Real.rpow_add hv',
    ← Real.rpow_mul_natCast hv'.le,Real.sqrt_eq_rpow,← Real.rpow_mul hv'.le,
    ← Real.rpow_add hv',← Real.rpow_add hv']
  constructor <;> apply Real.rpow_le_rpow_of_exponent_le hv <;>
    rcases hl with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;> norm_num [offset,eps,a,loss,rows]

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {H C : ℝ}

def tray (H C v U P : ℝ) : Set (FullPhase (Fin n)) :=
  {z | Zone d hm H C v z ∧ separation d hm z.1 ≤ U ∧
    (d.S hm z.1 ≤ h n v ∨ ‖d.p hm z.2‖ * Real.sqrt ‖d.y hm z.1‖ ≤ P)}

lemma measurable_tray (H C v U P : ℝ) : MeasurableSet (tray d hm H C v U P) := by
  unfold tray
  simp only [ofPred_and,ofPred_or]
  apply (measurable_zone d hm H C v).inter
  apply (measurableSet_le ((continuous_separation d hm).measurable.comp measurable_fst)
    measurable_const).inter
  unfold Triple.S Triple.Ssq Triple.p Triple.y Triple.g Triple.x PairMass.center
  apply MeasurableSet.union <;> apply measurableSet_le <;> fun_prop

def TrayLaw (H C : ℝ) : Prop :=
  ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ v in atTop, ∀ U P : ℝ, 0 < U → U < 1 → 1 ≤ P →
    volume (tray d hm H C v U P) ≤ ENNReal.ofReal (A * U^(n-3) * v^offset n * P)

theorem tray_law (hl : Low n Setting.d) (hvol : LocalVolumes d hm H C) : TrayLaw d hm H C := by
  obtain ⟨A,ha,hv⟩ := hvol
  refine ⟨2*A,by positivity,?_⟩
  filter_upwards [hv,eventually_ge_atTop 1] with v hvol hv U P hu hu' hp
  have hv' := zero_lt_one.trans_le hv
  have hp' := zero_lt_one.trans_le hp
  let S := tray d hm H C v U P
  have hs : MeasurableSet S := measurable_tray d hm H C v U P
  let T := {z : FullPhase (Fin n) | d.S hm z.1 ≤ h n v}
  have ht : MeasurableSet T := by
    unfold T Triple.S Triple.Ssq Triple.y Triple.x Triple.g PairMass.center
    apply measurableSet_le <;> fun_prop
  have hi := (hvol U hu hu' (S ∩ T) (hs.inter ht)
    (fun z hz => ⟨hz.1.1,hz.1.2.1⟩)).1 (fun z hz => hz.2)
  have ho := (hvol U hu hu' (S \ T) (hs.diff ht)
    (fun z hz => ⟨hz.1.1,hz.1.2.1⟩)).2 P hp'.le (fun z hz => hz.1.2.2.resolve_left hz.2)
  obtain ⟨he,hf⟩ := tray_powers hl hv
  rw [← measure_inter_add_sdiff S ht]
  refine (add_le_add hi ho).trans ?_
  have hvh : 0 < h n v := Real.rpow_pos_of_pos hv' _
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have h₁ := mul_le_mul_of_nonneg_left (he.trans (le_mul_of_one_le_right (by positivity) hp))
    (by positivity : 0 ≤ A * U^(n-3))
  have h₂ := mul_le_mul_of_nonneg_left hf (by positivity : 0 ≤ A * U^(n-3)*P)
  linarith only [h₁,h₂]

end SixSeven.Flight

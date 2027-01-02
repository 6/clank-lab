import Flight.Rows
import Common.OOInterface

/-! # Using the two ordinary edge estimate in the dyadic cover -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Filter MeasureTheory Set
open scoped ENNReal
set_option synthInstance.maxSize 3072
variable [Setting] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} {B : ℝ}

theorem ordinary_of_joint (hm : ∀ l, 0 < m l) (hl : Low n Setting.d)
    (hc : Fintype.card ι = n-2) (hb : 0 < B)
    (ho : ∀ i j l, JointOEstimate m i j l B (n-4)) : OO n m B := by
  intro i j s hij his hjs
  obtain ⟨C,hC,h⟩ := ho i j s hm (by rcases hl with h|h <;> omega)
    (by rcases hl with h|h <;> omega) (by rcases hl with h|h <;> omega) hij his hjs hb
  have ht : Tendsto width atTop atTop := tendsto_rpow_atTop (by norm_num : (0:ℝ)<1.0001)
  filter_upwards [ht.eventually h,up_const C hC,eventual_base] with v hv hconst b U V R S
    _ _ _ _ hr hs hp
  have hlim : width v ^ (-60:ℝ) ≤ v^(-0.35:ℝ) := by
    unfold width
    rw [← Real.rpow_mul b.pos.le]
    exact b.le (b.up _) (b.down _) (by norm_num)
  have h₁ := hv R S (hlim.trans hr) (hlim.trans hs)
  have h₂ : Up v (R*S) 1.021 :=
    ⟨mul_nonneg ((Real.rpow_nonneg b.pos.le _).trans hr)
      ((Real.rpow_nonneg b.pos.le _).trans hs),hp⟩
  have h₃ : Up v (width v ^ (0.01:ℝ)) (1.0001*0.01) := by
    unfold width
    rw [←Real.rpow_mul b.pos.le]
    exact b.up _
  refine Fits.mono (Fits.by_cost h₁ (b.upper (b.um (b.um (b.um hconst h₃)
    (b.un (b.up 1.0001) _)) (b.un h₂ _)) ?_)) ?_
  · rcases hl with ⟨rfl,_⟩|⟨rfl,_⟩ <;> norm_num
  · rintro z ⟨hf,hj,hl⟩
    have hx := (le_max_left _ _).trans (show max ‖z.1‖ ‖z.2‖ ≤ width v from hf.cap)
    have hd (l : ι) : ‖z.1 l - z.1 i‖ ≤ 2*width v := by
      rw [two_mul]
      exact (norm_sub_le _ _).trans (add_le_add ((norm_le_pi_norm _ _).trans hx)
        ((norm_le_pi_norm _ _).trans hx))
    exact ⟨edge_of_frame hf (hd _) hj.2.2.2,edge_of_frame hf (hd _) hl.2.2.2⟩

end SixSeven.Flight.Twin

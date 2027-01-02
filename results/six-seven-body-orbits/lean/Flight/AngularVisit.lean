import Flight.Tray
import Common.MergedVolume

/-! # Summing over the finitely many possible short edges -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory
open scoped ENNReal
set_option synthInstance.maxSize 4096

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)

theorem window_law (hl : Low n Setting.d) : WindowLaw d hm := by
  classical
  intro H hH
  let E := {e : d.Merged × d.Merged // e.1 ≠ e.2}
  let k := n-4
  obtain ⟨hn,hd⟩ : 6 ≤ n ∧ k+1 ≤ Setting.d := by
    unfold k; unfold Low at hl; omega
  have hcard : Fintype.card d.Merged = k+2 := by have := d.card_merged; unfold k; omega
  have he := fun e : E => merged_volume (d.mass_pos hm) hcard hd e.property hH
  choose C hC h using he
  refine ⟨∑ e, C e,Finset.sum_nonneg (fun e _ => hC e),fun W U hw hu => ?_⟩
  let box (e : E) := {z : FullPhase d.Merged | ‖moment (d.mass hm) z.1‖ ≤ H ∧
    ‖moment (d.mass hm) z.2‖ ≤ H ∧
    (∀ a b : Space, ‖a‖ = 1 → ‖b‖ = 1 → |totalSpin (d.mass hm) z.1 z.2 a b| ≤ H) ∧
    ‖z‖ ≤ W ∧ ‖z.1 e.val.2 - z.1 e.val.1‖ ≤ U}
  refine (measure_mono (t := ⋃ e, box e) ?_).trans ((measure_iUnion_le _).trans ?_)
  · rintro z ⟨hq,hp,hs,hz,i,j,hij,hu⟩
    exact mem_iUnion.mpr ⟨⟨(i,j),hij⟩,hq,hp,hs,hz,hu⟩
  rw [tsum_fintype,Finset.sum_mul,Finset.sum_mul,ENNReal.ofReal_sum_of_nonneg
    (fun e _ => by have := hC e; positivity),rows,show n-3=k+1 by unfold k; omega]
  exact Finset.sum_le_sum fun e _ => h e W U hw hu.le

theorem angular_visit (hα : α = 1) (hl : Low n Setting.d) {H C : ℝ} (hH : 1 ≤ H) (hc : 1 ≤ C) :
    TrayLaw d hm H C :=
  tray_law d hm hl (local_volumes d hm hα hl (window_law d hm hl) hH hc)

end SixSeven.Flight

import Flight.Dominance
import Flight.LifetimeEstimate
import Flight.IsolationLaw
import Common.Bounded
import Common.Initial

/-! # Summing over closest triples, then over the dyadic tail -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter MeasureTheory Twin
open scoped ENNReal Classical
set_option synthInstance.maxSize 4096
variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {M T c C : ℝ}

theorem both_of_ordinary (hα : α = 1) (hl : Low n Setting.d) (hM : 0 < M) (hT : 0 ≤ T)
    (hc : 0 < c) (hC : 0 < C)
    (hoo : ∀ d : Triple n, ∀ B : ℝ, 0 < B → OO n (d.mass hm) B) :
    DepartureEstimate hm M T c C ∧ LifetimeEstimate hm M T c C := by
  obtain ⟨H,hH,h⟩ := uniform_bounds hα hm hM hT
  let : Fintype (Triple n) := Fintype.ofFinite _
  let G := fun v x => ∑ d : Triple n, byTriple d hm H c C v x
  refine both_of_majorant hm M T c C hT (K:=Fintype.card (Triple n))
    (r:=-0.018) (p:=0) (G:=G) (by positivity) (by norm_num) ?_ ?_
    (boundedEnding_null hm (by rcases hl with h|h <;> omega) hM hT) ?_
  · exact Eventually.of_forall fun _ => Finset.measurable_fun_sum _ fun d _ =>
      measurable_byTriple d hm
  · filter_upwards [eventually_all.mpr fun d => triple_price d hm hα hl hH hc hC
      (hoo d _ (frameBound_pos hH hC))] with v hv
    unfold G
    rw [lintegral_finsetSum _ (fun d _ => measurable_byTriple d hm)]
    refine (Finset.sum_le_sum (fun d _ => hv d)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Real.rpow_zero,one_mul,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  · filter_upwards [eventually_all.mpr fun d => dominates d hm hα hl hH hM hT hc hC]
      with v hv x hx hex τ q u hτ h₀ hr t ht d ho
    have he := h t q u ⟨ht.1,ht.2.trans hτ.2⟩ (h₀.symm ▸ hx.1)
      (hr.mono (Icc_subset_Icc_right ht.2))
    exact (hv d x hx hex τ q u h₀ hr t ht he ho).trans
      (Finset.single_le_sum (f:=fun w => byTriple w hm H c C v (q t,u t))
        (fun _ _ => bot_le) (Finset.mem_univ d))

theorem departures_of_ordinary (hα : α = 1) (hl : Low n Setting.d) (hM : 0 < M) (hT : 0 ≤ T)
    (hc : 0 < c) (hC : 0 < C)
    (hoo : ∀ d : Triple n, ∀ B : ℝ, 0 < B → OO n (d.mass hm) B) :
    DepartureEstimate hm M T c C :=
  (both_of_ordinary hm hα hl hM hT hc hC hoo).1

theorem visits_of_ordinary (hα : α = 1) (hl : Low n Setting.d) (hM : 0 < M) (hT : 0 ≤ T)
    (hoo : ∀ d : Triple n, ∀ B : ℝ, 0 < B → OO n (d.mass hm) B) :
    VisitsEstimate hm M T :=
  visits_of_departures hm hα hl hM hT fun _ _ hc hC =>
    departures_of_ordinary hm hα hl hM hT hc hC hoo

end SixSeven.Flight

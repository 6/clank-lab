import Flight.BinCost

/-! # Finite speed selection, clamped at the two endpoints -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set Filter MeasureTheory
open scoped ENNReal Classical
set_option synthInstance.maxSize 4096
variable [Setting] {n : ℕ} {H c C v p : ℝ}

def exponent (v U : ℝ) := max 0.40 (min 1 (Real.logb v (min v U)))

lemma speedBin (hl : Low n Setting.d) (h : Base v) (U : ℝ) :
    Bin n v (exponent v U) :=
  ⟨h,hl,le_max_left _ _,max_le (by norm_num) (min_le_left _ _)⟩

omit [Setting] in
lemma select_speed (h : Base v) (hc : 0 < c) (hC : 0 < C)
    (hp : c * speedCut v ≤ p) (hp' : p ≤ C*v) :
    ∃ U ∈ mesh v, c/2*v^(exponent v U) ≤ p ∧ p ≤ (C+c)*v^(exponent v U) := by
  have hv := h.pos
  have he : speedCut v ≤ min v (p/c) := le_min (h.le (h.up _) h.low (by norm_num))
    ((le_div_iff₀' hc).mpr hp)
  obtain ⟨U,hm,hl,hu⟩ := mesh_covers hv ((h.le (h.up (-60)) (h.down 0.40)
    (by norm_num)).trans he) ((min_le_left _ _).trans (h.le h.high (h.dn h.low 3) (by norm_num)))
  have hx := he.trans (le_min (min_le_left _ _) hu)
  have hx' : 0 < min v U := (Real.rpow_pos_of_pos hv _).trans_le hx
  have heq : v^(exponent v U) = min v U := by
    have hi := Real.rpow_logb hv h.large.ne' hx'
    have hu' : Real.logb v (min v U) ≤ 1 := (Real.rpow_le_rpow_left_iff h.large).mp
      (by rw [hi,Real.rpow_one];exact min_le_left _ _)
    have hl' : 0.40 ≤ Real.logb v (min v U) := (Real.rpow_le_rpow_left_iff h.large).mp
      (by rw [hi];exact hx)
    rwa [exponent,min_eq_right hu',max_eq_right hl']
  refine ⟨U,hm,?_⟩
  rw [heq]
  constructor
  · have hg := (lt_div_iff₀ hc).mp (hl.trans_le (min_le_right _ _))
    exact (mul_le_mul_of_nonneg_left (min_le_right v U) (by positivity : 0 ≤ c/2)).trans
      (by linarith)
  · rcases le_total v (p/c) with hh|hh
    · rw [min_eq_left hh] at hu
      rw [min_eq_left hu]
      exact hp'.trans (by nlinarith)
    rw [min_eq_right hh] at hu
    have hh' := (div_le_iff₀ hc).mp (le_min hh hu)
    linarith [mul_pos hC hx']

variable (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)

def byTriple (H c C v : ℝ) (x : FullPhase (Fin n)) :=
  ∑ U ∈ mesh v, chargeBin d hm H c C v (exponent v U) x

lemma measurable_byTriple : Measurable (byTriple d hm H c C v) :=
  Finset.measurable_fun_sum _ fun _ _ => measurable_charge d hm

lemma triple_price (hα : α = 1) (hl : Low n Setting.d) (hH : 1 ≤ H) (hc : 0 < c) (hC : 0 < C)
    (ho : OO n (d.mass hm) (frameBound H C)) :
    ∀ᶠ v in atTop, (∫⁻ x, byTriple d hm H c C v x) ≤ ENNReal.ofReal (v^(-0.018:ℝ)) := by
  filter_upwards [charge_price d hm hα hl hH hc hC ho,eventual_base,mesh_small] with v h b he
  unfold byTriple
  rw [lintegral_finsetSum _ (fun _ _ => measurable_charge d hm)]
  refine (Finset.sum_le_sum (fun U _ => h _ (speedBin hl b U))).trans ?_
  rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul he.1]
  exact ENNReal.ofReal_le_ofReal (b.le (b.um he (b.up _)) (b.down _) (by norm_num))

end SixSeven.Flight.Twin

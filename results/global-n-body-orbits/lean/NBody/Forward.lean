import NBody.Reduction

/-!
# Summation over the distances of the third body

For the scale `v` the shells are `D = 2^n ℓ(v) ≤ R v`. Their number grows like `log v`, while each
contributes a fixed negative power of `v`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace NBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ENNReal

variable [Setting]

local notation "δ" => Setting.d

variable {ι : Type} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i} {A B C M v : ℝ}

/-- The rate attached to a shell. -/
def rate (v D : ℝ) : ℝ := len v^2 / v^2 * D ^ (-(α+3)) * v

lemma rate_nonneg {v D : ℝ} (hv : 0 ≤ v) (hD : 0 ≤ D) : 0 ≤ rate v D := by
  have := Real.rpow_nonneg hD (-(α+3))
  unfold rate
  positivity

lemma rate_first (hv : 0 < v) : rate v (len v) = v / len v := by
  have hl := len_pos hv
  unfold rate
  rw [show -(α+3) = -α + (-3:ℝ) by ring, Real.rpow_add hl, len_rpow hv,
    show (-3:ℝ) = ((-3:ℤ):ℝ) by norm_num, Real.rpow_intCast, zpow_neg]
  have : len v ^ (3:ℤ) = len v ^ 3 := by norm_cast
  rw [this]
  field_simp

/-- One shell of the cost. -/
def shell (v : ℝ) (n : ℕ) : ℝ := 2^n * len v

lemma shell_pos (hv : 0 < v) (n : ℕ) : 0 < shell v n := by
  have := len_pos hv
  unfold shell
  positivity

lemma le_shell (hv : 0 < v) (n : ℕ) : len v ≤ shell v n :=
  le_mul_of_one_le_left (len_pos hv).le (one_le_pow₀ one_le_two)

/-- The total cost at the scale `v`. -/
def total (hm : ∀ i, 0 < m i) (K E F R v : ℝ) (J : ℕ) (z : FullPhase ι) : ℝ≥0∞ :=
  ∑ n ∈ (Finset.range J).filter fun n => shell v n ≤ R*v,
    ENNReal.ofReal (F * rate v (shell v n)) * cells hm K v (E * len v) (shell v n) z

lemma measurable_total (hm : ∀ i, 0 < m i) (K E F R v : ℝ) (J : ℕ) :
    Measurable (total hm K E F R v J) :=
  Finset.measurable_fun_sum _ fun _ _ => measurable_const.mul (measurable_cells hm _ _ _ _)

lemma shell_le_total {K E F R : ℝ} {J n : ℕ} (hn : n < J) (hR : shell v n ≤ R*v) (z : FullPhase ι) :
    ENNReal.ofReal (F * rate v (shell v n)) * cells hm K v (E * len v) (shell v n) z ≤
      total hm K E F R v J z :=
  Finset.single_le_sum (f := fun n => ENNReal.ofReal (F * rate v (shell v n)) *
    cells hm K v (E * len v) (shell v n) z) (fun _ _ => bot_le)
    (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hn, hR⟩)

/-- The largest of the three exponents of the paper. -/
def top (k : ℕ) : ℝ := max (e₁ k) (max (e₂ k) (e₃ k))

lemma top_mono {k l : ℕ} (h : k ≤ l) : top k ≤ top l :=
  max_le_max (e₁_mono h) (max_le_max (e₂_mono h) (e₃_mono h))

lemma total_integral (hm : ∀ i, 0 < m i) {K E F R : ℝ} (hK : 1 ≤ K) (hE : 0 < E) (hF : 0 ≤ F)
    (hR : 1 ≤ R) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (v : ℝ) (J : ℕ), 1 < v →
      ∫⁻ z, total hm K E F R v J z ≤
        ENNReal.ofReal (c * (J * v ^ top (Fintype.card ι - 3))) := by
  obtain ⟨C,hC,hC'⟩ := cells_integral hm hK
  let e : ℝ := (δ:ℝ) - α*(δ-2)/2
  let c := F * (C * E^e * (Fintype.card (Matching ι) * R^δ))
  refine ⟨c, by positivity, fun v J hv => ?_⟩
  have hv0 : 0 < v := by linarith
  have hl := len_pos hv0
  let p := v ^ top (Fintype.card ι - 3)
  have hp : 0 ≤ p := Real.rpow_nonneg hv0.le _
  have hterm : ∀ n ∈ (Finset.range J).filter fun n => shell v n ≤ R*v,
      ∫⁻ z, ENNReal.ofReal (F * rate v (shell v n)) *
        cells hm K v (E * len v) (shell v n) z ≤ ENNReal.ofReal (c * p) := by
    intro n hn
    have hnR := (Finset.mem_filter.mp hn).2
    have hD := shell_pos hv0 n
    have hr := rate_nonneg hv0.le hD.le
    have ho (μ : Matching ι) := μ.outerSize_nonneg hv0.le hD.le
    simp only [cells]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_finsetSum _ fun μ _ => μ.measurable_cell hm K v _ _]
    refine (mul_le_mul_right (Finset.sum_le_sum fun μ _ =>
      hC' μ v (E * len v) (shell v n) hv.le (by positivity) hD) _).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun μ _ => mul_nonneg hC
      (mul_nonneg (Real.rpow_nonneg (by positivity) _) (ho μ)), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have hμ (μ : Matching ι) : len v ^ e * μ.outerSize v (shell v n) * rate v (shell v n) ≤
        R^δ * p := by
      refine (cost_le_range μ.rest hv hR (le_shell hv0 n) hnR).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_le hv.le (top_mono (Nat.sub_le _ _))
    have hsum := Finset.sum_le_card_nsmul Finset.univ _ _ fun μ _ => hμ μ
    rw [nsmul_eq_mul, Finset.card_univ] at hsum
    calc
      _ = F * (C * E^e * ∑ μ : Matching ι,
          len v ^ e * μ.outerSize v (shell v n) * rate v (shell v n)) := by
        simp only [Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Real.mul_rpow hE.le hl.le]
        ring
      _ ≤ F * (C * E^e * (Fintype.card (Matching ι) * (R^δ * p))) := by gcongr
      _ = _ := by simp only [c]; ring
  unfold total
  rw [lintegral_finsetSum (f := fun n z => ENNReal.ofReal (F * rate v (shell v n)) *
    cells hm K v (E * len v) (shell v n) z) _
      fun n _ => measurable_const.mul (measurable_cells hm _ _ _ _)]
  refine (Finset.sum_le_card_nsmul _ _ _ hterm).trans ?_
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcard : (((Finset.range J).filter fun n => shell v n ≤ R*v).card : ℝ) ≤ J := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range J)
  calc
    _ ≤ (J:ℝ) * (c * p) := by gcongr
    _ = _ := by ring

/-- Every distance between `ℓ(v)` and `R v` lies in one of the shells. -/
lemma exists_shell {y R : ℝ} (hv : 0 < v) (h₁ : len v ≤ y) (h₂ : y ≤ R*v) {J : ℕ}
    (hJ : R*v < 2^J * len v) :
    ∃ n < J, shell v n ≤ R*v ∧ shell v n ≤ y ∧ y ≤ 2 * shell v n := by
  have hl := len_pos hv
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ((one_le_div hl).mpr h₁) one_lt_two
  rw [le_div_iff₀ hl] at hn
  rw [div_lt_iff₀ hl, pow_succ] at hn'
  refine ⟨n, ?_, hn.trans h₂, hn, by unfold shell; linarith⟩
  have h := lt_of_mul_lt_mul_right ((hn.trans h₂).trans_lt hJ) hl.le
  exact (pow_lt_pow_iff_right₀ one_lt_two).mp h

end NBody

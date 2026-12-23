import Mass

/-! The value of the algorithm and the upper bound. -/

open MeasureTheory Set
namespace IntervalScheduling
noncomputable section
open Classical

variable {a l : ℝ} {r w : ℕ → ℝ}

/-- For a fixed random number, the two held jobs of a pair of slots against a schedule. -/
theorem pointwise (ha : 0 < a) (ha1 : a < 1) (hl : 0 < l) (hw : ∀ i, 0 ≤ w i) {n s : ℕ}
    (O : Ordered r n) {x y : ℝ} (hx0 : 0 ≤ x)
    (hx : x = 0 ∨ ∃ k < n, slot r k = s + 1 ∧ w k = x ∧
      (y = 0 ∨ ∃ i < n, slot r i = s ∧ w i = y ∧ r i + 1 ≤ r k)) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    high r w n s * (1 - a*p^2) -
        {p | p * high r w n s ≤ l * high r w n (s+1)}.indicator (fun _ => high r w n s) p + x -
        {p | l * x < p * high r w n s ∧ y < high r w n s * (1 - a*p^2)}.indicator (fun _ => x) p ≤
      ∑ i ∈ (Finset.range n).filter (fun i => slot r i = s),
          (firstSet a l r w n i).indicator (fun _ => w i) p +
        ∑ k ∈ (Finset.range n).filter (fun k => slot r k = s + 1),
          (secondSet a l r w n k).indicator (fun _ => w k) p := by
  set B := high r w n s with hB
  set C := high r w n (s+1)
  have B0 : 0 ≤ B := high_nonneg n s
  have p2 : p^2 ≤ 1 := by nlinarith [hp.1, hp.2]
  have hT : B * (1 - a*p^2) ≤ B := by nlinarith [mul_nonneg B0 (mul_nonneg ha.le (sq_nonneg p))]
  have ap : 0 < 1 - a*p^2 := by nlinarith
  have F0 : ∀ i, 0 ≤ (firstSet a l r w n i).indicator (fun _ => w i) p :=
    fun i => indicator_nonneg (fun _ _ => hw i) p
  have G0 : ∀ i, 0 ≤ (secondSet a l r w n i).indicator (fun _ => w i) p :=
    fun i => indicator_nonneg (fun _ _ => hw i) p
  have first : B * (1 - a*p^2) - {p | p * B ≤ l * C}.indicator (fun _ => B) p ≤
      ∑ i ∈ (Finset.range n).filter (fun i => slot r i = s),
        (firstSet a l r w n i).indicator (fun _ => w i) p := by
    by_cases c : p * B ≤ l * C
    · rw [indicator_of_mem (by exact c)]
      linarith [Finset.sum_nonneg fun i (_ : i ∈ (Finset.range n).filter (fun i => slot r i = s)) => F0 i]
    · rw [indicator_of_notMem (by exact c), sub_zero]
      push Not at c
      have C0 : 0 ≤ l * C := mul_nonneg hl.le (high_nonneg _ _)
      have Bp : 0 < B := by
        rcases B0.eq_or_lt with h | h
        · rw [← h, mul_zero] at c; linarith
        · exact h
      obtain ⟨i, hi, hs, h1, h2⟩ := crossing (mul_pos Bp ap) hT
      have hi' : p ∈ firstSet a l r w n i := by
        refine ⟨by rw [hs]; exact h1, by rw [hs]; exact h2, ?_⟩
        rw [hs]
        refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hl.le) c
        exact top_le_top fun k hk h => ⟨hk, by rw [h.1, hs]⟩
      calc _ ≤ w i := h2
        _ = (firstSet a l r w n i).indicator (fun _ => w i) p := (indicator_of_mem hi' fun _ => w i).symm
        _ ≤ _ := Finset.single_le_sum (fun j _ => F0 j) (by simp [hi, hs])
  have second : x - {p | l * x < p * B ∧ y < B * (1 - a*p^2)}.indicator (fun _ => x) p ≤
      ∑ k ∈ (Finset.range n).filter (fun k => slot r k = s + 1),
        (secondSet a l r w n k).indicator (fun _ => w k) p := by
    have S0 := Finset.sum_nonneg fun i
      (_ : i ∈ (Finset.range n).filter (fun k => slot r k = s + 1)) => G0 i
    have I0 : 0 ≤ {p | l * x < p * B ∧ y < B * (1 - a*p^2)}.indicator (fun _ => x) p :=
      indicator_nonneg (fun _ _ => hx0) p
    rcases hx with rfl | ⟨k, hk, hs, rfl, hy⟩
    · linarith
    by_cases b : Busy a l r w p k
    · obtain ⟨i, hik, hsi, hi, live⟩ := b
      have hsi' : slot r i = s := by omega
      have Ok : Ordered r (k+1) := ⟨O.nonneg, fun i j h hj => O.mono i j h (by omega)⟩
      have e : high r w (k+1) s = B := by
        rw [hB, high_eq O hk (by omega), high_eq Ok (Nat.lt_succ_self k) (by omega)]
      obtain ⟨h1, h2, h3⟩ := hi
      rw [hsi', e] at h1 h2 h3
      have mem : p ∈ {p | l * w k < p * B ∧ y < B * (1 - a*p^2)} := by
        constructor
        · refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hl.le) h3
          exact le_top (by omega) ⟨hsi.symm, live⟩
        · rcases hy with rfl | ⟨j, hj, hsj, rfl, hd⟩
          · exact lt_of_le_of_lt (high_nonneg _ _) h1
          · refine lt_of_le_of_lt (le_top (?_ : j < i) hsj) h1
            by_contra! hc
            linarith [O.mono i j hc hj]
      rw [indicator_of_mem mem]; linarith
    · obtain ⟨i, hi, hsi, hb, hwi⟩ := exists_best (r := r) (w := w)
        (on := fun k => ¬ Busy a l r w p k) hk b
      have hi' : p ∈ secondSet a l r w n i := hb
      calc _ ≤ w i := by linarith
        _ = (secondSet a l r w n i).indicator (fun _ => w i) p := (indicator_of_mem hi' fun _ => w i).symm
        _ ≤ _ := Finset.single_le_sum (fun j _ => G0 j) (by simp [hi, hsi, hs])
  linarith

theorem integral_sq : ∫ p, p^2 ∂coin = 1/3 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  norm_num

/-- The chance to give up the first job costs at most `l C`. -/
theorem switch_loss (hl : 0 < l) {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) :
    B * coin.real {p | p * B ≤ l * C} ≤ l * C := by
  rcases hB.eq_or_lt with rfl | h
  · rw [zero_mul]; positivity
  have : coin.real {p | p * B ≤ l * C} ≤ l * C / B := by
    have ms : MeasurableSet {p : ℝ | p * B ≤ l * C} := measurableSet_le (by fun_prop) (by fun_prop)
    rw [measureReal_def, Measure.restrict_apply ms]
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    refine (measure_mono (t := Icc 0 (l*C/B)) ?_).trans (by rw [Real.volume_Icc, sub_zero])
    rintro p ⟨h1, h2, -⟩
    exact ⟨h2, (le_div_iff₀ h).2 h1⟩
  calc _ ≤ B * (l * C / B) := mul_le_mul_of_nonneg_left this hB
    _ = l * C := by field_simp

/-- The chance to keep the first job against `x` costs at most `(B-y)/(4al)`. -/
theorem keep_loss (ha : 0 < a) (hl : 0 < l) {B x y : ℝ} (hB : 0 ≤ B) (hx : 0 ≤ x) (hy : y ≤ B) :
    x * coin.real {p | l * x < p * B ∧ y < B * (1 - a*p^2)} ≤ (B - y) / (4*a*l) := by
  have R0 : 0 ≤ (B - y) / (4*a*l) := div_nonneg (by linarith) (by positivity)
  rcases hB.eq_or_lt with rfl | h
  · have : {p : ℝ | l * x < p * 0 ∧ y < 0 * (1 - a*p^2)} = ∅ := by
      ext p; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨h, -⟩; nlinarith [mul_nonneg hl.le hx]
    rw [this]; simpa using R0
  set q := √((1 - y/B)/a)
  have yB : y/B ≤ 1 := (div_le_one h).2 hy
  have q2 : q^2 = (1 - y/B)/a := Real.sq_sqrt (div_nonneg (by linarith) ha.le)
  have m : coin.real {p | l * x < p * B ∧ y < B * (1 - a*p^2)} ≤ max (q - l*x/B) 0 := by
    have h1 : MeasurableSet {p : ℝ | l * x < p * B} := measurableSet_lt (by fun_prop) (by fun_prop)
    have h2 : MeasurableSet {p : ℝ | y < B * (1 - a*p^2)} :=
      measurableSet_lt (by fun_prop) (by fun_prop)
    have h3 : MeasurableSet {p : ℝ | l * x < p * B ∧ y < B * (1 - a*p^2)} := h1.inter h2
    rw [measureReal_def, Measure.restrict_apply h3]
    refine ENNReal.toReal_le_of_le_ofReal (le_max_right _ _) ?_
    refine (measure_mono (t := Icc (l*x/B) q) ?_).trans (by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_le_ofReal (le_max_left _ _))
    rintro p ⟨⟨h1, h2⟩, h3, -⟩
    refine ⟨(div_le_iff₀ h).2 h1.le, Real.le_sqrt_of_sq_le ?_⟩
    rw [le_div_iff₀ ha, le_sub_comm, div_le_iff₀ h]; nlinarith
  refine (mul_le_mul_of_nonneg_left m hx).trans ?_
  rcases le_total (q - l*x/B) 0 with c | c
  · rw [max_eq_right c, mul_zero]; exact R0
  · rw [max_eq_left c]
    have e : (B - y)/(4*a*l) = q^2 * B/(4*l) := by rw [q2]; field_simp
    rw [e, le_div_iff₀ (by positivity)]
    have : x * (q - l*x/B) * (4*l) = q^2 * B - (q*B - 2*l*x)^2/B := by field_simp; ring
    rw [this]
    linarith [div_nonneg (sq_nonneg (q*B - 2*l*x)) h.le]

theorem integral_ind {S : Set ℝ} (h : MeasurableSet S) (c : ℝ) :
    ∫ p, S.indicator (fun _ => c) p ∂coin = c * coin.real S := by
  rw [integral_indicator_const _ h, smul_eq_mul, mul_comm]

theorem integrable_ind {S : Set ℝ} (h : MeasurableSet S) (c : ℝ) :
    Integrable (S.indicator fun _ => c) coin := (integrable_const c).indicator h

/-- One pair of slots. -/
theorem pair_value (ha : 0 < a) (ha1 : a < 1) (hl : 0 < l) (hw : ∀ i, 0 ≤ w i) {n s : ℕ}
    (O : Ordered r n) {x y : ℝ} (hx0 : 0 ≤ x) (hy : y ≤ high r w n s)
    (hx : x = 0 ∨ ∃ k < n, slot r k = s + 1 ∧ w k = x ∧
      (y = 0 ∨ ∃ i < n, slot r i = s ∧ w i = y ∧ r i + 1 ≤ r k)) :
    (1 - a/3) * high r w n s - l * high r w n (s+1) + x - (high r w n s - y)/(4*a*l) ≤
      ∑ i ∈ (Finset.range n).filter (fun i => slot r i = s),
          w i * coin.real (firstSet a l r w n i) +
        ∑ k ∈ (Finset.range n).filter (fun k => slot r k = s + 1),
          w k * coin.real (secondSet a l r w n k) := by
  set B := high r w n s
  set C := high r w n (s+1)
  have m1 : MeasurableSet {p : ℝ | p * B ≤ l * C} := measurableSet_le (by fun_prop) (by fun_prop)
  have m2 : MeasurableSet {p : ℝ | l * x < p * B ∧ y < B * (1 - a*p^2)} := by
    have h1 : MeasurableSet {p : ℝ | l * x < p * B} := measurableSet_lt (by fun_prop) (by fun_prop)
    have h2 : MeasurableSet {p : ℝ | y < B * (1 - a*p^2)} :=
      measurableSet_lt (by fun_prop) (by fun_prop)
    exact h1.inter h2
  have iT : Integrable (fun p : ℝ => B * (1 - a*p^2)) coin :=
    (by fun_prop : Continuous fun p : ℝ => B * (1 - a*p^2)).integrableOn_Icc
  have i2 : Integrable (fun p : ℝ => p^2) coin :=
    (by fun_prop : Continuous fun p : ℝ => p^2).integrableOn_Icc
  have vT : ∫ p, B * (1 - a*p^2) ∂coin = B * (1 - a/3) := by
    rw [integral_const_mul, integral_sub (integrable_const _) (i2.const_mul a),
      integral_const_mul, integral_sq]
    rw [integral_const, probReal_univ, smul_eq_mul]; ring
  have j1 := integrable_ind m1 B
  have j2 := integrable_ind m2 x
  have k1 : ∀ i ∈ (Finset.range n).filter (fun i => slot r i = s),
      Integrable ((firstSet a l r w n i).indicator fun _ => w i) coin :=
    fun i _ => integrable_ind (measurable_first n i) _
  have k2 : ∀ i ∈ (Finset.range n).filter (fun i => slot r i = s + 1),
      Integrable ((secondSet a l r w n i).indicator fun _ => w i) coin :=
    fun i _ => integrable_ind (measurable_second n i) _
  have key := integral_mono_ae (((iT.sub j1).add (integrable_const x)).sub j2)
    ((integrable_finsetSum _ k1).add (integrable_finsetSum _ k2)) (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with p hp
      simpa only [Pi.add_apply, Pi.sub_apply, Finset.sum_apply] using
        pointwise ha ha1 hl hw O hx0 hx hp)
  rw [integral_sub' ((iT.sub j1).add (integrable_const x)) j2,
    integral_add' (iT.sub j1) (integrable_const x), integral_sub' iT j1, vT,
    integral_ind m1, integral_ind m2,
    integral_add' (integrable_finsetSum _ k1) (integrable_finsetSum _ k2)] at key
  simp only [integral_finsetSum _ k1, integral_finsetSum _ k2, integral_ind (measurable_first _ _),
    integral_ind (measurable_second _ _), integral_const, probReal_univ, one_smul] at key
  have l1 := switch_loss hl (high_nonneg (r := r) (w := w) n s)
    (high_nonneg (r := r) (w := w) n (s+1))
  have l2 := keep_loss ha hl (high_nonneg (r := r) (w := w) n s) hx0 hy
  linarith

end
end IntervalScheduling

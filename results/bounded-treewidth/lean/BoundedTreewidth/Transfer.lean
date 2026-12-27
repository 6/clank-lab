import Mathlib

/-!
# From all graphs to connected graphs: the analytic part

If `g n` counts multisets of objects and `c n` the objects, then `n * g n = ∑ s k * g (n - k)` with
`s k = ∑_{d ∣ k} d * c d`. We show that `g n ~ K n ^ (-5/2) γ ^ n` implies the same for `c n`, with
the constant `K / ∑ g n γ ^ (-n)`. The proof inverts the series `∑ g n x ^ n` and bounds the
coefficients of the inverse by `g n`.
-/

namespace BTW

open Filter Topology PowerSeries

/-- `∑_{d ∣ k} d * c d`. -/
def sdiv (c : ℕ → ℕ) (k : ℕ) : ℕ := ∑ d ∈ k.divisors, d * c d

private theorem coeff_D (f : PowerSeries ℝ) (n : ℕ) :
    coeff n (X * d⁄dX f) = n * coeff n f := by
  rcases n with _ | n
  · simp
  · rw [coeff_succ_X_mul, coeff_derivative]
    push_cast; ring

/-- The convolution of a sequence `b k ~ K k ^ (-3/2)` with a sequence `e` of order `k ^ (-5/2)`. -/
theorem conv_limit {b e : ℕ → ℝ} {K M : ℝ} (hb0 : ∀ n, 0 ≤ b n)
    (hb : Tendsto (fun n : ℕ => b n * (n : ℝ) ^ (3 / 2 : ℝ)) atTop (𝓝 K))
    (hbM : ∀ n : ℕ, b n * (n : ℝ) ^ (3 / 2 : ℝ) ≤ M)
    (heM : ∀ n : ℕ, |e n| * (n : ℝ) ^ (5 / 2 : ℝ) ≤ M) (hbs : Summable b)
    (hes : Summable fun n => |e n|) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) *
      ∑ j ∈ Finset.range (n + 1), e j * b (n - j)) atTop (𝓝 (K * ∑' j, e j)) := by
  have hM : 0 ≤ M := (mul_nonneg (hb0 0) (by positivity)).trans (hbM 0)
  let F : ℕ → ℕ → ℝ := fun n j => if 2 * j ≤ n then e j * ((n : ℝ) ^ (3 / 2 : ℝ) * b (n - j)) else 0
  let R : ℕ → ℝ := fun n => (n : ℝ) ^ (3 / 2 : ℝ) *
    ∑ j ∈ (Finset.range (n + 1)).filter fun j => ¬ 2 * j ≤ n, e j * b (n - j)
  have hsplit : ∀ n : ℕ, (n : ℝ) ^ (3 / 2 : ℝ) * ∑ j ∈ Finset.range (n + 1), e j * b (n - j) =
      ∑' j, F n j + R n := by
    intro n
    rw [tsum_eq_sum (s := (Finset.range (n + 1)).filter fun j => 2 * j ≤ n) (fun j hj => by
      simp only [F]
      rw [ite_eq_right]
      intro h
      exact hj (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), h⟩)),
      ← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun j => 2 * j ≤ n), mul_add]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp only [F, ite_eq_left (Finset.mem_filter.1 hj).2]
    ring
  have h1 : Tendsto (fun n => ∑' j, F n j) atTop (𝓝 (∑' j, e j * K)) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun j => |e j| * (2 ^ (3 / 2 : ℝ) * M))
      (hes.mul_right _) (fun j => ?_) (Eventually.of_forall fun n j => ?_)
    · have h2 : Tendsto (fun n : ℕ => (b (n - j) * ((n - j : ℕ) : ℝ) ^ (3 / 2 : ℝ)) *
          ((n : ℝ) / ((n - j : ℕ) : ℝ)) ^ (3 / 2 : ℝ)) atTop (𝓝 (K * 1 ^ (3 / 2 : ℝ))) := by
        refine (hb.comp (tendsto_sub_atTop_nat j)).mul (Tendsto.rpow_const ?_ (.inr (by norm_num)))
        have h3 : Tendsto (fun n : ℕ => 1 + (j : ℝ) / ((n - j : ℕ) : ℝ)) atTop (𝓝 (1 + 0)) :=
          tendsto_const_nhds.add ((tendsto_const_div_atTop_nhds_zero_nat (j : ℝ)).comp
            (tendsto_sub_atTop_nat j))
        rw [add_zero] at h3
        refine h3.congr' ?_
        filter_upwards [eventually_gt_atTop j] with n hn
        have h4 : (0 : ℝ) < ((n - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hn
        have h5 : ((n - j : ℕ) : ℝ) = n - j := Nat.cast_sub hn.le
        field_simp
        rw [h5]; ring
      rw [Real.one_rpow, mul_one] at h2
      refine (h2.const_mul (e j)).congr' ?_
      filter_upwards [eventually_ge_atTop (2 * j + 1)] with n hn
      have h4 : (0 : ℝ) < ((n - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt (by omega)
      simp only [F]
      rw [ite_eq_left (by omega), Real.div_rpow (by positivity) h4.le]
      have h6 : ((n - j : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos h4 _).ne'
      field_simp
    · simp only [F]
      split_ifs with h
      · rw [Real.norm_eq_abs, abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_of_nonneg (mul_nonneg (by positivity) (hb0 _))]
        have h2 : (n : ℝ) ≤ 2 * ((n - j : ℕ) : ℝ) := by
          have : n ≤ 2 * (n - j) := by omega
          exact_mod_cast this
        calc (n : ℝ) ^ (3 / 2 : ℝ) * b (n - j)
            ≤ (2 * ((n - j : ℕ) : ℝ)) ^ (3 / 2 : ℝ) * b (n - j) :=
              mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by positivity) h2 (by norm_num)) (hb0 _)
          _ = 2 ^ (3 / 2 : ℝ) * (b (n - j) * ((n - j : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
              rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_left (hbM _) (by positivity)
      · rw [norm_zero]; positivity
  have h2 : Tendsto R atTop (𝓝 0) := by
    have h3 : Tendsto (fun n : ℕ => (2 ^ (5 / 2 : ℝ) * M * ∑' j, b j) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    refine squeeze_zero_norm' ?_ h3
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h4 : ∀ j ∈ (Finset.range (n + 1)).filter fun j => ¬ 2 * j ≤ n,
        |e j * b (n - j)| ≤ (2 ^ (5 / 2 : ℝ) * M / (n : ℝ) ^ (5 / 2 : ℝ)) * b (n - j) := by
      intro j hj
      rw [abs_mul, abs_of_nonneg (hb0 _)]
      refine mul_le_mul_of_nonneg_right ?_ (hb0 _)
      rw [le_div_iff₀ (Real.rpow_pos_of_pos hn' _)]
      have h5 : (n : ℝ) ≤ 2 * j := by
        have : n ≤ 2 * j := by have := (Finset.mem_filter.1 hj).2; omega
        exact_mod_cast this
      calc |e j| * (n : ℝ) ^ (5 / 2 : ℝ) ≤ |e j| * (2 * (j : ℝ)) ^ (5 / 2 : ℝ) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hn'.le h5 (by norm_num)) (abs_nonneg _)
        _ = 2 ^ (5 / 2 : ℝ) * (|e j| * (j : ℝ) ^ (5 / 2 : ℝ)) := by
            rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (heM _) (by positivity)
    have h6 : ∑ j ∈ (Finset.range (n + 1)).filter fun j => ¬ 2 * j ≤ n, b (n - j) ≤ ∑' j, b j := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ => hb0 _).trans ?_
      have h8 := Finset.sum_range_reflect b (n + 1)
      simp only [Nat.add_sub_cancel] at h8
      rw [h8]
      exact hbs.sum_le_tsum _ fun _ _ => hb0 _
    have h7 : (n : ℝ) ^ (5 / 2 : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) * n := by
      rw [← Real.rpow_add_one hn'.ne']; norm_num
    simp only [R, Real.norm_eq_abs]
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hn'.le _)]
    calc (n : ℝ) ^ (3 / 2 : ℝ) * |∑ j ∈ (Finset.range (n + 1)).filter fun j => ¬ 2 * j ≤ n,
            e j * b (n - j)|
        ≤ (n : ℝ) ^ (3 / 2 : ℝ) * ((2 ^ (5 / 2 : ℝ) * M / (n : ℝ) ^ (5 / 2 : ℝ)) * ∑' j, b j) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hn'.le _)
          refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum h4).trans ?_)
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left h6 (by positivity)
      _ = _ := by
          rw [h7]
          have : (n : ℝ) ^ (3 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn' _).ne'
          field_simp
  have := h1.add h2
  rw [tsum_mul_right, add_zero, mul_comm] at this
  exact this.congr fun n => (hsplit n).symm

theorem transfer {c g : ℕ → ℕ} (h0 : g 0 = 1) (hle : ∀ n, c n ≤ g n)
    (hid : ∀ n, n * g n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, sdiv c p.1 * g p.2)
    {K γ : ℝ} (hK : 0 < K) (hγ : 1 < γ)
    (h : Tendsto (fun n : ℕ => (g n : ℝ) / ((n : ℝ) ^ (-(5 / 2) : ℝ) * γ ^ n)) atTop (𝓝 K)) :
    ∃ K' : ℝ, 0 < K' ∧
      Tendsto (fun n : ℕ => (c n : ℝ) / ((n : ℝ) ^ (-(5 / 2) : ℝ) * γ ^ n)) atTop (𝓝 K') := by
  have hγ0 : 0 < γ := one_pos.trans hγ
  let G : ℕ → ℝ := fun n => g n / γ ^ n
  let S : ℕ → ℝ := fun n => sdiv c n / γ ^ n
  have hG0 : ∀ n, 0 ≤ G n := fun n => by positivity
  have hS0 : ∀ n, 0 ≤ S n := fun n => by positivity
  have hG1 : G 0 = 1 := by simp [G, h0]
  have hS00 : S 0 = 0 := by simp [S, sdiv]
  have scale : ∀ (a : ℕ → ℕ) (n : ℕ), (a n : ℝ) / ((n : ℝ) ^ (-(5 / 2) : ℝ) * γ ^ n) =
      a n / γ ^ n * (n : ℝ) ^ (5 / 2 : ℝ) := fun a n => by
    rw [Real.rpow_neg (Nat.cast_nonneg n), mul_comm, ← div_div, div_inv_eq_mul]
  have hA : Tendsto (fun n : ℕ => G n * (n : ℝ) ^ (5 / 2 : ℝ)) atTop (𝓝 K) :=
    h.congr fun n => scale g n
  obtain ⟨M, hM⟩ := hA.bddAbove_range
  replace hM : ∀ n : ℕ, G n * (n : ℝ) ^ (5 / 2 : ℝ) ≤ M := fun n => hM ⟨n, rfl⟩
  have hM0 : 0 ≤ M := (mul_nonneg (hG0 0) (by positivity)).trans (hM 0)
  have hrec : ∀ n : ℕ, n * G n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, S p.1 * G p.2 := fun n => by
    have h1 : (n : ℝ) * g n = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, (sdiv c p.1 : ℝ) * g p.2 := by
      exact_mod_cast hid n
    simp only [G, S]
    rw [← mul_div_assoc, h1, Finset.sum_div]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.1 hp, pow_add]
    field_simp
  -- summability
  let B : ℕ → ℝ := fun n => n * G n
  have hB0 : ∀ n, 0 ≤ B n := fun n => mul_nonneg (Nat.cast_nonneg n) (hG0 n)
  have h52 : ∀ n : ℕ, (n : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) ^ (5 / 2 : ℝ) := fun n => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · norm_num
    · have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      rw [mul_comm, ← Real.rpow_add_one this]; norm_num
  have hBG : ∀ n : ℕ, B n * (n : ℝ) ^ (3 / 2 : ℝ) = G n * (n : ℝ) ^ (5 / 2 : ℝ) := fun n => by
    rw [← h52]; simp only [B]; ring
  have hBs : Summable B := by
    have h1 : Summable fun n : ℕ => M * (1 / (n : ℝ) ^ (3 / 2 : ℝ)) :=
      (Real.summable_one_div_nat_rpow.2 (by norm_num)).mul_left M
    refine Summable.of_nonneg_of_le hB0 (fun n => ?_) h1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [B]
    · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
      rw [mul_one_div, le_div_iff₀ (Real.rpow_pos_of_pos hn' _), hBG]
      exact hM n
  have hGs : Summable G := by
    refine (summable_nat_add_iff 1).1 (Summable.of_nonneg_of_le (fun n => hG0 _) (fun n => ?_)
      ((summable_nat_add_iff 1).2 hBs))
    simp only [B]
    refine le_mul_of_one_le_left (hG0 _) ?_
    push_cast; linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  -- the inverse series
  let PG : PowerSeries ℝ := PowerSeries.mk G
  let PS : PowerSeries ℝ := PowerSeries.mk S
  let E : PowerSeries ℝ := PG⁻¹
  have hGE : PG * E = 1 := PowerSeries.mul_inv_cancel PG (by
    simp [PG, ← coeff_zero_eq_constantCoeff_apply, hG1])
  have hDG : X * d⁄dX PG = PS * PG := by
    ext n
    rw [coeff_D, coeff_mul]
    simp only [PG, PS, coeff_mk]
    exact hrec n
  have hder : PG * d⁄dX E + E * d⁄dX PG = 0 := by
    have h1 := (PowerSeries.derivative (R := ℝ)).leibniz PG E
    rw [hGE, Derivation.map_one_eq_zero] at h1
    simpa [smul_eq_mul] using h1.symm
  have hDE : X * d⁄dX E = -(PS * E) := by
    have h1 : PG * (X * d⁄dX E) = PG * (-(PS * E)) := by
      linear_combination X * hder - E * hDG
    have h2 := congrArg (E * ·) h1
    simp only [← mul_assoc] at h2
    rw [mul_comm E PG, hGE] at h2
    linear_combination h2
  have hPS : PS = (X * d⁄dX PG) * E := by
    rw [hDG, mul_assoc, hGE, mul_one]
  let e : ℕ → ℝ := fun n => coeff n E
  have he0 : e 0 = 1 := by
    have h1 := congrArg (coeff 0) hGE
    simp only [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, PG, coeff_mk, hG1,
      coeff_zero_one, one_mul] at h1
    exact h1
  have he : ∀ n, |e n| ≤ G n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · rw [he0, hG1, abs_one]
      · have hn' : (0 : ℝ) < n := by exact_mod_cast hn
        have h1 : (n : ℝ) * e n = -∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, S p.1 * e p.2 := by
          have := congrArg (coeff n) hDE
          rw [coeff_D, map_neg, coeff_mul] at this
          simpa only [PS, coeff_mk] using this
        refine le_of_mul_le_mul_left ?_ hn'
        calc (n : ℝ) * |e n| = |(n : ℝ) * e n| := by rw [abs_mul, abs_of_pos hn']
          _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, S p.1 * |e p.2| := by
              rw [h1, abs_neg]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
              rw [abs_mul, abs_of_nonneg (hS0 _)]
          _ ≤ ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, S p.1 * G p.2 := by
              refine Finset.sum_le_sum fun p hp => ?_
              have h2 := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
              rcases Nat.eq_zero_or_pos p.1 with h3 | h3
              · rw [h3, hS00, zero_mul, zero_mul]
              · exact mul_le_mul_of_nonneg_left (ih _ (by omega)) (hS0 _)
          _ = _ := (hrec n).symm
  have hes : Summable fun n => |e n| := Summable.of_nonneg_of_le (fun _ => abs_nonneg _) he hGs
  have hSn : ∀ n, S n = ∑ j ∈ Finset.range (n + 1), e j * B (n - j) := fun n => by
    have h1 := congrArg (coeff n) hPS
    rw [mul_comm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h1
    simp only [coeff_D, PS, PG, coeff_mk] at h1
    exact h1
  have hSlim : Tendsto (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) * S n) atTop (𝓝 (K * ∑' j, e j)) := by
    refine (conv_limit hB0 (hA.congr fun n => (hBG n).symm) (fun n => (hBG n).trans_le (hM n))
      (fun n => ?_) hBs hes).congr fun n => by rw [hSn]
    exact (mul_le_mul_of_nonneg_right (he n) (by positivity)).trans (hM n)
  have hpos : 0 < ∑' j, e j := by
    have h1 := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
      (f := G) (g := e) hGs.norm hes
    have h2 : ∀ n, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, G p.1 * e p.2 = if n = 0 then 1 else 0 := fun n => by
      have := congrArg (coeff n) hGE
      rw [coeff_mul, coeff_one] at this
      simpa only [PG, coeff_mk] using this
    simp only [h2, tsum_ite_eq] at h1
    have h3 : 0 ≤ ∑' n, G n := tsum_nonneg hG0
    by_contra hcon
    push Not at hcon
    linarith [mul_nonpos_of_nonneg_of_nonpos h3 hcon]
  refine ⟨K * ∑' j, e j, mul_pos hK hpos, ?_⟩
  -- proper divisors do not matter
  obtain ⟨L, hL⟩ : ∃ L : ℝ, ∀ n, G n ≤ L := ⟨∑' n, G n, fun n => hGs.le_tsum n fun j _ => hG0 j⟩
  have hL0 : 0 ≤ L := (hG0 0).trans (hL 0)
  let β := √γ
  have hβ : 1 < β := Real.lt_sqrt_of_sq_lt (by simpa using hγ)
  have hβ0 : 0 < β := one_pos.trans hβ
  have hβγ : ∀ n, γ ^ n = β ^ n * β ^ n := fun n => by
    rw [← mul_pow, Real.mul_self_sqrt hγ0.le]
  have hrest : ∀ n : ℕ, 1 ≤ n → |S n - n * (c n / γ ^ n)| ≤ L * ((n : ℝ) ^ 2 / β ^ n) := by
    intro n hn
    have h1 : S n - n * (c n / γ ^ n) = ∑ d ∈ n.properDivisors, (d * c d : ℝ) / γ ^ n := by
      simp only [S, sdiv]
      rw [← Nat.insert_self_properDivisors (by omega), Finset.sum_insert (by simp)]
      push_cast
      rw [add_div, Finset.sum_div]; ring
    rw [h1, abs_of_nonneg (Finset.sum_nonneg fun _ _ => by positivity)]
    calc ∑ d ∈ n.properDivisors, (d * c d : ℝ) / γ ^ n
        ≤ ∑ _d ∈ n.properDivisors, (n : ℝ) * L / β ^ n := by
          refine Finset.sum_le_sum fun d hd => ?_
          obtain ⟨⟨q, rfl⟩, hlt⟩ := Nat.mem_properDivisors.1 hd
          have hq : 2 ≤ q := by
            by_contra hq
            have : q ≤ 1 := by omega
            have := Nat.mul_le_mul_left d this
            omega
          have h2 : (c d : ℝ) ≤ L * γ ^ d := by
            have h3 : (g d : ℝ) / γ ^ d ≤ L := hL d
            rw [div_le_iff₀ (by positivity)] at h3
            exact (by exact_mod_cast hle d : (c d : ℝ) ≤ g d).trans h3
          have h4 : γ ^ d ≤ β ^ (d * q) := by
            rw [hβγ, ← pow_add]
            exact pow_le_pow_right₀ hβ.le (by nlinarith)
          have h5 : (d : ℝ) ≤ ((d * q : ℕ) : ℝ) := by exact_mod_cast hlt.le
          rw [hβγ (d * q), div_le_div_iff₀ (by positivity) (by positivity)]
          calc (d : ℝ) * c d * β ^ (d * q)
              ≤ ((d * q : ℕ) : ℝ) * (L * β ^ (d * q)) * β ^ (d * q) := by
                gcongr
                exact h2.trans (mul_le_mul_of_nonneg_left h4 hL0)
            _ = _ := by ring
      _ ≤ n * ((n : ℝ) * L / β ^ n) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : n.properDivisors.card ≤ n := by
            refine (Finset.card_le_card (t := Finset.range n) fun d hd =>
              Finset.mem_range.2 (Nat.mem_properDivisors.1 hd).2).trans (by simp)
          exact_mod_cast this
      _ = _ := by ring
  have hzero : Tendsto (fun n : ℕ => (n : ℝ) ^ (3 / 2 : ℝ) * (S n - n * (c n / γ ^ n))) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => L * ((n : ℝ) ^ 4 / β ^ n)) atTop (𝓝 (L * 0)) :=
      (tendsto_pow_const_div_const_pow_of_one_lt 4 hβ).const_mul L
    rw [mul_zero] at h1
    refine squeeze_zero_norm' ?_ h1
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    have h2 : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)
    calc _ ≤ (n : ℝ) ^ 2 * (L * ((n : ℝ) ^ 2 / β ^ n)) :=
          mul_le_mul h2 (hrest n hn) (abs_nonneg _) (by positivity)
      _ = _ := by ring
  have := hSlim.sub hzero
  rw [sub_zero] at this
  refine this.congr fun n => ?_
  rw [scale c n, ← h52]
  ring

end BTW

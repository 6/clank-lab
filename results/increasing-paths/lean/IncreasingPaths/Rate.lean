import IncreasingPaths.Main

/-! The quantitative bound (not used by the headline theorem). -/

namespace IncPaths
open Finset

/-- `2^k log k / k`. -/
noncomputable def hh (k : ℕ) : ℝ := 2 ^ k * Real.log k / k

theorem one_le_log {k : ℕ} (hk : 3 ≤ k) : 1 ≤ Real.log k := by
  rw [Real.le_log_iff_exp_le (by positivity)]
  have : (3:ℝ) ≤ k := by exact_mod_cast hk
  have := Real.exp_one_lt_d9; linarith

theorem numericStrong (k r : ℕ) (hk : 3 ≤ k) (h1 : 16 * hh k ≤ r) (h2 : r ≤ 2 ^ k) :
    2 * 2 ^ k * (((2 ^ k).choose r : ℝ) * Real.exp (-psi k r)) < 1 := by
  have hl := one_le_log hk
  have hk0 : (0:ℝ) < k := by positivity
  set ℓ := Real.log k with hℓ
  have hp := psi_ge k r
  have hpow : ((2 ^ k : ℕ) : ℝ) = 2 ^ k := by push_cast; rfl
  have hr2 : (r:ℝ) ≤ 2 ^ k := by exact_mod_cast h2
  have h2k : (2:ℝ) * 2 ^ k = Real.exp ((k + 1) * Real.log 2) := by
    rw [show ((k:ℝ) + 1) * Real.log 2 = ((k + 1 : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num), pow_succ]; ring
  have hbig : (k:ℝ) * (k + 1) < 16 * 2 ^ k := by
    have : ∀ j : ℕ, 3 ≤ j → j * (j + 1) < 16 * 2 ^ j := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => norm_num
      | succ j hj ih => rw [pow_succ]; nlinarith
    exact_mod_cast this k hk
  rw [hh, ← hℓ] at h1
  set m : ℝ := 2 ^ k with hm
  have hmp : 0 < m := by positivity
  have h1' : 16 * m * ℓ ≤ r * k := by
    rw [← mul_div_assoc, div_le_iff₀ hk0] at h1; linarith
  have hr : (0:ℝ) < r := by
    by_contra hc
    have : (r:ℝ) * k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hk0.le
    have : 0 < 16 * m * ℓ := by positivity
    linarith
  have hchoose : ((2 ^ k).choose r : ℝ) ≤ Real.exp (r * (1 + Real.log (m / r))) := by
    have a := Nat.choose_le_pow_div (α := ℝ) r (2 ^ k)
    have b := Real.pow_div_factorial_le_exp (r:ℝ) hr.le r
    refine a.trans ?_
    rw [hpow, mul_add, mul_one, Real.exp_add, Real.exp_nat_mul (Real.log _) r,
      Real.exp_log (by positivity), div_pow]
    calc m ^ r / (r.factorial : ℝ) = (r:ℝ) ^ r / r.factorial * (m ^ r / (r:ℝ) ^ r) := by field_simp
      _ ≤ _ := by gcongr
  have hlog : Real.log (m / r) ≤ ℓ - 2 := by
    have e : m / r ≤ k / 16 := by
      rw [div_le_div_iff₀ hr (by norm_num)]; nlinarith
    have h16 : (2:ℝ) ≤ Real.log 16 := by
      rw [show (16:ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
      have := Real.log_two_gt_d9; push_cast; linarith
    calc _ ≤ Real.log (k / 16) := Real.log_le_log (by positivity) e
      _ = ℓ - Real.log 16 := Real.log_div (by positivity) (by norm_num)
      _ ≤ _ := by linarith
  have hquad : 2 * ℓ * r ≤ ((k:ℝ) + 1) * r ^ 2 / (8 * m) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right h1' hr.le, sq_nonneg (r:ℝ)]
  have hfin : ((k:ℝ) + 1) * Real.log 2 < r * ℓ := by
    have l2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
    have s1 : (k:ℝ) + 1 < r := by
      have : (k:ℝ) * (k + 1) < k * r := by nlinarith
      exact lt_of_mul_lt_mul_left this hk0.le
    nlinarith
  calc _ ≤ Real.exp ((k + 1) * Real.log 2) *
        (Real.exp (r * (1 + Real.log (m / r))) * Real.exp (-psi k r)) := by
        rw [h2k]; gcongr
    _ = Real.exp ((k + 1) * Real.log 2 + (r * (1 + Real.log (m / r)) - psi k r)) := by
        rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    _ < 1 := by
        rw [Real.exp_lt_one_iff]
        nlinarith [mul_le_mul_of_nonneg_left hlog hr.le]

/-- Lengths used at each level. -/
noncomputable def gg (k : ℕ) : ℕ := if 3 ≤ k then ⌊16 * hh k⌋₊ else 2 ^ k

theorem hh_nonneg (k : ℕ) : 0 ≤ hh k := by
  unfold hh; have := Real.log_natCast_nonneg k; positivity

theorem bip_gg (k : ℕ) : BipBound (X k) k (gg k) := by
  apply inputs.bip
  intro hr
  by_cases hk : 3 ≤ k
  · refine numericStrong k _ hk ?_ hr
    simp only [gg, hk, ite_true]; push_cast
    exact (Nat.lt_floor_add_one _).le
  · simp [gg, hk] at hr

theorem sum_gg (K : ℕ) (hK : 3 ≤ K) : ((∑ k ∈ range K, gg k : ℕ) : ℝ) ≤ 32 * hh K := by
  induction K, hK using Nat.le_induction with
  | base =>
    have := one_le_log (le_refl 3)
    push_cast at this
    simp only [sum_range_succ, sum_range_zero, gg, hh]
    norm_num
    linarith
  | succ K hK ih =>
    have h1 : (gg K : ℝ) ≤ 16 * hh K := by
      simp only [gg, hK, ite_true]
      exact Nat.floor_le (by have := hh_nonneg K; positivity)
    have h2 : 3 / 2 * hh K ≤ hh (K + 1) := by
      have hl := one_le_log hK
      have hk3 : (3:ℝ) ≤ K := by exact_mod_cast hK
      have hm : Real.log K ≤ Real.log ((K + 1 : ℕ) : ℝ) :=
        Real.log_le_log (by positivity) (by push_cast; linarith)
      calc 3 / 2 * hh K = 2 ^ K * Real.log K * (3 / (2 * K)) := by unfold hh; field_simp
        _ ≤ 2 ^ K * Real.log K * (2 / (K + 1)) := by
            gcongr 2 ^ K * Real.log K * ?_
            rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
        _ = 2 ^ (K + 1) * Real.log K / ((K + 1 : ℕ) : ℝ) := by push_cast; rw [pow_succ]; ring
        _ ≤ _ := by unfold hh; gcongr
    rw [sum_range_succ]; push_cast at ih ⊢; linarith

end IncPaths

open IncPaths in
/-- **Quantitative form.** For `n ≥ 16` some edge-ordering of `K_n` has all increasing simple
paths of length at most `128 n log log n / log n`. -/
theorem exists_ordering_increasing_path_le (n : ℕ) (hn : 16 ≤ n) :
    ∃ f : Sym2 (Fin n) → ℕ, Function.Injective f ∧
      ∀ (u v : Fin n) (p : (SimpleGraph.completeGraph (Fin n)).Walk u v),
        p.IsPath → (p.edges.map f).Pairwise (· < ·) →
        (p.length : ℝ) ≤ 128 * n * Real.log (Real.log n) / Real.log n := by
  set K := Nat.clog 2 n with hKdef
  have hK1 : n ≤ 2 ^ K := Nat.le_pow_clog (by norm_num) n
  have hK2 : 2 ^ (K - 1) < n := Nat.pow_pred_clog_lt_self (by norm_num) (by omega)
  have hK4 : 4 ≤ K := by
    by_contra hc
    have : 2 ^ K ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨f, hf, hp⟩ := inputs.transfer (X K) K _ n (hK1.trans (card_X K).ge)
    (inputs.ksum gg bip_gg K)
  refine ⟨f, hf, fun u v p h1 h2 => ?_⟩
  have h3 : (p.length : ℝ) ≤ 32 * hh K :=
    (Nat.cast_le.2 (hp u v p h1 h2)).trans (sum_gg K (by omega))
  refine h3.trans ?_
  have hn0 : (0:ℝ) < n := by positivity
  have hKr : (0:ℝ) < K := by positivity
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  set L := Real.log n with hL
  have hL1 : 2.77 ≤ L := by
    have : Real.log 16 ≤ L := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    rw [show (16:ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at this
    push_cast at this; linarith
  have hLK : L ≤ K := by
    have : L ≤ Real.log (2 ^ K) := Real.log_le_log hn0 (by exact_mod_cast hK1)
    rw [Real.log_pow] at this; nlinarith
  have hKL : ((K:ℝ) - 1) * Real.log 2 ≤ L := by
    have : Real.log (2 ^ (K - 1)) ≤ L :=
      Real.log_le_log (by positivity) (by exact_mod_cast hK2.le)
    rw [Real.log_pow, Nat.cast_sub (by omega)] at this; simpa using this
  have hKsq : (K:ℝ) ≤ L ^ 2 := by nlinarith
  have hlogK : Real.log K ≤ 2 * Real.log L := by
    have := Real.log_le_log hKr hKsq
    rwa [Real.log_pow] at this
  have hlogK0 : 0 ≤ Real.log K := Real.log_natCast_nonneg K
  have hlogL : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
  have h2K : (2:ℝ) ^ K ≤ 2 * n := by
    have : 2 ^ K = 2 * 2 ^ (K - 1) := by rw [← pow_succ']; congr 1; omega
    exact_mod_cast (by omega : 2 ^ K ≤ 2 * n)
  calc 32 * hh K ≤ 32 * ((2 * n) * (2 * Real.log L) / L) := by
        unfold hh
        have : 0 ≤ 2 * (n:ℝ) * (2 * Real.log L) := by positivity
        gcongr
    _ = _ := by ring

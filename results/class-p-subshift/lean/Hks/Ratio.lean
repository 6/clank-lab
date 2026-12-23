import Hks.Growth
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-! Choosing the powers. -/

namespace HKS.Proof
open HKS

theorem ratio (lam r ε : ℝ) (ell N : ℕ) (hl : 1 < lam) (hr : 1 < r) (hε : 0 < ε) (he : 0 < ell) :
    ∃ m n : ℕ, N ≤ m ∧ 0 < m ∧ 0 < n ∧ ell ∣ m ∧ |lam ^ m / r ^ n - 1| < ε := by
  have L := Real.log_pos hl
  have R := Real.log_pos hr
  have e0 : (0 : ℝ) < ell := by exact_mod_cast he
  set ξ : ℝ := ell * Real.log lam / Real.log r with hξ
  have ξ0 : 0 < ξ := by positivity
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / ξ)
  let J := j + N + 1
  have J0 : (0 : ℝ) < J := by positivity
  have hJ : 1 < J * ξ := by
    rw [div_lt_iff₀ ξ0] at hj
    have : (j : ℝ) ≤ J := by simp only [J]; push_cast; linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
    nlinarith
  set ε' := min (1 / 2) (min (1 / (2 * Real.log r)) (ε / (4 * Real.log r)))
  have ε0 : 0 < ε' := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (J / ε')
  have M0 : 0 < M := by
    have : (0 : ℝ) < M := lt_trans (by positivity) hM
    exact_mod_cast this
  obtain ⟨k, k0, -, hk⟩ := Real.exists_nat_abs_mul_sub_round_le ξ M0
  set z : ℤ := round (k * ξ)
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast k0
  have err : |(J * k : ℝ) * ξ - J * z| ≤ ε' := by
    have : (J * k : ℝ) * ξ - J * z = J * (k * ξ - z) := by ring
    rw [this, abs_mul, abs_of_pos J0]
    rw [div_lt_iff₀ ε0] at hM
    calc (J : ℝ) * |k * ξ - z| ≤ J * (1 / (M + 1)) := by gcongr
      _ ≤ ε' := by
        rw [mul_one_div, div_le_iff₀ (by positivity)]; nlinarith
  have e1 : ε' ≤ 1 / 2 := min_le_left _ _
  have e2 : ε' ≤ 1 / (2 * Real.log r) := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ε' ≤ ε / (4 * Real.log r) := (min_le_right _ _).trans (min_le_right _ _)
  have err' := abs_le.1 err
  have big : 1 < (J * k : ℝ) * ξ := by nlinarith [mul_pos J0 ξ0]
  have zpos : (0 : ℝ) < J * z := by linarith
  have z0 : 0 < z := by
    have : (0 : ℝ) < z := (mul_pos_iff_of_pos_left J0).1 zpos
    exact_mod_cast this
  obtain ⟨q, hq⟩ := Int.eq_ofNat_of_zero_le z0.le
  have zq : (z : ℝ) = q := by rw [hq]; simp
  have q0 : 0 < q := by omega
  refine ⟨ell * (J * k), J * q, ?_, by positivity, by positivity, ⟨_, rfl⟩, ?_⟩
  · calc N ≤ J := by simp only [J]; omega
      _ ≤ ell * (J * k) := by nlinarith [Nat.mul_pos he k0, Nat.zero_le J]
  have ex : lam ^ (ell * (J * k)) / r ^ (J * q) =
      Real.exp (Real.log r * ((J * k : ℝ) * ξ - J * z)) := by
    have l0 : 0 < lam := by linarith
    have r0 : 0 < r := by linarith
    rw [← Real.exp_log (by positivity : 0 < lam ^ (ell * (J * k)) / r ^ (J * q)),
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow, zq, hξ]
    congr 1; push_cast; field_simp
  rw [ex]
  have t1 : |Real.log r * ((J * k : ℝ) * ξ - J * z)| ≤ Real.log r * ε' := by
    rw [abs_mul, abs_of_pos R]; gcongr
  have t2 : Real.log r * ε' ≤ 1 / 2 := by
    calc _ ≤ Real.log r * (1 / (2 * Real.log r)) := by gcongr
      _ = _ := by field_simp
  have t3 : Real.log r * ε' ≤ ε / 4 := by
    calc _ ≤ Real.log r * (ε / (4 * Real.log r)) := by gcongr
      _ = _ := by field_simp
  have := Real.abs_exp_sub_one_le (by linarith : |Real.log r * ((J * k : ℝ) * ξ - J * z)| ≤ 1)
  linarith

theorem G1_ratio :
    ∀ lam r ε : ℝ, ∀ ell : ℕ, 1 < lam → 1 < r → 0 < ε → 0 < ell →
      ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ ell ∣ m ∧ |lam ^ m / r ^ n - 1| < ε := by
  intro lam r ε ell h1 h2 h3 h4
  obtain ⟨m, n, -, a, b, c, d⟩ := ratio lam r ε ell 0 h1 h2 h3 h4
  exact ⟨m, n, a, b, c, d⟩

/-! ### Lengths of the two families of tiles -/

noncomputable def RR : ℝ := (right .i + right .j + 4 * right .a + 3 * right .b) / SS

theorem RR_pos : 0 < RR := by
  have a1 := (right_bd .i).1; have a2 := (right_bd .j).1
  have a3 := (right_bd .a).1; have a4 := (right_bd .b).1
  have := SS_pos
  unfold RR
  apply div_pos _ this
  linarith

theorem block_len (k : ℕ) (l : Y) : ((block k l).length : ℝ) =
    (it h k l).count .i + (it h k l).count .j + 4 * (it h k l).count .a
      + 3 * (it h k l).count .b := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := count_e (it h k l)
  rw [block, length_sum, sumX, c1, c2, c3, c4, c5]; push_cast; ring

theorem block_near (η : ℝ) (hη : 0 < η) : ∃ k₀, ∀ k ≥ k₀, ∀ l,
    |((block k l).length : ℝ) - rho ^ k * (left l * RR)| ≤ η * rho ^ k := by
  obtain ⟨k₀, hk⟩ := E1_blocks (η / 9) (by positivity)
  refine ⟨k₀, fun k hk' l => ?_⟩
  have pk : 0 < rho ^ k := pow_pos rho_pos k
  have H : ∀ c, |((it h k l).count c : ℝ) - rho ^ k * (left l * right c / SS)| ≤
      η / 9 * rho ^ k := by
    intro c
    have := hk k hk' l c
    change |_ - left l * right c / SS| ≤ _ at this
    have e : ((it h k l).count c : ℝ) - rho ^ k * (left l * right c / SS) =
        (((it h k l).count c : ℝ) / rho ^ k - left l * right c / SS) * rho ^ k := by
      field_simp
    rw [e, abs_mul, abs_of_pos pk]
    exact mul_le_mul_of_nonneg_right this pk.le
  have e : rho ^ k * (left l * RR) = rho ^ k * (left l * right .i / SS) +
      rho ^ k * (left l * right .j / SS) + 4 * (rho ^ k * (left l * right .a / SS)) +
      3 * (rho ^ k * (left l * right .b / SS)) := by
    unfold RR; ring
  rw [block_len, e]
  have h1 := abs_le.1 (H .i); have h2 := abs_le.1 (H .j)
  have h3 := abs_le.1 (H .a); have h4 := abs_le.1 (H .b)
  rw [abs_le]; constructor <;> linarith

theorem block_legal (k : ℕ) (l : Y) : legal s (block k l) :=
  (A1_encode _).2 ⟨k, l, [], [], by simp⟩

set_option maxHeartbeats 1000000 in
theorem G4b_close :
    ∀ ν f p lam, Freq ν → Eigen f ν lam → ∀ ell D : ℕ, 0 < ell →
      ∃ k : ℕ, ∀ N : ℕ, ∃ m n δ : ℕ, N ≤ m ∧ 0 < m ∧ 0 < n ∧ ell ∣ m ∧
        (corr f p m).length ≤ δ ∧
        ∀ l, |(((block k l).flatMap (it f m)).length : ℤ) - (block (n + k) l).length| ≤ δ ∧
          D * δ < (block (n + k) l).length := by
  intro ν f p lam F E ell D he
  obtain ⟨C0, hC⟩ := E4_growth ν f p lam F.1 E
  -- a positive constant
  let C : ℝ := |C0| + 1
  have Cpos : 0 < C := by positivity
  have l0 : 0 < lam := by linarith [E.1]
  have hC1 : ∀ m l, ((it f m l).length : ℝ) ≤ C * lam ^ m := fun m l =>
    ((hC m).1 l).trans (mul_le_mul_of_nonneg_right (by simp only [C]; linarith [le_abs_self C0])
      (pow_pos l0 m).le)
  have hC2 : ∀ m, ((corr f p m).length : ℝ) ≤ C * lam ^ m := fun m =>
    ((hC m).2).trans (mul_le_mul_of_nonneg_right (by simp only [C]; linarith [le_abs_self C0])
      (pow_pos l0 m).le)
  have R0 := RR_pos
  set R := RR
  have D0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  set β : ℝ := R / (16 * (D + 1)) with hβ
  have β0 : 0 < β := by positivity
  have βR : β ≤ R / 16 := by
    rw [hβ]; exact div_le_div_of_nonneg_left R0.le (by norm_num) (by linarith)
  have βD : 2 * D * β ≤ R / 8 := by
    rw [hβ, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set ε : ℝ := β / (80 * C * R)
  have ε0 : 0 < ε := by positivity
  obtain ⟨Cε, hCε⟩ := F.2.2 ε ε0
  obtain ⟨k₀, hk₀⟩ := block_near (β / 12) (by positivity)
  set G := (1 + 40 * C * |Cε| + 2 * C) / β
  have ev := (tendsto_pow_atTop_atTop_of_one_lt (by linarith [rho_gt] : 1 < rho)).eventually_ge_atTop G
  obtain ⟨k₁, hk₁⟩ := Filter.eventually_atTop.1 ev
  set k := max k₀ k₁
  have hG : 1 + 40 * C * |Cε| + 2 * C ≤ β * rho ^ k := by
    have := hk₁ k (le_max_right _ _)
    simp only [G] at this
    rw [div_le_iff₀ β0] at this; linarith
  refine ⟨k, fun N => ?_⟩
  obtain ⟨m, n, m1, m2, n1, hd, hr⟩ := ratio lam rho (min 1 (β / (4 * R))) ell N E.1
    (by linarith [rho_gt]) (by positivity) he
  have r1 := hr.le.trans (min_le_left _ _)
  have r2 := hr.le.trans (min_le_right _ _)
  set a := lam ^ m
  set b := rho ^ n
  have a0 : 0 < a := pow_pos l0 m
  have b0 : 0 < b := pow_pos rho_pos n
  have ab : a ≤ 2 * b := by
    have := (abs_le.1 r1).2
    have : a / b ≤ 2 := by linarith
    rwa [div_le_iff₀ b0] at this
  have ab2 : |a - b| ≤ β / (4 * R) * b := by
    have e : a - b = (a / b - 1) * b := by field_simp
    rw [e, abs_mul, abs_of_pos b0]; gcongr
  set P := rho ^ k
  have P1 : 0 < P := pow_pos rho_pos k
  have bP : rho ^ (n + k) = b * P := pow_add _ _ _
  have Q0 : 0 < b * P := by positivity
  have b1 : 1 ≤ b := one_le_pow₀ (by linarith [rho_gt])
  have aC : 0 ≤ |Cε| := abs_nonneg _
  have one : 1 ≤ β * (b * P) := by
    have : 1 ≤ β * P := by nlinarith [mul_nonneg Cpos.le aC]
    nlinarith
  refine ⟨m, n, ⌈β * (b * P)⌉₊, m1, m2, n1, hd, ?_, fun l => ⟨?_, ?_⟩⟩
  · have h1 := hC2 m
    have h2 : C * a ≤ β * (b * P) := by
      have : 2 * C ≤ β * P := by nlinarith [mul_nonneg Cpos.le aC]
      calc C * a ≤ C * (2 * b) := by gcongr
        _ = 2 * C * b := by ring
        _ ≤ β * P * b := by gcongr
        _ = _ := by ring
    exact_mod_cast (h1.trans h2).trans (Nat.le_ceil _)
  · have near1 := hk₀ k (le_max_left _ _) l
    have near2 := hk₀ (n + k) (le_trans (le_max_left _ _) (Nat.le_add_left _ _)) l
    rw [bP] at near2
    have L1 := left_le l
    have L0 : 0 < left l := by linarith [left_ge l]
    set v := block k l
    set BB : ℝ := (v.length : ℝ)
    have fr := hCε v (block_legal k l)
    have Bbd : BB ≤ 2 * R * P := by
      have := (abs_le.1 near1).2
      have : P * (left l * R) ≤ P * R := by
        apply mul_le_mul_of_nonneg_left _ P1.le; nlinarith
      nlinarith
    have g1 : |((v.flatMap (it f m)).length : ℝ) - a * BB| ≤ 5 * C * a * (ε * BB + |Cε|) := by
      have h1 := lin_err (ν := ν) (w := v) (δ := ε * BB + |Cε|)
        (fun l => (fr l).trans (by linarith [le_abs_self Cε]))
        (fun l => ((it f m l).length : ℝ)) (fun l => Nat.cast_nonneg _)
      rw [← len_flat, it_len_eigen E m, F.2.1, mul_one] at h1
      refine h1.trans ?_
      have : ∑ l, ((it f m l).length : ℝ) ≤ 5 * (C * a) := by
        rw [sumX]
        linarith [hC1 m .z, hC1 m .o, hC1 m .u, hC1 m .v, hC1 m .d]
      have B0 : 0 ≤ BB := Nat.cast_nonneg _
      calc _ ≤ (ε * BB + |Cε|) * (5 * (C * a)) := by gcongr
        _ = _ := by ring
    have g2 : 5 * C * a * (ε * BB + |Cε|) ≤ β / 2 * (b * P) := by
      have t1 : 5 * C * a * (ε * BB) ≤ β / 4 * (b * P) := by
        calc 5 * C * a * (ε * BB) ≤ 5 * C * (2 * b) * (ε * (2 * R * P)) := by gcongr
          _ = β / 4 * (b * P) := by simp only [ε]; field_simp; ring
      have t2 : 5 * C * a * |Cε| ≤ β / 4 * (b * P) := by
        have : 40 * C * |Cε| ≤ β * P := by nlinarith
        calc 5 * C * a * |Cε| ≤ 5 * C * (2 * b) * |Cε| := by gcongr
          _ = 40 * C * |Cε| * (b / 4) := by ring
          _ ≤ β * P * (b / 4) := by gcongr
          _ = _ := by ring
      linarith
    have g3 : |a * BB - a * (P * (left l * R))| ≤ β / 6 * (b * P) := by
      rw [← mul_sub, abs_mul, abs_of_pos a0]
      calc a * _ ≤ (2 * b) * (β / 12 * P) := by gcongr
        _ = _ := by ring
    have g4 : |a * (P * (left l * R)) - b * P * (left l * R)| ≤ β / 4 * (b * P) := by
      have e : a * (P * (left l * R)) - b * P * (left l * R) = (a - b) * (P * (left l * R)) := by ring
      rw [e, abs_mul, abs_of_pos (by positivity : 0 < P * (left l * R))]
      calc _ ≤ β / (4 * R) * b * (P * (1 * R)) := by gcongr
        _ = _ := by field_simp
    have g5 : |b * P * (left l * R) - (block (n + k) l).length| ≤ β / 12 * (b * P) := by
      rw [abs_sub_comm]; exact near2
    have tot : |((v.flatMap (it f m)).length : ℝ) - (block (n + k) l).length| ≤ β * (b * P) := by
      have g1 := abs_le.1 (g1.trans g2); have g3 := abs_le.1 g3
      have g4 := abs_le.1 g4; have g5 := abs_le.1 g5
      rw [abs_le]; constructor <;> linarith
    have := tot.trans (Nat.le_ceil _)
    exact_mod_cast this
  · have near2 := hk₀ (n + k) (le_trans (le_max_left _ _) (Nat.le_add_left _ _)) l
    rw [bP] at near2
    have L0 := left_ge l
    have c1 : (⌈β * (b * P)⌉₊ : ℝ) ≤ 2 * β * (b * P) := by
      have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ β * (b * P))).le
      linarith
    have c2 : (D : ℝ) * ⌈β * (b * P)⌉₊ < (block (n + k) l).length := by
      have h1 := (abs_le.1 near2).1
      have h2 : b * P * (1 / 4 * R) ≤ b * P * (left l * R) := by gcongr
      calc (D : ℝ) * ⌈β * (b * P)⌉₊ ≤ D * (2 * β * (b * P)) := by gcongr
        _ = 2 * D * β * (b * P) := by ring
        _ ≤ R / 8 * (b * P) := by gcongr
        _ < R / 4 * (b * P) - β / 12 * (b * P) := by nlinarith
        _ ≤ _ := by linarith
    exact_mod_cast c2

end HKS.Proof

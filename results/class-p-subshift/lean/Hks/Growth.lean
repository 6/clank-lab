import Hks.Runs
import Hks.NoSplit

/-! Growth and letter frequencies. -/

namespace HKS.Proof
open HKS

theorem sumX (F : X → ℝ) : ∑ l, F l = F .z + F .o + F .u + F .v + F .d := by
  change ∑ l ∈ ({X.z, X.o, X.u, X.v, X.d} : Finset X), F l = _
  simp [Finset.sum_insert]; ring
theorem sumY (F : Y → ℝ) : ∑ l, F l = F .i + F .j + F .a + F .b := by
  change ∑ l ∈ ({Y.i, Y.j, Y.a, Y.b} : Finset Y), F l = _
  simp [Finset.sum_insert]; ring

theorem right_vals : right .i = (2 * rho - 4) / 5 ∧ right .j = (rho - 3) / 2 ∧
    right .a = (27 - rho) / 5 ∧ right .b = (61 - 3 * rho) / 10 := by
  have q := rho_sq
  have p := rho_pos
  have v := rho_inv
  have hi : right .i = (2 * rho - 4) / 5 := by
    change 2 + 16 / rho = _; rw [div_eq_mul_one_div, v]; ring
  have hj : right .j = (rho - 3) / 2 := by
    change rho - 5 - 20 / rho = _; rw [div_eq_mul_one_div, v]; ring
  refine ⟨hi, hj, ?_, ?_⟩
  · have : right .a = 10 * right .i / rho := rfl
    rw [this, hi]; field_simp; nlinarith
  · have : right .b = 8 * right .j / rho := rfl
    rw [this, hj]; field_simp; nlinarith

noncomputable def SS : ℝ := ∑ l', left l' * right l'

theorem right_bd (c : Y) : 0 < right c ∧ right c ≤ SS := by
  obtain ⟨r1, r2, r3, r4⟩ := right_vals
  obtain ⟨l1, l2, l3, l4⟩ := left_vals
  have g := rho_gt
  have g' := rho_lt
  have pa : 0 < right .a := by rw [r3]; linarith
  have pb : 0 < right .b := by rw [r4]; linarith
  have la : 0 ≤ left .a := by linarith [left_ge .a]
  have lb : 0 ≤ left .b := by linarith [left_ge .b]
  have hS : right .i + right .j ≤ SS := by
    unfold SS; rw [sumY, l1, l2]
    have := mul_nonneg la pa.le; have := mul_nonneg lb pb.le
    linarith
  cases c
  · refine ⟨by rw [r1]; linarith, ?_⟩; rw [r2] at hS; linarith
  · refine ⟨by rw [r2]; linarith, ?_⟩; rw [r1] at hS; linarith
  · refine ⟨pa, ?_⟩; rw [r1, r2] at hS; rw [r3]; linarith
  · refine ⟨pb, ?_⟩; rw [r1, r2] at hS; rw [r4]; linarith

theorem SS_pos : 0 < SS := (right_bd .i).1.trans_le (right_bd .i).2

theorem weight_count (w : List Y) : weight w = ∑ l, left l * (w.count l : ℝ) := by
  induction w with
  | nil => simp [weight]
  | cons l w ih =>
    have : weight (l :: w) = left l + weight w := by simp [weight]
    rw [this, ih, sumY, sumY]
    cases l <;> simp <;> ring

theorem count_len (w : List Y) (c : Y) : (w.count c : ℝ) ≤ w.length := by
  exact_mod_cast List.count_le_length

/-- The main estimate: counts of `h^k(w)` follow the leading eigenvector up to `4^k`. -/
theorem spectral (w : List Y) (k : ℕ) (c : Y) :
    |((up k w).count c : ℝ) - rho ^ k * weight w / SS * right c| ≤ 58 * 4 ^ k * w.length := by
  obtain ⟨r1, r2, r3, r4⟩ := right_vals
  obtain ⟨l1, l2, l3, l4⟩ := left_vals
  have g := rho_gt
  have g' := rho_lt
  have q := rho_sq
  have Sp := SS_pos
  set T := weight w / SS with hT
  have wn : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
  have T0 : 0 ≤ T := div_nonneg (by have := weight_ge w; linarith) Sp.le
  have TR : ∀ c, 0 ≤ T * right c ∧ T * right c ≤ w.length := by
    intro c
    obtain ⟨b1, b2⟩ := right_bd c
    refine ⟨mul_nonneg T0 b1.le, ?_⟩
    calc T * right c ≤ T * SS := mul_le_mul_of_nonneg_left b2 T0
      _ = weight w := by rw [hT]; field_simp
      _ ≤ _ := weight_le w
  -- residuals
  let x : ℕ → Y → ℝ := fun k c => ((up k w).count c : ℝ) - rho ^ k * T * right c
  have ex : ∀ k c, ((up k w).count c : ℝ) - rho ^ k * weight w / SS * right c = x k c := by
    intro k c; simp only [x, hT]; ring
  have st : ∀ k, x (k + 1) .i = 5 * x k .i + 2 * x k .j + 2 * x k .a + 2 * x k .b ∧
      x (k + 1) .j = 2 * x k .i + 5 * x k .j + 2 * x k .a + 3 * x k .b ∧
      x (k + 1) .a = 10 * x k .i ∧ x (k + 1) .b = 8 * x k .j := by
    intro k
    obtain ⟨h1, h2, h3, h4⟩ := count_h (up k w)
    simp only [x, up, h1, h2, h3, h4, pow_succ]
    push_cast
    rw [r1, r2, r3, r4]
    set G := rho ^ k * T
    have e : rho ^ k * rho * T = G * rho := by simp only [G]; ring
    rw [e]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (-(2 / 5 : ℝ) * G) * q
    · linear_combination (-(1 / 2 : ℝ) * G) * q
    · linear_combination ((1 / 5 : ℝ) * G) * q
    · linear_combination ((3 / 10 : ℝ) * G) * q
  have L0 : ∀ k, x k .i + x k .j = -((rho - 7) / 40) * (4 * x k .a + 5 * x k .b) := by
    intro k
    have e1 : weight (up k w) = rho ^ k * weight w := by
      induction k with
      | zero => simp [up]
      | succ k ih => rw [up, weight_h, ih]; ring
    have e2 : rho ^ k * T * SS = rho ^ k * weight w := by rw [hT]; field_simp
    rw [weight_count, sumY, l1, l2, l3, l4] at e1
    unfold SS at e2
    rw [sumY, l1, l2, l3, l4] at e2
    simp only [x]
    linarith
  -- the three remaining eigen-directions
  set N : ℝ := (w.length : ℝ)
  have x0 : ∀ c, |x 0 c| ≤ N := by
    intro c
    obtain ⟨b1, b2⟩ := TR c
    have c1 := count_len w c
    have c0 : (0 : ℝ) ≤ w.count c := Nat.cast_nonneg _
    simp only [x, up, pow_zero, one_mul]
    rw [abs_le]; constructor <;> linarith
  have bd : ∀ k, |4 * x k .a + 5 * x k .b| ≤ 58 * 4 ^ k * N ∧
      |14 * x k .i - 12 * x k .j + x k .a - 2 * x k .b| ≤ 58 * 4 ^ k * N ∧
      |9 * x k .i - 7 * x k .j - 4 * x k .a + 3 * x k .b| ≤ 58 * 4 ^ k * N := by
    intro k
    induction k with
    | zero =>
      have a1 := abs_le.1 (x0 .i); have a2 := abs_le.1 (x0 .j)
      have a3 := abs_le.1 (x0 .a); have a4 := abs_le.1 (x0 .b)
      simp only [pow_zero, mul_one]
      refine ⟨abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩, abs_le.2 ⟨?_, ?_⟩⟩ <;> linarith
    | succ k ih =>
      obtain ⟨s1, s2, s3, s4⟩ := st k
      obtain ⟨i1, i2, i3⟩ := ih
      have p4 : (0 : ℝ) ≤ 58 * 4 ^ k * N := by positivity
      have pw : (58 : ℝ) * 4 ^ (k + 1) * N = 4 * (58 * 4 ^ k * N) := by rw [pow_succ]; ring
      rw [pw]
      refine ⟨?_, ?_, ?_⟩
      · have : 4 * x (k + 1) .a + 5 * x (k + 1) .b = -(rho - 7) * (4 * x k .a + 5 * x k .b) := by
          rw [s3, s4]; linarith [L0 k]
        rw [this, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < rho - 7)]
        exact mul_le_mul (by linarith) i1 (abs_nonneg _) (by norm_num)
      · have : 14 * x (k + 1) .i - 12 * x (k + 1) .j + x (k + 1) .a - 2 * x (k + 1) .b =
            4 * (14 * x k .i - 12 * x k .j + x k .a - 2 * x k .b) := by
          rw [s1, s2, s3, s4]; ring
        rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        linarith
      · have : 9 * x (k + 1) .i - 7 * x (k + 1) .j - 4 * x (k + 1) .a + 3 * x (k + 1) .b =
            -(9 * x k .i - 7 * x k .j - 4 * x k .a + 3 * x k .b) := by
          rw [s1, s2, s3, s4]; ring
        rw [this, abs_neg]; linarith
  rw [ex]
  obtain ⟨b1, b2, b3⟩ := bd k
  have b0 : |x k .i + x k .j| ≤ 58 * 4 ^ k * N / 10 := by
    rw [L0, abs_mul, abs_neg, abs_of_pos (by linarith : 0 < (rho - 7) / 40)]
    have := mul_le_mul (by linarith : (rho - 7) / 40 ≤ 1 / 10) b1 (abs_nonneg _) (by norm_num)
    linarith
  set D : ℝ := 58 * 4 ^ k * N
  have b0 := abs_le.1 b0; have b1 := abs_le.1 b1
  have b2 := abs_le.1 b2; have b3 := abs_le.1 b3
  rw [abs_le]
  cases c <;> constructor <;> linarith

theorem up_append (n : ℕ) (u v : List Y) : up n (u ++ v) = up n u ++ up n v := by
  induction n with
  | zero => rfl
  | succ n ih => simp [up, ih]

theorem up_single (n : ℕ) (l : Y) : up n [l] = it h n l := by
  induction n with
  | zero => rfl
  | succ n ih => rw [up, ih, iterSucc]

theorem up_flat (n : ℕ) (w : List Y) : up n w = w.flatMap (it h n) := by
  induction w with
  | nil => induction n with
    | zero => rfl
    | succ n ih => simp [up, ih]
  | cons l w ih =>
    rw [show l :: w = [l] ++ w by rfl, up_append, up_single, ih]; simp

theorem small_pow (C ε : ℝ) (hε : 0 < ε) : ∃ k₀ : ℕ, ∀ k ≥ k₀, C * (2 / 5 : ℝ) ^ k ≤ ε := by
  have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2 / 5)
    (by norm_num)).const_mul C
  rw [mul_zero] at h1
  obtain ⟨k₀, hk⟩ := Filter.eventually_atTop.1 (h1.eventually (ge_mem_nhds hε))
  exact ⟨k₀, hk⟩

theorem four_rho (k : ℕ) : (4 : ℝ) ^ k ≤ (2 / 5) ^ k * rho ^ k := by
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by norm_num) (by linarith [rho_gt]) k

theorem E1_blocks :
    ∀ ε > 0, ∃ k₀, ∀ k ≥ k₀, ∀ l c,
      |((it h k l).count c : ℝ) / rho ^ k - left l * right c / ∑ l', left l' * right l'| ≤ ε := by
  intro ε hε
  obtain ⟨k₀, hk⟩ := small_pow 58 ε hε
  refine ⟨k₀, fun k hk' l c => ?_⟩
  have h1 := spectral [l] k c
  have h2 := hk k hk'
  have pk : 0 < rho ^ k := pow_pos rho_pos k
  have wl : weight [l] = left l := by simp [weight]
  rw [up_single, wl] at h1
  simp only [List.length_singleton, Nat.cast_one, mul_one] at h1
  have e : ((it h k l).count c : ℝ) / rho ^ k - left l * right c / SS =
      (((it h k l).count c : ℝ) - rho ^ k * left l / SS * right c) / rho ^ k := by
    field_simp
  change |_ / _ - left l * right c / SS| ≤ ε
  rw [e, abs_div, abs_of_pos pk, div_le_iff₀ pk]
  have := four_rho k
  nlinarith

/-! ### Frequencies in the language of `s` -/

noncomputable def er : X → ℝ
  | .z => right .i | .o => right .j | .u => 2 * right .a
  | .v => 2 * right .a + right .b | .d => 2 * right .b
noncomputable def ZZ : ℝ := ∑ l, er l
noncomputable def nu (l : X) : ℝ := er l / ZZ

theorem er_pos (l : X) : 0 < er l := by
  have a1 := (right_bd .i).1; have a2 := (right_bd .j).1
  have a3 := (right_bd .a).1; have a4 := (right_bd .b).1
  cases l <;> simp only [er] <;> linarith
theorem ZZ_pos : 0 < ZZ := Finset.sum_pos (fun l _ => er_pos l) ⟨.z, Finset.mem_univ _⟩
theorem nu_pos (l : X) : 0 < nu l := div_pos (er_pos l) ZZ_pos
theorem nu_sum : ∑ l, nu l = 1 := by
  unfold nu; rw [← Finset.sum_div]; exact div_self ZZ_pos.ne'

theorem length_sum (w : W) : (w.length : ℝ) = ∑ l, (w.count l : ℝ) := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [sumX] at ih ⊢
    simp only [List.length_cons, List.count_cons]
    push_cast
    rw [ih]
    cases l <;> simp <;> ring

theorem freq_le {ν : X → ℝ} (pos : ∀ l, 0 < ν l) (sum : ∑ l, ν l = 1) (l : X) : ν l ≤ 1 := by
  rw [← sum]; exact Finset.single_le_sum (fun i _ => (pos i).le) (Finset.mem_univ l)

/-- Encoded high images have nearly the right letter counts. -/
theorem core_freq (w : List Y) (k : ℕ) (l : X) :
    |(((up k w).flatMap e).count l : ℝ) - nu l * ((up k w).flatMap e).length| ≤
      18 * (58 * 4 ^ k * w.length) := by
  set D : ℝ := 58 * 4 ^ k * w.length
  set T := rho ^ k * weight w / SS
  obtain ⟨c1, c2, c3, c4, c5⟩ := count_e (up k w)
  have s1 := abs_le.1 (spectral w k .i); have s2 := abs_le.1 (spectral w k .j)
  have s3 := abs_le.1 (spectral w k .a); have s4 := abs_le.1 (spectral w k .b)
  have D0 : 0 ≤ D := by positivity
  have key : ∀ l, |(((up k w).flatMap e).count l : ℝ) - T * er l| ≤ 3 * D := by
    intro l
    rw [abs_le]
    cases l <;> simp only [c1, c2, c3, c4, c5, er] <;> push_cast <;> constructor <;> linarith
  have len : |(((up k w).flatMap e).length : ℝ) - T * ZZ| ≤ 15 * D := by
    rw [length_sum]
    unfold ZZ
    rw [sumX, sumX]
    have k1 := abs_le.1 (key .z); have k2 := abs_le.1 (key .o); have k3 := abs_le.1 (key .u)
    have k4 := abs_le.1 (key .v); have k5 := abs_le.1 (key .d)
    rw [abs_le]; constructor <;> linarith
  have n1 := freq_le nu_pos nu_sum l
  have n0 := nu_pos l
  have e1 : T * er l = nu l * (T * ZZ) := by
    unfold nu; have := ZZ_pos; field_simp
  have k1 := key l
  rw [e1] at k1
  have m : |nu l * ((((up k w).flatMap e).length : ℝ) - T * ZZ)| ≤ 15 * D := by
    rw [abs_mul, abs_of_pos n0]
    calc nu l * _ ≤ 1 * (15 * D) := mul_le_mul n1 len (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have k1 := abs_le.1 k1; have m := abs_le.1 m
  rw [abs_le]; constructor <;> linarith

theorem peel_many (k : ℕ) : ∃ C : ℕ, ∀ w, Legal h w → ∃ r w' t, Legal h w' ∧
    r.length + t.length ≤ C ∧ w = r ++ up k w' ++ t := by
  induction k with
  | zero => exact ⟨0, fun w hw => ⟨[], w, [], hw, by simp, by simp [up]⟩⟩
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih
    refine ⟨34 + 17 * C, fun w hw => ?_⟩
    obtain ⟨r, w1, t, h1, h2, h3, rfl⟩ := A3_peelH w hw
    obtain ⟨r1, w', t1, h4, h5, rfl⟩ := hC w1 h1
    refine ⟨r ++ r1.flatMap h, w', t1.flatMap h ++ t, h4, ?_, by simp [up]⟩
    have a1 := flatMap_len_le h_le r1
    have a2 := flatMap_len_le h_le t1
    simp only [List.length_append]; omega

theorem freq_nu : Freq nu := by
  refine ⟨nu_pos, nu_sum, fun ε hε => ?_⟩
  obtain ⟨k₀, hk⟩ := small_pow (18 * (58 * 4)) ε hε
  obtain ⟨C, hC⟩ := peel_many k₀
  refine ⟨8 + 4 * C, fun w hw l => ?_⟩
  obtain ⟨r, v, t, hv, hr, ht, hwe⟩ := A4_peelE w hw
  obtain ⟨r1, w', t1, hw', hrt, hve⟩ := hC v hv
  set core := (up k₀ w').flatMap e with hcore
  have dec : w = (r ++ r1.flatMap e) ++ core ++ (t1.flatMap e ++ t) := by
    rw [hwe, hve]; simp [hcore]
  set R := r ++ r1.flatMap e
  set U := t1.flatMap e ++ t
  have lenRU : (R.length : ℝ) + U.length ≤ 8 + 4 * C := by
    have a1 := flatMap_len_le e_le r1
    have a2 := flatMap_len_le e_le t1
    have : R.length + U.length ≤ 8 + 4 * C := by
      simp only [R, U, List.length_append]; omega
    exact_mod_cast this
  have c0 := core_freq w' k₀ l
  rw [← hcore] at c0
  have small : 18 * (58 * (4 : ℝ) ^ k₀ * w'.length) ≤ ε * w.length := by
    have a1 := weight_ge w'
    have a2 : rho ^ k₀ * weight w' ≤ w.length := by
      have b1 : weight (up k₀ w') = rho ^ k₀ * weight w' := by
        clear * -
        induction k₀ with
        | zero => simp [up]
        | succ k ih => rw [up, weight_h, ih]; ring
      have b2 := weight_le (up k₀ w')
      have b3 := flatMap_len_ge (φ := HKS.e) (M := 1) (by intro l; cases l <;> decide) (up k₀ w')
      rw [← hcore] at b3
      have b4 : (up k₀ w').length ≤ w.length := by
        rw [dec]; simp only [List.length_append]; omega
      have : ((up k₀ w').length : ℝ) ≤ w.length := by exact_mod_cast b4
      linarith
    have a3 := four_rho k₀
    have a4 := hk k₀ le_rfl
    have p2 : (0 : ℝ) ≤ (2 / 5) ^ k₀ := by positivity
    have pr : 0 ≤ rho ^ k₀ := (pow_pos rho_pos _).le
    have wn : (0 : ℝ) ≤ w'.length := Nat.cast_nonneg _
    have wL : (0 : ℝ) ≤ w.length := Nat.cast_nonneg _
    calc 18 * (58 * (4 : ℝ) ^ k₀ * w'.length)
        ≤ 18 * (58 * ((2 / 5) ^ k₀ * rho ^ k₀) * w'.length) := by gcongr
      _ ≤ 18 * (58 * ((2 / 5) ^ k₀ * rho ^ k₀) * (4 * weight w')) := by gcongr; linarith
      _ = (18 * (58 * 4) * (2 / 5) ^ k₀) * (rho ^ k₀ * weight w') := by ring
      _ ≤ (18 * (58 * 4) * (2 / 5) ^ k₀) * w.length := by gcongr
      _ ≤ ε * w.length := by gcongr
  have n1 := freq_le nu_pos nu_sum l
  have n0 := nu_pos l
  have c0 := abs_le.1 c0
  have q1 : (R.count l : ℝ) ≤ R.length := by exact_mod_cast List.count_le_length
  have q2 : (U.count l : ℝ) ≤ U.length := by exact_mod_cast List.count_le_length
  have q3 : (0 : ℝ) ≤ R.count l := Nat.cast_nonneg _
  have q4 : (0 : ℝ) ≤ U.count l := Nat.cast_nonneg _
  have q5 : (0 : ℝ) ≤ R.length := Nat.cast_nonneg _
  have q6 : (0 : ℝ) ≤ U.length := Nat.cast_nonneg _
  have q7 : nu l * R.length ≤ R.length := by nlinarith
  have q8 : nu l * U.length ≤ U.length := by nlinarith
  have q9 : 0 ≤ nu l * R.length := by positivity
  have q10 : 0 ≤ nu l * U.length := by positivity
  have e1 : (w.count l : ℝ) = R.count l + core.count l + U.count l := by
    rw [dec]; simp only [List.count_append]; push_cast; ring
  have e2 : (w.length : ℝ) = R.length + core.length + U.length := by
    rw [dec]; simp only [List.length_append]; push_cast; ring
  have e3 : nu l * w.length = nu l * R.length + nu l * core.length + nu l * U.length := by
    rw [e2]; ring
  rw [abs_le, e1, e3]
  constructor <;> linarith

theorem E2_freq : ∃ ν, Freq ν := ⟨nu, freq_nu⟩

/-! ### The eigenvalue of a rule that keeps the language -/

theorem count_flat (f : Rule) (w : W) (c : X) :
    ((w.flatMap f).count c : ℝ) = ∑ l, (w.count l : ℝ) * ((f l).count c : ℝ) := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [List.flatMap_cons, List.count_append]
    push_cast
    rw [ih, sumX, sumX]
    cases l <;> simp <;> ring

theorem len_flat (f : Rule) (w : W) :
    ((w.flatMap f).length : ℝ) = ∑ l, (w.count l : ℝ) * ((f l).length : ℝ) := by
  induction w with
  | nil => simp
  | cons l w ih =>
    rw [List.flatMap_cons, List.length_append]
    push_cast
    rw [ih, sumX, sumX]
    cases l <;> simp <;> ring

theorem lin_err {ν : X → ℝ} {w : W} {δ : ℝ} (H : ∀ l, |(w.count l : ℝ) - ν l * w.length| ≤ δ)
    (g : X → ℝ) (g0 : ∀ l, 0 ≤ g l) :
    |∑ l, (w.count l : ℝ) * g l - (∑ l, ν l * g l) * w.length| ≤ δ * ∑ l, g l := by
  rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
  have : (w.count l : ℝ) * g l - ν l * g l * w.length = (w.count l - ν l * w.length) * g l := by ring
  rw [this, abs_mul, abs_of_nonneg (g0 l)]
  exact mul_le_mul_of_nonneg_right (H l) (g0 l)

theorem E3_eigen :
    ∀ ν f, Freq ν → Nonerasing f → Keeps f → Expands f → ∃ lam, Eigen f ν lam := by
  rintro ν f ⟨pos, sum, fr⟩ ne keep ⟨l0, hl0⟩
  let F : ℝ := ∑ l, ((f l).length : ℝ)
  have F0 : 0 ≤ F := Finset.sum_nonneg fun l _ => Nat.cast_nonneg _
  refine ⟨∑ l, ν l * ((f l).length : ℝ), ?_, fun c => ?_⟩
  · rw [← sum]
    apply Finset.sum_lt_sum
    · intro l _
      have : (1 : ℝ) ≤ (f l).length := by exact_mod_cast List.length_pos_iff.2 (ne l)
      nlinarith [pos l]
    · refine ⟨l0, Finset.mem_univ _, ?_⟩
      have : (1 : ℝ) < (f l0).length := by exact_mod_cast hl0
      nlinarith [pos l0]
  set lam := ∑ l, ν l * ((f l).length : ℝ)
  set Ac := ∑ l, ν l * ((f l).count c : ℝ)
  by_contra hne
  have dpos : 0 < |Ac - lam * ν c| := abs_pos.2 (sub_ne_zero.2 hne)
  set δ := |Ac - lam * ν c|
  let ε : ℝ := δ / (4 * (3 * F + 1))
  have ε0 : 0 < ε := by positivity
  obtain ⟨C, hC⟩ := fr ε ε0
  obtain ⟨n, hn⟩ := exists_nat_gt (C / ε)
  obtain ⟨w, hw, -, hlen⟩ := longPal (n + 1)
  have hN : (n : ℝ) + 1 ≤ w.length := by exact_mod_cast hlen
  have hN0 : (0 : ℝ) < w.length := by have : (0 : ℝ) ≤ n := Nat.cast_nonneg _; linarith
  have hCn : C ≤ ε * w.length := by
    rw [div_lt_iff₀ ε0] at hn; nlinarith
  set N : ℝ := (w.length : ℝ) with hNdef
  have H1 : ∀ l, |(w.count l : ℝ) - ν l * w.length| ≤ 2 * ε * N := by
    intro l; have := hC w hw l; linarith
  have B1 := lin_err H1 (fun l => ((f l).count c : ℝ)) (fun l => Nat.cast_nonneg _)
  have B2 := lin_err H1 (fun l => ((f l).length : ℝ)) (fun l => Nat.cast_nonneg _)
  rw [← count_flat] at B1
  rw [← len_flat] at B2
  have B3 := hC _ (keep w hw) c
  have g1 : ∑ l, ((f l).count c : ℝ) ≤ F :=
    Finset.sum_le_sum fun l _ => by exact_mod_cast List.count_le_length
  have g2 : ((w.flatMap f).length : ℝ) ≤ F * N := by
    rw [len_flat]
    simp only [F]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ => ?_
    have : (w.count l : ℝ) ≤ N := by simp only [N]; exact_mod_cast List.count_le_length
    have : (0 : ℝ) ≤ (f l).length := Nat.cast_nonneg _
    nlinarith
  have B1' : |((w.flatMap f).count c : ℝ) - Ac * N| ≤ 2 * ε * N * F :=
    B1.trans (mul_le_mul_of_nonneg_left g1 (by positivity))
  have B2' : |((w.flatMap f).length : ℝ) - lam * N| ≤ 2 * ε * N * F := B2
  have νc := freq_le pos sum c
  have νp := pos c
  have B4 : |ν c * (((w.flatMap f).length : ℝ) - lam * N)| ≤ 2 * ε * N * F := by
    rw [abs_mul, abs_of_pos νp]
    calc ν c * _ ≤ 1 * (2 * ε * N * F) := mul_le_mul νc B2' (abs_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have g3 : ε * ((w.flatMap f).length : ℝ) ≤ ε * (F * N) := mul_le_mul_of_nonneg_left g2 ε0.le
  have fin : |(Ac - lam * ν c) * N| ≤ (5 * F + 1) * ε * N := by
    have B1 := abs_le.1 B1'; have B4 := abs_le.1 B4; have B3 := abs_le.1 B3
    rw [abs_le]; constructor <;> nlinarith
  rw [abs_mul, abs_of_pos hN0] at fin
  have fin' : δ ≤ (5 * F + 1) * ε := le_of_mul_le_mul_right fin hN0
  have : (5 * F + 1) * ε < δ := by
    simp only [ε]
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith
  linarith

/-! ### Growth of iterates -/

theorem it_eigen {f : Rule} {ν : X → ℝ} {lam : ℝ} (E : Eigen f ν lam) (m : ℕ) (c : X) :
    ∑ l, ν l * ((it f m l).count c : ℝ) = lam ^ m * ν c := by
  induction m generalizing c with
  | zero => rw [sumX]; cases c <;> simp [it]
  | succ m ih =>
    simp only [iterSucc, count_flat, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ l', ∑ l, ν l * (((it f m l).count l' : ℝ) * ((f l').count c : ℝ))
        = ∑ l', (∑ l, ν l * ((it f m l).count l' : ℝ)) * ((f l').count c : ℝ) := by
          refine Finset.sum_congr rfl fun l' _ => ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ => by ring
      _ = lam ^ m * ∑ l', ν l' * ((f l').count c : ℝ) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l' _ => by rw [ih]; ring
      _ = _ := by rw [E.2 c, pow_succ]; ring

theorem it_len_eigen {f : Rule} {ν : X → ℝ} {lam : ℝ} (E : Eigen f ν lam) (m : ℕ) :
    ∑ l, ν l * ((it f m l).length : ℝ) = lam ^ m * ∑ c, ν c := by
  simp only [length_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => it_eigen E m c

theorem corr_succ' (f : Rule) (p : W) (m : ℕ) :
    corr f p (m + 1) = p.flatMap (it f m) ++ corr f p m := by
  induction m with
  | zero => simp [corr, it]
  | succ m ih =>
    conv_lhs => rw [corr, ih, List.flatMap_append]
    have : (p.flatMap (it f m)).flatMap f = p.flatMap (it f (m + 1)) := by
      rw [List.flatMap_assoc]; congr 1; funext l; rw [iterSucc]
    rw [this, List.append_assoc]; rfl

theorem E4_growth :
    ∀ ν f p lam, (∀ l, 0 < ν l) → Eigen f ν lam →
      ∃ C : ℝ, ∀ m, (∀ l, ((it f m l).length : ℝ) ≤ C * lam ^ m) ∧
        ((corr f p m).length : ℝ) ≤ C * lam ^ m := by
  intro ν f p lam pos E
  have l1 : 1 < lam := E.1
  set V := ∑ c, ν c
  have V0 : 0 < V := Finset.sum_pos (fun l _ => pos l) ⟨.z, Finset.mem_univ _⟩
  let C1 : ℝ := ∑ l, V / ν l
  have C10 : 0 ≤ C1 := Finset.sum_nonneg fun l _ => (div_pos V0 (pos l)).le
  have a1 : ∀ m l, ((it f m l).length : ℝ) ≤ C1 * lam ^ m := by
    intro m l
    have pm : 0 < lam ^ m := pow_pos (by linarith) m
    have h1 : ν l * ((it f m l).length : ℝ) ≤ lam ^ m * V := by
      rw [← it_len_eigen E m]
      exact Finset.single_le_sum (f := fun l => ν l * ((it f m l).length : ℝ))
        (fun i _ => mul_nonneg (pos i).le (Nat.cast_nonneg _)) (Finset.mem_univ l)
    have h2 : V / ν l ≤ C1 := Finset.single_le_sum (f := fun l => V / ν l)
      (fun i _ => (div_pos V0 (pos i)).le) (Finset.mem_univ l)
    calc ((it f m l).length : ℝ) ≤ V / ν l * lam ^ m := by
          rw [div_mul_eq_mul_div, le_div_iff₀ (pos l)]; linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 pm.le
  have a2 : ∀ m (w : W), ((w.flatMap (it f m)).length : ℝ) ≤ w.length * (C1 * lam ^ m) := by
    intro m w
    induction w with
    | nil => simp
    | cons l w ih =>
      have := a1 m l
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      push_cast; linarith
  let C2 : ℝ := p.length * C1 / (lam - 1)
  have C20 : 0 ≤ C2 := div_nonneg (mul_nonneg (Nat.cast_nonneg _) C10) (by linarith)
  have a3 : ∀ m, ((corr f p m).length : ℝ) ≤ C2 * lam ^ m := by
    intro m
    induction m with
    | zero => simp [corr]; exact C20
    | succ m ih =>
      rw [corr_succ', List.length_append]
      push_cast
      have := a2 m p
      have e : C2 * lam ^ (m + 1) = C2 * lam ^ m + p.length * (C1 * lam ^ m) := by
        simp only [C2]
        have : lam - 1 ≠ 0 := by linarith
        field_simp; ring
      linarith
  refine ⟨C1 + C2, fun m => ⟨fun l => ?_, ?_⟩⟩
  · have := a1 m l; have : 0 ≤ C2 * lam ^ m := by positivity
    linarith
  · have := a3 m; have : 0 ≤ C1 * lam ^ m := by positivity
    linarith

end HKS.Proof

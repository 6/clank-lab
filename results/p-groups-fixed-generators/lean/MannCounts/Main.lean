import MannCounts.Chain

/-! # The asymptotic statement -/

namespace Mann

open Filter Topology

section
variable {p : ℕ} [Fact p.Prime] {d : ℕ}

/-- The lower bound for one choice of the parameters. -/
theorem finite_lower (hd : 2 ≤ d) {n K q r e : ℕ} (hK : 1 ≤ K) (hn : K + 1 ≤ n)
    (ha : q + r + S p d n ≤ S p d (n + 1)) (hb : e + d ≤ q) (hc : q ≤ S p d n)
    (hS : ∀ j ≤ K, d * S p d (n + j) ≤ S p d (n + j + 1) + e) :
    p ^ (∑ i ∈ Finset.Ico 1 K, q * ((d - 1) * i * q - e)) ≤
      numNormal (p ^ (S p d n + K * q + r)) d := by
  let s : ℕ → ℕ := fun i => if i = 0 then q + r else q
  let c : ℕ → ℕ := fun i => if i = 0 then 0 else q * ((d - 1) * i * q - e)
  have hqs : ∀ i, q ≤ s i := fun i => by dsimp only [s]; split_ifs <;> omega
  have hsum : ∀ i, 1 ≤ i → ∑ j ∈ Finset.range i, s j = i * q + r := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => simp [s]
    | succ i hi ih =>
      rw [Finset.sum_range_succ, ih]
      have : s i = q := by simp only [s]; rw [ite_eq_right (by omega)]
      rw [this]; ring
  have h := chain_count (p := p) (d := d) (by omega) hn (s := s) (c := c)
    (by simp only [s, ite_true]; omega) (by
      intro i hi
      have h1 := hS (i + 1) (by omega)
      have h2 := hqs i
      have h3 : s (i + 1) = q := by simp [s]
      have h4 : 2 * s i ≤ d * s i := Nat.mul_le_mul_right _ hd
      rw [h3]
      rw [← add_assoc] at h1
      have e1 : n + i + 1 + 1 = n + i + 2 := rfl
      rw [e1] at h1
      omega) (by
      intro i hi
      by_cases h0 : i = 0
      · subst h0
        have e1 : c 0 = 0 := by simp [c]
        have e2 : Nn p d n s 0 = S p d n := by simp [Nn]
        have e3 : s 0 = q + r := by simp [s]
        rw [e1, e2, zero_add]
        refine Nat.mul_le_mul_left _ ?_
        obtain ⟨f, rfl⟩ : ∃ f, d = f + 1 := ⟨d - 1, by omega⟩
        rw [e3, add_zero, Nat.add_sub_cancel]
        have : (f + 1) * S p (f + 1) n = f * S p (f + 1) n + S p (f + 1) n := by ring
        omega
      · have hs : s i = q := by simp [s, h0]
        have hci : c i = q * ((d - 1) * i * q - e) := by simp [c, h0]
        have hN : Nn p d n s i = S p d n + (i * q + r) := by rw [Nn, hsum i (by omega)]
        rw [hs, hci, hN, ← mul_add]
        refine Nat.mul_le_mul_left _ ?_
        have h1 := hS i (by omega)
        obtain ⟨f, hf⟩ : ∃ f, d = f + 1 := ⟨d - 1, by omega⟩
        have hf1 : 1 ≤ f := by omega
        have hdf : d - 1 = f := by omega
        rw [hdf]
        have h2 : q ≤ f * i * q := by
          have := Nat.mul_le_mul_right q (Nat.mul_le_mul hf1 (show 1 ≤ i by omega))
          simpa using this
        have h3 : f * (S p d n + (i * q + r)) = f * S p d n + f * i * q + f * r := by ring
        have h4 : S p d n ≤ f * S p d n := Nat.le_mul_of_pos_left _ hf1
        rw [h3]
        omega)
  have e1 : ∑ i ∈ Finset.range K, c i = ∑ i ∈ Finset.Ico 1 K, q * ((d - 1) * i * q - e) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp only [c, ite_true, zero_add]
    refine Finset.sum_congr rfl fun i hi => ?_
    have := (Finset.mem_Ico.1 hi).1
    rw [ite_eq_right (by omega)]
  have e2 : Nn p d n s K = S p d n + K * q + r := by rw [Nn, hsum K hK]; ring
  rwa [e1, e2] at h

/-- The exponent, as a real number. -/
theorem exponent_ge (hd : 2 ≤ d) {K q e : ℕ} (hK : 1 ≤ K) :
    ((d : ℝ) - 1) / 2 * (q : ℝ) ^ 2 * (K * (K - 1)) - K * q * e ≤
      ((∑ i ∈ Finset.Ico 1 K, q * ((d - 1) * i * q - e) : ℕ) : ℝ) := by
  have h1 : ∀ i, (q : ℝ) * (((d : ℝ) - 1) * i * q - e) ≤ ((q * ((d - 1) * i * q - e) : ℕ) : ℝ) := by
    intro i
    rw [Nat.cast_mul]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have : (((d - 1) * i * q : ℕ) : ℝ) = ((d : ℝ) - 1) * i * q := by
      push_cast [Nat.cast_sub (show 1 ≤ d by omega)]; ring
    rw [← this, sub_le_iff_le_add]
    exact_mod_cast le_tsub_add
  have h2 : ∀ K : ℕ, 1 ≤ K → ∑ i ∈ Finset.Ico 1 K, (q : ℝ) * (((d : ℝ) - 1) * i * q - e) =
      ((d : ℝ) - 1) / 2 * (q : ℝ) ^ 2 * (K * (K - 1)) - (K - 1) * q * e := by
    intro K hK
    induction K, hK using Nat.le_induction with
    | base => simp
    | succ K hK ih => rw [Finset.sum_Ico_succ_top hK, ih]; push_cast; ring
  rw [Nat.cast_sum]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => h1 i)
  rw [h2 K hK]
  have : (0 : ℝ) ≤ q * e := by positivity
  nlinarith

/-- `S (n+j) ≤ d^j (S n + 2)`. -/
theorem S_iter (hd : 2 ≤ d) (n j : ℕ) : S p d (n + j) + 2 ≤ d ^ j * (S p d n + 2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 := S_succ_le p d (by omega) (n + j)
    have h2 := Nat.mul_le_mul_left d ih
    have h3 : d ^ (j + 1) * (S p d n + 2) = d * (d ^ j * (S p d n + 2)) := by rw [pow_succ]; ring
    rw [h3, ← add_assoc]
    rw [mul_add] at h2
    omega

/-- For fixed `A` and all large `m`, admissible parameters exist. -/
theorem exists_params (hd : 2 ≤ d) {A : ℕ} (hA : 4 ≤ A) : ∀ᶠ m : ℕ in atTop,
    ∃ n q r : ℕ, S p d n + (4 * A * d) * q + r = m ∧ r < 4 * A * d ∧ A * S p d n ≤ m ∧
      (4 * A * d) + 1 ≤ n ∧ q + r + S p d n ≤ S p d (n + 1) ∧ m / (4 * A * d) ^ 2 + d ≤ q ∧
      q ≤ S p d n ∧
      ∀ j ≤ 4 * A * d, d * S p d (n + j) ≤ S p d (n + j + 1) + m / (4 * A * d) ^ 2 := by
  set K := 4 * A * d with hK
  have hK32 : 32 ≤ K := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 4 hA) hd; omega
  have hd0 : (0 : ℝ) < d := by positivity
  set η : ℝ := 1 / (K ^ 2 * d ^ K) with hη
  have hη0 : 0 < η := by
    have : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    positivity
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (S_growth p d hd hη0)
  obtain ⟨n2, hn2⟩ := S_unbounded p d hd (2 * K)
  let n1 := max (max n0 (K + 1)) n2
  filter_upwards [eventually_ge_atTop (A * S p d n1 + 8 * K * (d + 1))] with m hm
  obtain ⟨B, hB⟩ := S_unbounded p d hd (m + 1)
  classical
  have hP1 : A * S p d n1 ≤ m := by omega
  have hBn : ∀ n, A * S p d n ≤ m → n ≤ B := by
    intro n hn
    by_contra hlt
    have h1 := S_mono p d (show B ≤ n by omega)
    have h2 : S p d n ≤ A * S p d n := Nat.le_mul_of_pos_left _ (by omega)
    omega
  let n := Nat.findGreatest (fun n => A * S p d n ≤ m) B
  have hn : A * S p d n ≤ m := Nat.findGreatest_spec (P := fun n => A * S p d n ≤ m)
    (hBn n1 hP1) hP1
  have hnn1 : n1 ≤ n := Nat.le_findGreatest (hBn n1 hP1) hP1
  have hmax : m < A * S p d (n + 1) := by
    by_contra hc
    have h1 : A * S p d (n + 1) ≤ m := by omega
    have : n + 1 ≤ n := Nat.le_findGreatest (hBn _ h1) h1
    omega
  have hn0' : n0 ≤ n := by omega
  have hnK : K + 1 ≤ n := by omega
  have hS2 : 2 * K ≤ S p d n := hn2.trans (S_mono p d (by omega))
  have hSm : 4 * S p d n ≤ m := (Nat.mul_le_mul_right _ hA).trans hn
  set N := S p d n with hNdef
  let e := m / K ^ 2
  let q := (m - N) / K
  let r := (m - N) % K
  have hqr : K * q + r = m - N := Nat.div_add_mod _ _
  have hr : r < K := Nat.mod_lt _ (by omega)
  -- the size of `N`
  have hNd : m < A * d * (N + 1) := by
    have h1 := Nat.mul_le_mul_left A (S_succ_le p d (by omega) n)
    have h2 : A * (d * N + d) = A * d * (N + 1) := by ring
    rw [h2] at h1
    omega
  have h4q : 4 * q ≤ N := by
    have h1 : A * d * (4 * q) < A * d * (N + 1) := by
      have : A * d * (4 * q) = K * q := by rw [hK]; ring
      omega
    have := Nat.lt_of_mul_lt_mul_left h1
    omega
  have heK : K * (K * e) ≤ m := by
    have := Nat.mul_div_le m (K ^ 2)
    calc K * (K * e) = K ^ 2 * e := by ring
      _ ≤ m := this
  have he32 : 32 * (K * e) ≤ m := (Nat.mul_le_mul_right _ hK32).trans heK
  have heq : e + d ≤ q := by
    have h1 : K * (e + d) ≤ K * q := by
      have h2 : K * (e + d) = K * e + K * d := by ring
      have h3 : 8 * K * (d + 1) = 8 * (K * d) + 8 * K := by ring
      omega
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have hgrow : ∀ j ≤ K, d * S p d (n + j) ≤ S p d (n + j + 1) + e := by
    intro j hj
    have h1 := hn0 (n + j) (by omega)
    have h2 : η * S p d (n + j) ≤ (m : ℝ) / (K ^ 2 : ℕ) := by
      have h3 := S_iter (p := p) hd n j
      rw [← hNdef] at h3
      have h4 : S p d (n + j) ≤ d ^ K * m := by
        have h5 : d ^ j ≤ d ^ K := Nat.pow_le_pow_right (by omega) hj
        have h6 : N + 2 ≤ m := by omega
        have := Nat.mul_le_mul h5 h6
        omega
      have h5 : (S p d (n + j) : ℝ) ≤ (d : ℝ) ^ K * m := by exact_mod_cast h4
      have hK0 : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
      calc η * S p d (n + j) ≤ η * ((d : ℝ) ^ K * m) := by gcongr
        _ = _ := by rw [hη]; push_cast; field_simp
    by_contra hc
    have h3 : (e + 1 : ℕ) ≤ d * S p d (n + j) - S p d (n + j + 1) := by omega
    have h4 : ((e + 1 : ℕ) : ℝ) ≤ d * S p d (n + j) - S p d (n + j + 1) := by
      have h5 : e + 1 + S p d (n + j + 1) ≤ d * S p d (n + j) := by omega
      have : ((e + 1 : ℕ) : ℝ) + S p d (n + j + 1) ≤ d * S p d (n + j) := by exact_mod_cast h5
      linarith
    have h5 : (m : ℝ) / (K ^ 2 : ℕ) < ((e + 1 : ℕ) : ℝ) := by
      have := Nat.lt_floor_add_one ((m : ℝ) / (K ^ 2 : ℕ))
      rw [Nat.floor_div_eq_div] at this
      exact_mod_cast this
    have h6 : ((d : ℝ) - η) * S p d (n + j) = d * S p d (n + j) - η * S p d (n + j) := by ring
    rw [h6] at h1
    linarith
  refine ⟨n, q, r, by omega, hr, hn, hnK, ?_, heq, by omega, hgrow⟩
  have h1 := hgrow 0 (by omega)
  rw [add_zero, ← hNdef] at h1
  have h2 : 2 * N ≤ d * N := Nat.mul_le_mul_right _ hd
  omega

/-- The real estimate behind the lower bound. -/
theorem real_estimate {d A K q r e N m ε : ℝ} (hd2 : 2 ≤ d) (hε : 0 < ε) (hAε : 4 * d / ε ≤ A)
    (hA0' : 4 ≤ A) (hKR : A ≤ K) (hm0 : 0 < m) (hN : 0 ≤ N) (hr : 0 ≤ r) (he : 0 ≤ e)
    (b1 : A * N ≤ m) (b2 : N + K * q + r = m) (b3 : r ≤ K) (b4 : A * K ≤ m) (b5 : e * A ≤ m) :
    ((d - 1) / 2 - ε) * m ^ 2 ≤ (d - 1) / 2 * q ^ 2 * (K * (K - 1)) - K * q * e := by
  have hK0 : 0 < K := by linarith
  have hA1 : 0 < A := by linarith
  obtain ⟨x, hx⟩ : ∃ x, x = K * q := ⟨_, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, a = 1 / A := ⟨_, rfl⟩
  have ha0 : 0 < a := by rw [ha]; positivity
  have ha1 : a ≤ 1 / 4 := by rw [ha]; exact one_div_le_one_div_of_le (by norm_num) hA0'
  have c1 : N ≤ a * m := by rw [ha, one_div, inv_mul_eq_div, le_div_iff₀ hA1]; linarith
  have c2 : K ≤ a * m := by rw [ha, one_div, inv_mul_eq_div, le_div_iff₀ hA1]; linarith
  have c3 : e ≤ a * m := by rw [ha, one_div, inv_mul_eq_div, le_div_iff₀ hA1]; linarith
  have c4 : (1 - 2 * a) * m ≤ x := by rw [hx]; linarith
  have c5 : x ≤ m := by rw [hx]; linarith
  have c6 : (1 - 4 * a) * m ^ 2 ≤ x ^ 2 := by
    have h10 : 0 ≤ (1 - 2 * a) * m := mul_nonneg (by linarith) hm0.le
    have h11 := pow_le_pow_left₀ h10 c4 2
    have h12 : 0 ≤ a ^ 2 * m ^ 2 := by positivity
    have h13 : ((1 - 2 * a) * m) ^ 2 = (1 - 4 * a) * m ^ 2 + 4 * (a ^ 2 * m ^ 2) := by ring
    linarith
  have c7 : 1 / K ≤ a := by rw [ha]; exact one_div_le_one_div_of_le hA1 hKR
  have c8 : q ^ 2 * (K * (K - 1)) = x ^ 2 * (1 - 1 / K) := by
    rw [hx]; field_simp
  have c9 : (1 - 5 * a) * m ^ 2 ≤ x ^ 2 * (1 - 1 / K) := by
    have h10 : x ^ 2 * (1 - a) ≤ x ^ 2 * (1 - 1 / K) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h11 : (1 - 4 * a) * m ^ 2 * (1 - a) ≤ x ^ 2 * (1 - a) :=
      mul_le_mul_of_nonneg_right c6 (by linarith)
    have h12 : 0 ≤ a ^ 2 * m ^ 2 := by positivity
    have h13 : (1 - 4 * a) * m ^ 2 * (1 - a) = (1 - 5 * a) * m ^ 2 + 4 * (a ^ 2 * m ^ 2) := by ring
    linarith
  have c10 : x * e ≤ a * m ^ 2 := by
    calc x * e ≤ m * (a * m) := mul_le_mul c5 c3 he hm0.le
      _ = _ := by ring
  have c11 : 4 * d * a ≤ ε := by
    rw [div_le_iff₀ hε] at hAε
    rw [ha, mul_one_div, div_le_iff₀ hA1]; linarith
  have c12 : (d - 1) / 2 * ((1 - 5 * a) * m ^ 2) ≤ (d - 1) / 2 * (x ^ 2 * (1 - 1 / K)) :=
    mul_le_mul_of_nonneg_left c9 (by linarith)
  have c13 : ((d - 1) / 2 - ε) * m ^ 2 ≤ ((d - 1) / 2 - 4 * d * a) * m ^ 2 :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [mul_assoc ((d - 1) / 2), c8, ← hx]
  have c14 : 0 ≤ a * m ^ 2 * d := by positivity
  have c15 : 0 ≤ a * m ^ 2 := by positivity
  have c16 : (d - 1) / 2 * ((1 - 5 * a) * m ^ 2) =
      (d - 1) / 2 * m ^ 2 - 5 / 2 * (a * m ^ 2 * d) + 5 / 2 * (a * m ^ 2) := by ring
  have c17 : ((d - 1) / 2 - 4 * d * a) * m ^ 2 = (d - 1) / 2 * m ^ 2 - 4 * (a * m ^ 2 * d) := by
    ring
  linarith

/-- **Lower bound**, asymptotic form. -/
theorem numNormal_lower (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ m : ℕ in atTop,
    ∃ c : ℕ, p ^ c ≤ numNormal (p ^ m) d ∧ (((d : ℝ) - 1) / 2 - ε) * (m : ℝ) ^ 2 ≤ c := by
  obtain ⟨A0, hA0⟩ := exists_nat_ge (4 * d / ε)
  let A := max A0 4
  have hA4 : 4 ≤ A := le_max_right _ _
  have hAε : 4 * d / ε ≤ A := hA0.trans (by exact_mod_cast le_max_left _ _)
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * A * d := ⟨_, rfl⟩
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  filter_upwards [exists_params (p := p) hd hA4, eventually_ge_atTop (A * K + 1)] with m hm hmA
  rw [← hK] at hm
  obtain ⟨n, q, r, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hm
  have hKA : A ≤ K := by
    calc A = A * 1 := (mul_one A).symm
      _ ≤ A * (4 * d) := Nat.mul_le_mul_left _ (by omega)
      _ = K := by rw [hK]; ring
  have hK1 : 1 ≤ K := by omega
  have h9 := finite_lower hd hK1 h4 h5 h6 h7 h8
  rw [h1] at h9
  refine ⟨_, h9, le_trans ?_ (exponent_ge hd hK1)⟩
  set e := m / K ^ 2
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hA0' : (4 : ℝ) ≤ A := by exact_mod_cast hA4
  have hKR : (A : ℝ) ≤ K := by exact_mod_cast hKA
  have b5 : e * A ≤ m := by
    have h10 : K ^ 2 * e ≤ m := Nat.mul_div_le m (K ^ 2)
    have h11 : e * A ≤ K ^ 2 * e := by
      have : A ≤ K ^ 2 := hKA.trans (Nat.le_self_pow (by norm_num) K)
      rw [mul_comm]; exact Nat.mul_le_mul_right _ this
    exact h11.trans h10
  exact real_estimate (A := A) (r := r) (N := S p d n) hd2 hε hAε hA0' hKR hm0 (by positivity)
    (by positivity) (by positivity) (by exact_mod_cast h3) (by exact_mod_cast h1)
    (by exact_mod_cast h2.le) (by exact_mod_cast (by omega : A * K ≤ m)) (by exact_mod_cast b5)

end

/-- The two counting statements about normal subgroups of the free group from which the claim
follows. Both fields are proved below, in `inputs`. -/
structure Inputs : Prop where
  /-- At most `p^{d m + (d-1) m(m-1)/2}` normal subgroups of index `p^m`. -/
  upper : ∀ p d : ℕ, p.Prime → 2 ≤ d → ∀ m : ℕ,
    numNormal (p ^ m) d ≤ p ^ (d * m + (d - 1) * (∑ i ∈ Finset.range m, i))
  /-- At least `p^{((d-1)/2 - ε) m^2}` normal subgroups of index `p^m`, for large `m`. -/
  lower : ∀ p d : ℕ, p.Prime → 2 ≤ d → ∀ ε : ℝ, 0 < ε → ∀ᶠ m : ℕ in atTop,
    ∃ c : ℕ, p ^ c ≤ numNormal (p ^ m) d ∧ (((d : ℝ) - 1) / 2 - ε) * (m : ℝ) ^ 2 ≤ c

theorem main_of_inputs (I : Inputs) : Claim := by
  intro p d hp hd
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨M, hM⟩ := eventually_atTop.1 (I.lower p d hp hd (ε / 4) (by positivity))
  obtain ⟨B, hB⟩ := exists_nat_ge (4 * d / ε)
  refine ⟨max (max M B) 1, fun m hm => ?_⟩
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm0 : (0 : ℝ) < m := by linarith
  have hdm : (d : ℝ) * m ≤ ε / 4 * (m : ℝ) ^ 2 := by
    have h1 : 4 * d / ε ≤ m := hB.trans (by exact_mod_cast (by omega : B ≤ m))
    rw [div_le_iff₀ hε] at h1
    nlinarith
  obtain ⟨c, hc1, hc2⟩ := hM m (by omega)
  have hpm : 0 < p ^ m := pow_pos hp.pos m
  have h1 : p ^ c ≤ numGroups (p ^ m) d * (p ^ m) ^ d := hc1.trans (numNormal_le hpm)
  have h2 := (numGroups_le (d := d) hpm).trans (I.upper p d hp hd m)
  have hpos : 0 < numGroups (p ^ m) d := by
    by_contra h0
    have h0' : numGroups (p ^ m) d = 0 := by omega
    rw [h0', zero_mul] at h1
    exact absurd h1 (not_le.2 (pow_pos hp.pos c))
  have hposR : (0 : ℝ) < numGroups (p ^ m) d := by exact_mod_cast hpos
  set L := Real.logb p (numGroups (p ^ m) d) with hL
  have h3 : (c : ℝ) ≤ L + d * m := by
    have h4 : ((p : ℝ) ^ c) ≤ numGroups (p ^ m) d * (p : ℝ) ^ (d * m) := by
      have : p ^ c ≤ numGroups (p ^ m) d * p ^ (d * m) := by rwa [mul_comm d m, pow_mul]
      exact_mod_cast this
    have h5 := Real.logb_le_logb_of_le hp1 (by positivity) h4
    rw [Real.logb_mul hposR.ne' (by positivity), Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one hp1] at h5
    push_cast at h5
    linarith
  have h4 : L ≤ d * m + (d - 1) / 2 * (m : ℝ) ^ 2 := by
    have h5 : (numGroups (p ^ m) d : ℝ) ≤ (p : ℝ) ^ (d * m + (d - 1) * (∑ i ∈ Finset.range m, i)) := by
      exact_mod_cast h2
    have h6 := Real.logb_le_logb_of_le hp1 hposR h5
    rw [Real.logb_pow, Real.logb_self_eq_one hp1, mul_one] at h6
    refine h6.trans ?_
    have h7 : (∑ i ∈ Finset.range m, i) * 2 ≤ m ^ 2 := by
      rw [Finset.sum_range_id_mul_two, sq]; exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h8 : ((∑ i ∈ Finset.range m, i : ℕ) : ℝ) * 2 ≤ (m : ℝ) ^ 2 := by exact_mod_cast h7
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
    nlinarith
  have hm2 : (0 : ℝ) < (m : ℝ) ^ 2 := by positivity
  rw [Real.dist_eq, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hm2]
    nlinarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hm2]
    nlinarith

theorem inputs : Inputs where
  upper p d hp hd m := numNormal_upper hp (by omega) m
  lower p d hp hd ε hε := by
    have : Fact p.Prime := ⟨hp⟩
    exact numNormal_lower hd hε

/-- **Mann's Question 6.** For every prime `p` and `d ≥ 2`, the number `f(p^m,d)` of groups of
order `p^m` generated by `d` elements satisfies `log_p f(p^m,d) / m^2 → (d-1)/2`. -/
theorem mann_question_six : Claim := main_of_inputs inputs

end Mann

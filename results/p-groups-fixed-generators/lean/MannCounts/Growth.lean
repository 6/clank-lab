import MannCounts.Identity
import MannCounts.Rank

/-! # The layers of the dimension series: `n δ_n ~ d^n`, and `|F:D_{n+1}|` against `|F:D_n|^d` -/

namespace Mann

open PowerSeries Filter Topology

/-- `X d/dX`. -/
noncomputable def th (f : ℤ⟦X⟧) : ℤ⟦X⟧ := X * PowerSeries.derivative f

theorem coeff_th (f : ℤ⟦X⟧) (n : ℕ) : coeff n (th f) = n * coeff n f := by
  rcases n with _ | n
  · simp [th]
  · rw [th, coeff_succ_X_mul, PowerSeries.coeff_derivative]; push_cast; ring

theorem th_mul (f g : ℤ⟦X⟧) : th (f * g) = th f * g + f * th g := by
  simp only [th, Derivation.leibniz, smul_eq_mul]; ring

theorem th_one : th 1 = 0 := by simp [th]

/-- `m X^m / (1 - X^m)`. -/
noncomputable def G (m : ℕ) : ℤ⟦X⟧ := PowerSeries.mk fun n => if m ∣ n ∧ n ≠ 0 then (m : ℤ) else 0

theorem G_spec {m : ℕ} (hm : 1 ≤ m) : (1 - X ^ m) * G m = (m : ℤ⟦X⟧) * X ^ m := by
  ext n
  have hc : (m : ℤ⟦X⟧) = C (m : ℤ) := by simp
  rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', hc, coeff_C_mul, coeff_X_pow, G, coeff_mk]
  by_cases h1 : m ≤ n
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
    simp only [h1, ite_true, Nat.add_sub_cancel_left, coeff_mk,
      Nat.dvd_add_right (dvd_refl m)]
    by_cases hj : j = 0
    · subst hj; simp; omega
    · have h2 : m + j ≠ 0 := by omega
      have h3 : m + j ≠ m := by omega
      simp [hj]
  · have h2 : ¬ (m ∣ n ∧ n ≠ 0) := fun ⟨h, h0⟩ => h1 (Nat.le_of_dvd (by omega) h)
    have h3 : n ≠ m := by omega
    simp [h1, h2, h3]

theorem th_one_sub {m : ℕ} (hm : 1 ≤ m) : th (1 - X ^ m) = -((1 - X ^ m) * G m) := by
  rw [G_spec hm]
  ext n
  have hc : (m : ℤ⟦X⟧) = C (m : ℤ) := by simp
  rw [coeff_th, map_neg, hc, coeff_C_mul, map_sub, coeff_X_pow, coeff_one]
  by_cases h1 : n = m
  · subst h1
    have : n ≠ 0 := by omega
    simp [this]
  · by_cases h2 : n = 0
    · subst h2; simp; omega
    · simp [h1, h2]

theorem cyc_mul (p w : ℕ) : (1 - X ^ w) * (cyc p w : ℤ⟦X⟧) = 1 - X ^ (p * w) := by
  have h1 : (cyc p w : ℤ⟦X⟧) = ∑ e ∈ Finset.range p, (X ^ w) ^ e := by
    rw [cyc, Finset.sum_range]
    simp only [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum, map_pow]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, ← pow_mul, mul_comm]
  rw [h1, mul_neg_geom_sum, ← pow_mul, mul_comm w]

theorem th_cyc {p w : ℕ} (hp : 1 ≤ p) (hw : 1 ≤ w) :
    th (cyc p w : ℤ⟦X⟧) = (cyc p w : ℤ⟦X⟧) * (G w - G (p * w)) := by
  have hne : (1 - X ^ w : ℤ⟦X⟧) ≠ 0 := by
    intro h
    have := congrArg (coeff 0) h
    rw [map_sub, coeff_X_pow] at this
    simp at this; omega
  apply mul_left_cancel₀ hne
  have h1 := congrArg th (cyc_mul p w)
  rw [th_mul, th_one_sub hw, th_one_sub (Nat.mul_pos hp hw), ← cyc_mul p w] at h1
  linear_combination h1

theorem th_pow {f L : ℤ⟦X⟧} (h : th f = f * L) (e : ℕ) : th (f ^ e) = f ^ e * (e * L) := by
  induction e with
  | zero => simp [th_one]
  | succ e ih => rw [pow_succ, th_mul, ih, h]; push_cast; ring

theorem th_prod {s : Finset ℕ} {f L : ℕ → ℤ⟦X⟧} (h : ∀ w ∈ s, th (f w) = f w * L w) :
    th (∏ w ∈ s, f w) = (∏ w ∈ s, f w) * ∑ w ∈ s, L w := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [th_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, th_mul,
      h a (Finset.mem_insert_self _ _), ih fun w hw => h w (Finset.mem_insert_of_mem hw)]
    ring

/-- Taking logarithmic derivatives in Jennings' identity. -/
theorem layer_identity {p d : ℕ} (hp : 1 ≤ p) {δ : ℕ → ℕ}
    (hJ : ∀ N n, n ≤ N → (∏ w ∈ Finset.Ico 1 (N + 1), cyc p w ^ δ w).coeff n = (d : ℤ) ^ n)
    (n : ℕ) (hn : 1 ≤ n) :
    ∑ w ∈ Finset.Ico 1 (n + 1), (δ w : ℤ) *
      ((if w ∣ n then (w : ℤ) else 0) - (if p * w ∣ n then ((p * w : ℕ) : ℤ) else 0)) =
        (d : ℤ) ^ n := by
  set P : ℤ⟦X⟧ := ∏ w ∈ Finset.Ico 1 (n + 1), (cyc p w : ℤ⟦X⟧) ^ δ w with hP
  set L : ℤ⟦X⟧ := ∑ w ∈ Finset.Ico 1 (n + 1), (δ w : ℤ⟦X⟧) * (G w - G (p * w)) with hL
  have h1 : th P = P * L := th_prod fun w hw => th_pow (th_cyc hp (Finset.mem_Ico.1 hw).1) _
  have hPc : ∀ m ≤ n, coeff m P = (d : ℤ) ^ m := by
    intro m hm
    rw [← hJ n m hm, ← Polynomial.coeff_coe, hP]
    congr 1
    simp only [← Polynomial.coeToPowerSeries.ringHom_apply, map_prod, map_pow]
  have h2 : ∀ m ≤ n, ∑ q ∈ Finset.HasAntidiagonal.antidiagonal m, (d : ℤ) ^ q.1 * coeff q.2 L = m * (d : ℤ) ^ m := by
    intro m hm
    have := congrArg (coeff m) h1
    rw [coeff_th, hPc m hm, coeff_mul] at this
    rw [this]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [hPc q.1 (by have := Finset.HasAntidiagonal.mem_antidiagonal.1 hq; omega)]
  have h3 : coeff n L = (d : ℤ) ^ n := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e1 := h2 (m + 1) le_rfl
    have e2 := h2 m (by omega)
    rw [Finset.Nat.sum_antidiagonal_succ] at e1
    simp only [pow_zero, one_mul, pow_succ] at e1
    have e3 : ∑ q ∈ Finset.HasAntidiagonal.antidiagonal m, (d : ℤ) ^ q.1 * d * coeff q.2 L =
        d * ∑ q ∈ Finset.HasAntidiagonal.antidiagonal m, (d : ℤ) ^ q.1 * coeff q.2 L := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by ring
    rw [e3, e2] at e1
    push_cast at e1
    rw [pow_succ]
    linear_combination e1
  rw [← h3, hL, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  have hc : (δ w : ℤ⟦X⟧) = C (δ w : ℤ) := by simp
  have hn0 : n ≠ 0 := by omega
  rw [hc, coeff_C_mul, map_sub, G, G, coeff_mk, coeff_mk]
  simp [hn0]

/-- The two-sided estimate `|n δ_n - d^n| ≤ n S(n/2+1)`. -/
theorem layer_bound {p d : ℕ} (hp : 2 ≤ p) {δ S : ℕ → ℕ}
    (hJ : ∀ N n, n ≤ N → (∏ w ∈ Finset.Ico 1 (N + 1), cyc p w ^ δ w).coeff n = (d : ℤ) ^ n)
    (hS1 : S 1 = 0) (hS : ∀ n, 1 ≤ n → S (n + 1) = S n + δ n) (n : ℕ) (hn : 1 ≤ n) :
    |(n : ℤ) * δ n - (d : ℤ) ^ n| ≤ n * S (n / 2 + 1) := by
  have hSsum : ∀ m, (S (m + 1) : ℤ) = ∑ w ∈ Finset.Ico 1 (m + 1), (δ w : ℤ) := by
    intro m
    induction m with
    | zero => simp [hS1]
    | succ m ih => rw [Finset.sum_Ico_succ_top (by omega), ← ih, hS _ (by omega)]; push_cast; ring
  have h := layer_identity (by omega) hJ n hn
  simp only [mul_sub, Finset.sum_sub_distrib] at h
  rw [Finset.sum_Ico_succ_top (by omega)] at h
  simp only [dvd_refl, ite_true] at h
  have half : ∀ (f : ℕ → ℤ) (N : ℕ), (∀ w, 0 ≤ f w ∧ f w ≤ n * δ w) →
      (∀ w, 1 ≤ w → w < N → n / 2 < w → f w = 0) →
      0 ≤ ∑ w ∈ Finset.Ico 1 N, f w ∧ ∑ w ∈ Finset.Ico 1 N, f w ≤ n * S (n / 2 + 1) := by
    intro f N hf h0
    refine ⟨Finset.sum_nonneg fun w _ => (hf w).1, ?_⟩
    rw [hSsum, Finset.mul_sum]
    calc ∑ w ∈ Finset.Ico 1 N, f w
        = ∑ w ∈ (Finset.Ico 1 N).filter (· ≤ n / 2), f w := by
          refine (Finset.sum_filter_of_ne fun w hw hne => ?_).symm
          by_contra hlt
          exact hne (h0 w (Finset.mem_Ico.1 hw).1 (Finset.mem_Ico.1 hw).2 (by omega))
      _ ≤ ∑ w ∈ Finset.Ico 1 (n / 2 + 1), f w := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun w _ _ => (hf w).1
          intro w hw
          simp only [Finset.mem_filter, Finset.mem_Ico] at hw ⊢
          omega
      _ ≤ _ := Finset.sum_le_sum fun w _ => (hf w).2
  have hbd : ∀ (m w : ℕ), 0 ≤ (δ w : ℤ) * (if m ∣ n then (m : ℤ) else 0) ∧
      (δ w : ℤ) * (if m ∣ n then (m : ℤ) else 0) ≤ n * δ w := by
    intro m w
    split_ifs with hm
    · refine ⟨by positivity, ?_⟩
      have : (m : ℤ) ≤ n := by exact_mod_cast Nat.le_of_dvd hn hm
      rw [mul_comm]; exact mul_le_mul_of_nonneg_right this (by positivity)
    · simp; positivity
  have hhalf : ∀ w j, 2 ≤ j → 1 ≤ w → j * w ∣ n → w ≤ n / 2 := by
    intro w j hj hw hd
    have h1 := Nat.le_of_dvd hn hd
    have h2 := Nat.mul_le_mul_right w hj
    omega
  have h1 := half (fun w => (δ w : ℤ) * (if w ∣ n then (w : ℤ) else 0)) n (fun w => hbd w w) (by
    intro w hw1 hwn hw
    split_ifs with hd
    · obtain ⟨j, rfl⟩ := hd
      exfalso
      have hj : 2 ≤ j := by
        rcases j with _ | _ | j
        · omega
        · omega
        · omega
      exact absurd (hhalf w j hj hw1 ⟨1, by ring⟩) (by omega)
    · simp)
  have h2 := half (fun w => (δ w : ℤ) * (if p * w ∣ n then ((p * w : ℕ) : ℤ) else 0)) (n + 1)
    (fun w => hbd (p * w) w) (by
    intro w hw1 hwn hw
    split_ifs with hd
    · exact absurd (hhalf w p hp hw1 hd) (by omega)
    · simp)
  rw [abs_le]
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, h]

/-! ### Limits -/

theorem layer_tendsto {p d : ℕ} (hp : 2 ≤ p) (hd : 2 ≤ d) {δ S : ℕ → ℕ}
    (hJ : ∀ N n, n ≤ N → (∏ w ∈ Finset.Ico 1 (N + 1), cyc p w ^ δ w).coeff n = (d : ℤ) ^ n)
    (hS1 : S 1 = 0) (hS : ∀ n, 1 ≤ n → S (n + 1) = S n + δ n) (hSle : ∀ n, S n ≤ 2 * d ^ n) :
    Tendsto (fun n : ℕ => (n : ℝ) * δ n / (d : ℝ) ^ n) atTop (𝓝 1) := by
  have hd0 : (0 : ℝ) < d := by positivity
  have h1 : ∀ n : ℕ, 1 ≤ n → |(n : ℝ) * δ n / (d : ℝ) ^ n - 1| ≤ 4 * d * (((n / 2 : ℕ) : ℝ) + 1) * (1 / d) ^ (n / 2) := by
    intro n hn
    have h2 := layer_bound hp hJ hS1 hS n hn
    have h3 : |(n : ℝ) * δ n - (d : ℝ) ^ n| ≤ n * S (n / 2 + 1) := by exact_mod_cast h2
    have h4 : (S (n / 2 + 1) : ℝ) ≤ 2 * (d : ℝ) ^ (n / 2 + 1) := by exact_mod_cast hSle _
    have hdn : (0 : ℝ) < (d : ℝ) ^ n := by positivity
    have e1 : (n : ℝ) * δ n / (d : ℝ) ^ n - 1 = ((n : ℝ) * δ n - (d : ℝ) ^ n) / (d : ℝ) ^ n := by
      field_simp
    rw [e1, abs_div, abs_of_pos hdn, div_le_iff₀ hdn]
    have h5 : (d : ℝ) ^ (n / 2) * (d : ℝ) ^ (n / 2) ≤ (d : ℝ) ^ n := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ d)) (by omega)
    have h6 : (n : ℝ) ≤ 2 * (((n / 2 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (by omega : n ≤ 2 * (n / 2 + 1))
    have h7 : (0 : ℝ) < (d : ℝ) ^ (n / 2) := by positivity
    have h8 : (d : ℝ) ^ (n / 2) ≤ (1 / d) ^ (n / 2) * (d : ℝ) ^ n := by
      rw [one_div, inv_pow, inv_mul_eq_div, le_div_iff₀ h7]; exact h5
    calc |(n : ℝ) * δ n - (d : ℝ) ^ n| ≤ n * S (n / 2 + 1) := h3
      _ ≤ (2 * (((n / 2 : ℕ) : ℝ) + 1)) * (2 * (d : ℝ) ^ (n / 2 + 1)) := by gcongr
      _ = 4 * d * (((n / 2 : ℕ) : ℝ) + 1) * (d : ℝ) ^ (n / 2) := by rw [pow_succ]; ring
      _ ≤ 4 * d * (((n / 2 : ℕ) : ℝ) + 1) * ((1 / d) ^ (n / 2) * (d : ℝ) ^ n) := by gcongr
      _ = _ := by ring
  have hr : |(1 / d : ℝ)| < 1 := by
    rw [abs_of_pos (by positivity), div_lt_one hd0]; exact_mod_cast (by omega : 1 < d)
  have h2 : Tendsto (fun j : ℕ => 4 * d * ((j : ℝ) + 1) * (1 / d : ℝ) ^ j) atTop (𝓝 0) := by
    have a1 := tendsto_self_mul_const_pow_of_abs_lt_one hr
    have a2 := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr
    have := (a1.add a2).const_mul (4 * (d : ℝ))
    simp only [add_zero, mul_zero] at this
    refine this.congr fun j => by ring
  have hhalf : Tendsto (fun n : ℕ => n / 2) atTop atTop :=
    Nat.tendsto_div_const_atTop (by norm_num)
  have h3 := h2.comp hhalf
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h3
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact h1 n hn

theorem layer_ratio {d : ℕ} (hd : 2 ≤ d) {δ : ℕ → ℕ}
    (h : Tendsto (fun n : ℕ => (n : ℝ) * δ n / (d : ℝ) ^ n) atTop (𝓝 1)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ((d : ℝ) - η) * δ n ≤ δ (n + 1) := by
  have hd0 : (0 : ℝ) < d := by positivity
  have h1 : Tendsto (fun n : ℕ => (((n + 1 : ℕ) : ℝ) * δ (n + 1) / (d : ℝ) ^ (n + 1)) *
      ((n : ℝ) / (n + 1)) * d) atTop (𝓝 (1 * 1 * d)) :=
    ((h.comp (tendsto_add_atTop_nat 1)).mul (tendsto_natCast_div_add_atTop 1)).mul_const _
  have h2 := h.const_mul ((d : ℝ) - η)
  have h3 := h2.eventually_lt h1 (by linarith)
  filter_upwards [h3, eventually_ge_atTop 1] with n hn hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hdn : (0 : ℝ) < (d : ℝ) ^ n := by positivity
  have e1 : (((n + 1 : ℕ) : ℝ) * δ (n + 1) / (d : ℝ) ^ (n + 1)) * ((n : ℝ) / (n + 1)) * d =
      δ (n + 1) * (n / (d : ℝ) ^ n) := by
    push_cast; rw [pow_succ]; field_simp
  have e2 : ((d : ℝ) - η) * (n * δ n / (d : ℝ) ^ n) = ((d : ℝ) - η) * δ n * (n / (d : ℝ) ^ n) := by
    ring
  rw [e1, e2] at hn
  exact (lt_of_mul_lt_mul_right hn (by positivity)).le

theorem sum_ratio {d : ℕ} (hd : 2 ≤ d) {δ S : ℕ → ℕ}
    (h : Tendsto (fun n : ℕ => (n : ℝ) * δ n / (d : ℝ) ^ n) atTop (𝓝 1))
    (hS : ∀ n, 1 ≤ n → S (n + 1) = S n + δ n) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ((d : ℝ) - η) * S n ≤ S (n + 1) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  set θ := min (η / 2) (1 / 2) with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ η / 2 := min_le_left _ _
  have hθ2 : θ ≤ 1 / 2 := min_le_right _ _
  set l : ℝ := d - 1 - θ with hl
  have hl0 : 0 < l := by linarith
  have hpos : ∀ᶠ n : ℕ in atTop, 1 ≤ δ n := by
    filter_upwards [h.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn
    by_contra hc
    have : δ n = 0 := by omega
    simp [this] at hn
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((layer_ratio hd h hθ0).and hpos)
  let j0 := N + 1
  have hS' : ∀ n, 1 ≤ n → (S (n + 1) : ℝ) = S n + δ n := fun n hn => by exact_mod_cast hS n hn
  have h1 : ∀ i, l * (S (j0 + i) - S j0 : ℝ) ≤ δ (j0 + i) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      have a := (hN (j0 + i) (by omega)).1
      rw [← add_assoc, hS' _ (by omega)]
      have : l * (S (j0 + i) + δ (j0 + i) - S j0 : ℝ) =
        l * (S (j0 + i) - S j0 : ℝ) + l * δ (j0 + i) := by ring
      rw [this]
      have : ((d : ℝ) - θ) * δ (j0 + i) = δ (j0 + i) + l * δ (j0 + i) := by rw [hl]; ring
      linarith
  have h2 : ∀ i, i ≤ S (j0 + i) := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      have a := (hN (j0 + i) (by omega)).2
      rw [← add_assoc, hS _ (by omega)]; omega
  obtain ⟨M, hM⟩ := exists_nat_ge (l * S j0 / θ)
  filter_upwards [eventually_ge_atTop (j0 + M)] with n hn
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show j0 ≤ n by omega)
  have a := h1 i
  have b : (M : ℝ) ≤ S (j0 + i) := by exact_mod_cast (show M ≤ i by omega).trans (h2 i)
  have c : l * S j0 ≤ θ * S (j0 + i) := by
    rw [div_le_iff₀ hθ0] at hM
    nlinarith
  rw [hS' _ (by omega)]
  have e : ((d : ℝ) - η) * S (j0 + i) = S (j0 + i) + (l + θ - η) * S (j0 + i) := by rw [hl]; ring
  have f : (0 : ℝ) ≤ S (j0 + i) := by positivity
  rw [e]
  nlinarith

/-! ### The free group -/

section free
variable (p : ℕ) [Fact p.Prime] (d : ℕ)

theorem S_succ_le (hd : 1 ≤ d) (n : ℕ) : S p d (n + 1) ≤ d * S p d n + d := by
  have hp : p.Prime := Fact.out
  have h1 := (rank_bound hp hd (FreeGroup.closure_range_of (Fin d)) _ (D p d n) (S_spec p d n))
  have h2 : star p (D p d n) ≤ D p d (n + 1) := by
    refine star_le (dimS_commutator _ n) fun t ht => ?_
    rcases n with _ | n
    · rw [D, dimS_one]; trivial
    · refine dimS_anti _ ?_ (dimS_pow _ p ht)
      have := Nat.mul_le_mul_right (n + 1) hp.two_le
      omega
  have h3 := Subgroup.relIndex_le_of_le_left h2 h1.1
  rw [D_relIndex] at h3
  have h4 := (Nat.pow_le_pow_iff_right hp.one_lt).1 (h3.trans h1.2)
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h4
  have : (e + 1) * S p (e + 1) n = e * S p (e + 1) n + S p (e + 1) n := by ring
  omega

theorem S_zero : S p d 0 = 0 := Nat.le_zero.1 ((S_mono p d (Nat.zero_le 1)).trans (S_one p d).le)

theorem S_le (hd : 2 ≤ d) (n : ℕ) : S p d n ≤ 2 * d ^ n := by
  have key : ∀ n, S p d n + 2 ≤ 2 * d ^ n := by
    intro n
    induction n with
    | zero => simp [S_zero]
    | succ n ih =>
      have h1 := S_succ_le p d (by omega) n
      have h2 := Nat.mul_le_mul_left d ih
      rw [pow_succ]
      nlinarith
  have := key n; omega

/-- **Growth of the dimension series.** -/
theorem S_growth (hd : 2 ≤ d) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n : ℕ in atTop, ((d : ℝ) - η) * S p d n ≤ S p d (n + 1) := by
  have hp : p.Prime := Fact.out
  have hS : ∀ n, 1 ≤ n → S p d (n + 1) = S p d n + (S p d (n + 1) - S p d n) := fun n _ =>
    (Nat.add_sub_cancel' (S_mono p d (Nat.le_succ n))).symm
  exact sum_ratio hd (layer_tendsto hp.two_le hd (jennings p d) (S_one p d) hS (S_le p d hd)) hS hη

theorem S_unbounded (hd : 2 ≤ d) (B : ℕ) : ∃ n, B ≤ S p d n := by
  have hp : p.Prime := Fact.out
  have hS : ∀ n, 1 ≤ n → S p d (n + 1) = S p d n + (S p d (n + 1) - S p d n) := fun n _ =>
    (Nat.add_sub_cancel' (S_mono p d (Nat.le_succ n))).symm
  have h := layer_tendsto hp.two_le hd (jennings p d) (S_one p d) hS (S_le p d hd)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h.eventually (lt_mem_nhds (show (0 : ℝ) < 1 by norm_num)))
  have h2 : ∀ i, i ≤ S p d (N + i) := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      have h3 := hN (N + i) (by omega)
      have h4 : S p d (N + i + 1) - S p d (N + i) ≠ 0 := by
        intro h0
        simp [h0] at h3
      rw [← add_assoc]; omega
  exact ⟨N + B, h2 B⟩

end free

end Mann

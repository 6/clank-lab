import NBody.Forward

/-!
# The costs are paid, and the forward theorem
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096

namespace NBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology ENNReal

variable [Setting]

local notation "δ" => Setting.d

variable {ι : Type} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i} {A B C M L v : ℝ}

/-- The conclusion of the coverage theorem. -/
def Covered (hm : ∀ i, 0 < m i) (A M L E K : ℝ) : Prop :=
  ∀ (v : ℝ) (q u : Config ι), Function.Injective q →
      Seen hm A M L v q u → ∀ i j k : ι, i ≠ j → i ≠ k → j ≠ k → ‖q j - q i‖ ≤ E * len v →
      (∀ b, Tight A v q i b → b = j) → (∀ b, Tight A v q j b → b = i) →
      ∃ μ : Matching ι, μ.i = i ∧ μ.j = j ∧ μ.k = k ∧
        (∀ ρ D : ℝ, ‖q j - q i‖ ≤ ρ → len v ≤ D →
          ‖q k - (massesAt hm i j).center (q i) (q j)‖ ≤ E * D →
            μ.chart hm (q,u) ∈ μ.region hm K v (K*ρ) (K*D)) ∧
        ENNReal.ofReal ‖u k - (massesAt hm i j).center (u i) (u j)‖ ≤
          ENNReal.ofReal (K*v) * μ.gain v (μ.chart hm (q,u)).1

/-- A state of negative binding energy pays for the work of the third body. -/
lemma work_le_total {K E F R : ℝ} {J : ℕ} {q u : Config ι} (hc : Covered hm A M L E K)
    (hK : 1 ≤ K) (hA : 1 ≤ A) (hAE : A ≤ E) (hE2 : 2 ≤ E) (hLR : 4 * L ≤ R) {w : ℝ} (hw : 0 ≤ w)
    (hwF : w * K ≤ F)
    (hJ : R*v < 2^J * len v) (hq : Function.Injective q) (hs : Seen hm A M L v q u) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hrad : (massesAt hm i j).hardRadius ≤ A/2)
    (hb : binding hm q u i j ≤ -(v^2/2)) :
    ENNReal.ofReal w * ENNReal.ofReal (workTerm hm i j k v q u) ≤ total hm K E F R v J (q,u) := by
  classical
  have hv : 0 < v := by linarith [hs.one]
  have hl := len_pos hv
  have hx := (massesAt hm i j).hard_bound hv hb
  have ht : Tight A v q i j := ⟨hij, hx.trans_lt (by
    refine mul_lt_mul_of_pos_right ?_ hl
    linarith)⟩
  obtain ⟨g₁,g₂⟩ := ht.alone hs.safe
  have hAl : A * len v ≤ E * len v := by gcongr
  let c := (massesAt hm i j).center (q i) (q j)
  have hy₁ : len v ≤ ‖q k - c‖ := (le_mul_of_one_le_left hl.le hA).trans
    (hs.safe.exterior hv hij hrad hb ⟨k,hik,hjk⟩)
  have hy₂ : ‖q k - c‖ ≤ R * v := by
    refine (center_size _ q i j k).trans ?_
    calc
      _ ≤ 4 * (L * v) := by linarith [hs.size]
      _ = 4 * L * v := by ring
      _ ≤ R * v := by gcongr
  obtain ⟨n,hn,hnR,hny,hyn⟩ := exists_shell hv hy₁ hy₂ hJ
  have hD := shell_pos hv n
  obtain ⟨μ,-,-,-,h₁,h₂⟩ := hc v q u hq hs i j k hij hik hjk (ht.2.le.trans hAl) g₁ g₂
  have hreg := h₁ (E * len v) (shell v n) (ht.2.le.trans hAl) (le_shell hv n)
    (hyn.trans (by gcongr))
  refine le_trans ?_ (shell_le_total hn hnR (q,u))
  have hr : 0 ≤ len v^2 / v^2 * shell v n ^ (-(α+3)) := by
    have := Real.rpow_nonneg hD.le (-(α+3))
    positivity
  have hwt : workTerm hm i j k v q u ≤
      (len v^2 / v^2 * shell v n ^ (-(α+3))) * ‖u k - (massesAt hm i j).center (u i) (u j)‖ := by
    have hp : ‖q k - c‖ ^ (-(α+3)) ≤ shell v n ^ (-(α+3)) :=
      Real.rpow_le_rpow_of_nonpos hD hny (by linarith [α_pos])
    unfold workTerm
    calc
      _ = (len v^2 / v^2) * ‖q k - c‖ ^ (-(α+3)) *
          ‖u k - (massesAt hm i j).center (u i) (u j)‖ := by
        simp only [c]
        field_simp
      _ ≤ _ := by gcongr
  calc
    _ ≤ ENNReal.ofReal w * (ENNReal.ofReal (len v^2 / v^2 * shell v n ^ (-(α+3))) *
        (ENNReal.ofReal (K*v) * μ.gain v (μ.chart hm (q,u)).1)) := by
      refine mul_le_mul_right ((ENNReal.ofReal_le_ofReal hwt).trans ?_) _
      rw [ENNReal.ofReal_mul hr]
      exact mul_le_mul_right h₂ _
    _ = ENNReal.ofReal (w * K * rate v (shell v n)) * μ.gain v (μ.chart hm (q,u)).1 := by
      rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hw, ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      unfold rate
      ring
    _ ≤ _ := by
      refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) (gain_le_cells hreg)
      exact mul_le_mul_of_nonneg_right hwF (rate_nonneg hv.le hD.le)

/-- A close triple pays at the rate `v/ℓ(v)`. -/
lemma triple_le_total {K E F R : ℝ} {J : ℕ} {q u : Config ι} (hc : Covered hm A M L E K)
    (hA : 1 ≤ A) (hE : 4*A + 12 ≤ E) (hR : 1 ≤ R) (hJ : 0 < J)
    (hq : Function.Injective q) (hs : Seen hm A M L v q u) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hd : diameter q i j k ≤ enlarged A v) :
    ENNReal.ofReal (F * (v / len v)) ≤ total hm K E F R v J (q,u) := by
  have hv : 0 < v := by linarith [hs.one]
  have hl := len_pos hv
  have hen : enlarged A v = (2*A+6) * len v := by unfold enlarged; ring
  rw [hen] at hd
  obtain ⟨a,b,c,hab,hac,hbc,h₁,h₂,g₁,g₂⟩ := select_pair hs.safe (by gcongr; linarith) hij hik hjk hd
  have hE' : (2*A+6) * len v ≤ E * len v := by gcongr; linarith
  obtain ⟨μ,-,-,-,h,-⟩ := hc v q u hq hs a b c hab hac hbc (h₁.trans hE') g₁ g₂
  have hz : shell v 0 = len v := by simp [shell]
  have hreg := h (E * len v) (shell v 0) (h₁.trans hE') (le_shell hv 0) (by
    refine (center_far _ _ _ _).trans ((add_le_add h₂ h₁).trans ?_)
    rw [hz, ← add_mul]
    gcongr
    linarith)
  have hlv : shell v 0 ≤ R * v := by
    rw [hz]
    exact (len_le_one hs.one).trans (one_le_mul_of_one_le_of_one_le hR hs.one)
  refine le_trans ?_ (shell_le_total hJ hlv (q,u))
  rw [hz, rate_first hv]
  refine le_mul_of_one_le_right bot_le ?_
  rw [hz] at hreg
  exact (μ.one_le_gain v hv _).trans (gain_le_cells hreg)

variable [DecidableEq ι]

/-- **Payment.** Every stopped motion pays at least one. -/
theorem payment_total {K E F R T : ℝ} {J : ℕ} {q u : ℝ → Config ι} (hp : Parameters hm A B C)
    (hc : Covered hm A M L E K) (hK : 1 ≤ K) (hE : 4*A + 12 ≤ E)
    (hLR : 4 * L ≤ R) (hR : 1 ≤ R) (hF : ∀ i j, workFactor hm i j * K ≤ F) (hCF : C ≤ F)
    (hJ : R*v < 2^J * len v) (hv : 0 < v)
    (hst : Stopped hm A B v T q u) (hs : ∀ t ∈ Icc 0 T, Seen hm A M L v (q t) (u t))
    (hpay : Payment hm A C v T q u) :
    1 ≤ ∫⁻ t in Icc 0 T, total hm K E F R v J (q t,u t) := by
  have hA : 1 ≤ A := by linarith [hp.size]
  have hC := hp.speed
  have hl := len_pos hv
  obtain ⟨i,j,k,hij,hik,hjk,⟨a,ha,hb,hw⟩ | ⟨hd,hdi⟩⟩ := hpay
  · have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left ha.1
    have hwf : 0 ≤ workFactor hm i j := by
      have := (massesAt hm i j).total_pos
      have h₂ : 0 ≤ ∑ k : Others i j, m k := Finset.sum_nonneg fun k _ => (hm k).le
      unfold workFactor
      positivity
    refine hw.trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_mono' measurableSet_Icc fun t ht => ?_).trans (lintegral_mono_set hsub)
    exact work_le_total hc hK hA (by linarith) (by linarith) hLR hwf (hF i j) hJ
      (hst.regular.free t (hsub ht)) (hs t (hsub ht)) hij hik hjk (hp.large i j).2.1 (hb t ht)
  · have hJ0 : 0 < J := by
      rcases Nat.eq_zero_or_pos J with rfl | h
      · exfalso
        have h₁ := (hs 0 (left_mem_Icc.mpr hst.length)).one
        have h₂ := len_le_one h₁
        have h₃ := one_le_mul_of_one_le_of_one_le hR h₁
        simp only [pow_zero, one_mul] at hJ
        linarith
      · exact h
    have hdp := hp.duration_pos hv
    have hsub : Icc (T - duration C v) T ⊆ Icc 0 T := Icc_subset_Icc_left (by linarith)
    have h₁ : ∫⁻ _t in Icc (T - duration C v) T, ENNReal.ofReal (F * (v / len v)) ≤
        ∫⁻ t in Icc 0 T, total hm K E F R v J (q t,u t) := by
      refine (setLIntegral_mono' measurableSet_Icc fun t ht => ?_).trans (lintegral_mono_set hsub)
      exact triple_le_total hc hA hE hR hJ0 (hst.regular.free t (hsub ht)) (hs t (hsub ht))
        hij hik hjk (hdi t ht)
    refine le_trans ?_ h₁
    rw [setLIntegral_const, Real.volume_Icc, sub_sub_cancel, ← ENNReal.ofReal_mul (by
      have : 0 ≤ F := hC.le.trans hCF
      positivity), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have : F * (v / len v) * duration C v = F / C := by
      unfold duration
      field_simp
    rw [this, one_le_div hC]
    exact hCF

/-- Scales `v = 2^(n+1)`. -/
def speedScale (n : ℕ) : ℝ := 2^(n+1)

lemma one_lt_speedScale (n : ℕ) : 1 < speedScale n := one_lt_pow₀ one_lt_two (Nat.succ_ne_zero n)

lemma speedScale_top : Tendsto speedScale atTop atTop :=
  (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp (tendsto_add_atTop_nat 1)

/-- A linear number of shells suffices. -/
lemma exists_count (R : ℝ) : ∃ a b : ℕ, ∀ n, R * speedScale n <
    2^(a + b*(n+1)) * len (speedScale n) := by
  obtain ⟨a,ha⟩ := pow_unbounded_of_one_lt R (one_lt_two (α := ℝ))
  obtain ⟨b,hb⟩ := exists_nat_ge (1 + 2/α)
  refine ⟨a,b,fun n => ?_⟩
  have h1 := one_lt_speedScale n
  have h0 : 0 < speedScale n := by linarith
  have hl := len_pos h0
  have h₁ : speedScale n ≤ 2^(b*(n+1)) * len (speedScale n) := by
    have h₂ : (2:ℝ)^(b*(n+1)) = speedScale n ^ (b:ℝ) := by
      rw [Real.rpow_natCast, speedScale, ← pow_mul, mul_comm]
    rw [h₂, len, ← Real.rpow_add h0]
    nth_rw 1 [← Real.rpow_one (speedScale n)]
    exact Real.rpow_le_rpow_of_exponent_le h1.le (by linarith)
  calc
    _ < 2^a * speedScale n := by gcongr
    _ ≤ 2^a * (2^(b*(n+1)) * len (speedScale n)) := by gcongr
    _ = _ := by rw [pow_add]; ring

lemma shells_vanish {c e : ℝ} (he : e < 0) (a b : ℕ) :
    Tendsto (fun n : ℕ => c * (((a + b*(n+1) : ℕ) : ℝ) * speedScale n ^ e)) atTop (𝓝 0) := by
  have hr : |(2:ℝ)^e| < 1 := by
    rw [abs_of_pos (Real.rpow_pos_of_pos two_pos _)]
    exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two he
  have h₀ := tendsto_pow_atTop_nhds_zero_of_abs_lt_one hr
  have h₁ := tendsto_self_mul_const_pow_of_abs_lt_one hr
  have h := ((h₀.const_mul (a:ℝ)).add (h₁.const_mul (b:ℝ))).comp (tendsto_add_atTop_nat 1)
  have h' := h.const_mul c
  simp only [mul_zero, add_zero] at h'
  refine h'.congr fun n => ?_
  have : speedScale n ^ e = ((2:ℝ)^e)^(n+1) := by
    rw [speedScale, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_mul zero_le_two, mul_comm]
  simp only [Function.comp, this]
  push_cast
  ring

/-- **The forward theorem.** -/
theorem failure_null (hm : ∀ i, 0 < m i) (hN : 3 ≤ Fintype.card ι)
    (he : top (Fintype.card ι - 3) < 0) : volume (Failure m) = 0 := by
  obtain ⟨A,B,C,hp⟩ := parameters_exist hm
  obtain ⟨Q,hQ⟩ := exists_massBound m
  have hC := hp.speed
  have hA := hp.size
  refine global_of_costs hN hp fun M hM => ?_
  have hM0 : 0 ≤ M := by linarith
  have hM' : 0 ≤ sizeLimit M := by unfold sizeLimit; positivity
  have hL : 0 ≤ spanLimit M C := by unfold spanLimit; positivity
  let E := 4*A + 12
  let R := 4 * spanLimit M C + 1
  obtain ⟨K,hK,hc⟩ := coverage (E := E) hm hQ (by linarith : 1 ≤ A)
    (by simp only [E]; linarith) hM' hL
  obtain ⟨F,hF⟩ : ∃ F, C ≤ F ∧ ∀ i j, workFactor hm i j * K ≤ F :=
    ((eventually_ge_atTop C).and (eventually_all.mpr fun i => eventually_all.mpr fun j =>
      eventually_ge_atTop (workFactor hm i j * K))).exists
  obtain ⟨a,b,hab⟩ := exists_count R
  have hR : 1 ≤ R := by simp only [R]; linarith
  obtain ⟨c,-,hc'⟩ := total_integral hm hK (show 0 < E by simp only [E]; linarith)
    (show 0 ≤ F by linarith [hF.1]) hR
  refine ⟨speedScale, fun n => total hm K E F R (speedScale n) (a + b*(n+1)),
    fun n => (one_lt_speedScale n).le, speedScale_top, fun n => measurable_total hm _ _ _ _ _ _,
    ?_, ?_⟩
  · have h := ENNReal.tendsto_ofReal (shells_vanish (c := c) he a b)
    rw [ENNReal.ofReal_zero] at h
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
      fun n => hc' _ _ (one_lt_speedScale n)
  · intro n T q u hT hb hst hpay
    have h1 := one_lt_speedScale n
    exact payment_total hp hc hK le_rfl (by simp only [R]; linarith) hR hF.2 hF.1 (hab n)
      (by linarith) hst (hst.seen hp h1.le hM0 hT.2 hb) hpay

end NBody

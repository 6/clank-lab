import SurveyShape

/- The two published estimates used in the remarks are explicit hypotheses,
   never axioms. None of the six numbered results imports this file. -/
noncomputable section
open Set Filter
open scoped Topology
namespace KLPS

/-- KLPS (9), with the constant at the end of its proof. -/
def EstimateNine (q : ℕ) : Prop :=
  ∀ f : Fn, ContDiffOn ℝ q f I → Delta q f → ∀ n : ℕ, q < n →
    conDelta q n f ≤ (2 / (q.factorial : ℝ)) * free q n f

/-- The classical derivative estimate in KLPS §10 at order s. -/
def ClassicalEstimate (s : ℕ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ g : Fn, ContDiffOn ℝ s g I → ∀ m : ℕ, s < m →
    free 0 m g ≤ K / (m : ℝ)^s * free s m g

private lemma shifted {r q : ℕ} {f : Fn} (hf : ContDiffOn ℝ r f I) (h : q ≤ r) :
    ContDiffOn ℝ (↑(r-q) : WithTop ℕ∞) (D q f) I := by
  induction q with
  | zero => simpa [D] using hf
  | succ q ih =>
    rw [D, iteratedDerivWithin_succ]
    apply (ih (by omega)).derivWithin uniqueI
    exact_mod_cast (show r - (q+1) + 1 ≤ r - q by omega)

private lemma compose_D (f : Fn) (q s : ℕ) : D s (D q f) = D (q+s) f := by
  induction s with
  | zero => simp [D]
  | succ s ih =>
    simp only [D] at *
    rw [iteratedDerivWithin_succ, ih, ← Nat.add_assoc, iteratedDerivWithin_succ]

private lemma nonneg_error {m : ℕ} {test : Fn → Prop} {f : Fn} :
    0 ≤ sInf (bounds m test f) := by
  apply Real.sInf_nonneg
  rintro b ⟨_, _, _, hb⟩
  exact (abs_nonneg _).trans (hb 0 (by norm_num [I]))

/-- The upper estimate, in a form that still holds for zero denominator.
    At r = q only (9) is used. -/
private lemma sharp_upper {q r : ℕ} (hr : q ≤ r)
    (h9 : EstimateNine q) (hc : q < r → ClassicalEstimate (r-q)) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Fn, ContDiffOn ℝ r f I → Delta q f → ∀ n : ℕ, r < n →
      (n : ℝ)^(r-q) * conDelta q n f ≤ C * free r n f := by
  rcases hr.eq_or_lt with h | h
  · subst r
    refine ⟨2 / (q.factorial : ℝ), by positivity, ?_⟩
    intro f hf hd n hn
    simpa using h9 f hf hd n hn
  obtain ⟨K, hK, hclass⟩ := hc h
  let A := 2 / (q.factorial : ℝ)
  have ha : 0 < A := by unfold A; positivity
  refine ⟨((q : ℝ)+1)^(r-q) * (A*K), by positivity, ?_⟩
  intro f hf hd n hn
  have he := h9 f (hf.of_le (by exact_mod_cast hr)) hd n (by omega)
  have hb := hclass (D q f) (shifted hf hr) (n-q) (by omega)
  have h0 : free 0 (n-q) (D q f) = free q n f := by simp [free, D]
  have hs : free (r-q) (n-q) (D q f) = free r n f := by
    rw [free, compose_D, Nat.sub_sub, Nat.add_sub_of_le hr, free]
  rw [h0, hs] at hb
  have hm : (0 : ℝ) < ↑(n-q) := by exact_mod_cast (by omega : 0 < n-q)
  have hb' : (↑(n-q) : ℝ)^(r-q) * free q n f ≤ K * free r n f := by
    rw [div_mul_eq_mul_div] at hb
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp hb
  have hscale : (n : ℝ) ≤ (q+1 : ℝ) * ↑(n-q) := by
    have h1 : (1 : ℝ) ≤ ↑(n-q) := by exact_mod_cast (by omega : 1 ≤ n-q)
    rw [Nat.cast_sub (by omega : q ≤ n)] at h1 ⊢
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) q)]
  calc
    _ ≤ (((q : ℝ)+1) * ↑(n-q))^(r-q) * conDelta q n f :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hscale _) nonneg_error
    _ ≤ (((q : ℝ)+1) * ↑(n-q))^(r-q) * (A * free q n f) :=
      mul_le_mul_of_nonneg_left he (by positivity)
    _ = ((q : ℝ)+1)^(r-q) * (A * ((↑(n-q) : ℝ)^(r-q) * free q n f)) := by
      rw [mul_pow]; ring
    _ ≤ ((q : ℝ)+1)^(r-q) * (A * (K * free r n f)) := by gcongr
    _ = _ := by ring

/-- Sharpness, including the bound for the scaled ratio whenever defined. -/
theorem sharp_ratio_upper {q r : ℕ} (hq : 0 < q) (hr : q ≤ r)
    (h9 : ∀ j, 0 < j → EstimateNine j) (hc : ∀ s, 0 < s → ClassicalEstimate s) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Fn, ContDiffOn ℝ r f I → Delta q f → ∀ n : ℕ, r < n →
      (n : ℝ)^(r-q) * conDelta q n f ≤ C * free r n f ∧
      (0 < free r n f → (n : ℝ)^r * conDelta q n f / free r n f ≤ C * (n : ℝ)^q) := by
  obtain ⟨C, hp, hu⟩ := sharp_upper hr (h9 q hq) (fun h => hc _ (Nat.sub_pos_of_lt h))
  refine ⟨C, hp, ?_⟩
  intro f hf hd n hn
  have h := hu f hf hd n hn
  refine ⟨h, fun hpos => (div_le_iff₀ hpos).mpr ?_⟩
  have hs := mul_le_mul_of_nonneg_left h (pow_nonneg (Nat.cast_nonneg (α := ℝ) n) q)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hr] at hs
  rwa [mul_comm C, mul_assoc]

/-- The answer to printed Problem 6 is negative, even allowing f to vary. -/
theorem problem6_negative {q r : ℕ} (hq : 0 < q) (hr : q < r)
    (h9 : ∀ j, 0 < j → EstimateNine j) (hc : ∀ s, 0 < s → ClassicalEstimate s) :
    ∀ c : ℝ, 0 < c → ∃ N : ℕ, r < N ∧ ∀ n ≥ N, ∀ f : Fn,
      ContDiffOn ℝ r f I → Delta q f → conDelta q n f ≤ c * free r n f := by
  obtain ⟨C, _, hu⟩ := sharp_upper hr.le (h9 q hq) (fun _ => hc _ (Nat.sub_pos_of_lt hr))
  intro c hp
  obtain ⟨m, hm⟩ := exists_nat_gt (C / c)
  refine ⟨m+r+1, by omega, ?_⟩
  intro n hn f hf hd
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn' : (0 : ℝ) < n := zero_lt_one.trans_le h1
  have hs : C ≤ (n : ℝ)^(r-q) * c := by
    apply (div_le_iff₀ hp).mp
    exact hm.le.trans ((show (m : ℝ) ≤ n by exact_mod_cast (by omega : m ≤ n)).trans
      (le_self_pow₀ h1 (Nat.sub_pos_of_lt hr).ne'))
  apply le_of_mul_le_mul_left _ (pow_pos hn' (r-q))
  rw [← mul_assoc]
  exact (hu f hf hd n (by omega)).trans (mul_le_mul_of_nonneg_right hs nonneg_error)

private lemma smooth_of_polynomial_derivative {r : ℕ} {f : Fn}
    (hf : ContDiffOn ℝ r f I) (p : Poly) (hp : EqOn (D r f) (val p) I) :
    Smooth f := by
  induction r generalizing f with
  | zero =>
    simp only [D, iteratedDerivWithin_zero] at hp
    exact fun j => (smooth_val p j).congr hp
  | succ r ih =>
    have hd := ih (f := derivWithin f I)
      (hf.derivWithin uniqueI (by simp)) (by
        rwa [D, iteratedDerivWithin_succ'] at hp)
    intro j
    cases j with
    | zero => exact hf.of_le (by simp)
    | succ j =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin uniqueI]
      refine ⟨?_, ?_, hd j⟩
      · exact hf.differentiableOn (by simp)
      · simp

private lemma positive_error {r n : ℕ} {f : Fn} (hf : ContDiffOn ℝ r f I)
    (hnp : ∀ p : Poly, ¬ EqOn f (val p) I) (hn : r < n) : 0 < free r n f := by
  have ht : ContinuousOn (D r f) I := hf.continuousOn_iteratedDerivWithin le_rfl uniqueI
  let u : CI := ⟨_, continuousOn_iff_continuous_domRestrict.mp ht⟩
  have hu : ∀ x : ↥I, D r f x = u x := fun _ => rfl
  have hm := Nat.sub_pos_of_lt hn
  have hne : (competitors (n-r) (fun _ => True)).Nonempty :=
    ⟨_, 0, by simpa using hm, trivial,rfl⟩
  rw [free, error_distance (test := fun _ => True) hu hm trivial,
    ← Metric.infDist_pos_iff_notMem_closure hne, (free_closed hm).closure_eq]
  rintro ⟨p,_,_,he⟩
  have hp : EqOn (D r f) (val p) I := by
    intro x hx
    rw [hu ⟨x,hx⟩,← he]
    rfl
  obtain ⟨P,hP⟩ := poly_of_jet (smooth_of_polynomial_derivative hf p hp) r p hp
  exact hnp P hP

/-- Negative range of printed Problem 8. All denominators in the tail are positive. -/
theorem problem8_negative {q r : ℕ} (hq : 0 < q) (hr : q < r)
    (h9 : ∀ j, 0 < j → EstimateNine j) (hc : ∀ s, 0 < s → ClassicalEstimate s) :
    ∀ f : Fn, ContDiffOn ℝ r f I → Delta q f → (∀ p : Poly, ¬ EqOn f (val p) I) →
    (∀ n, r < n → 0 < free r n f) ∧
    Tendsto (fun n => conDelta q n f / free r n f) atTop (𝓝 0) := by
  intro f hf hd hnp
  refine ⟨fun _ hn => positive_error hf hnp hn, Metric.tendsto_atTop.mpr ?_⟩
  intro ε hε
  obtain ⟨N, hN, hu⟩ := problem6_negative hq hr h9 hc (ε/2) (by positivity)
  refine ⟨N, ?_⟩
  intro n hn
  have hp := positive_error hf hnp (hN.trans_le hn)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (show 0 ≤ conDelta q n f from nonneg_error) hp.le)]
  exact ((div_le_iff₀ hp).mpr (hu n hn f hf hd)).trans_lt (half_lt_self hε)

/-- The quotient for a polynomial is eventually undefined in the paper. -/
theorem polynomial_denominator : ∀ {f : Fn} (p : Poly), EqOn f (val p) I → ∀ r : ℕ,
    ∀ n > max r p.natDegree, free r n f = 0 := by
  intro f p hp r n hn
  apply le_antisymm _ nonneg_error
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro b ⟨_, _, _, hb⟩
    exact (abs_nonneg _).trans (hb 0 (by norm_num [I]))
  refine ⟨pd r p, deg_pd ((le_max_right _ _).trans_lt hn)
    ((le_max_left _ _).trans_lt hn), trivial, ?_⟩
  intro x hx
  have he : D r f x = val (pd r p) x := by
    rw [← D_val r p hx, D, D, iteratedDerivWithin_congr hp hx]
  simp [he]

/-- Positive range of printed Problem 8. The same degrees work for all
    1 ≤ r ≤ min k q, and n^(q-r) ≥ 1. No estimate is assumed here. -/
theorem problem8_positive (q : ℕ) (hq : 0 < q) :
    ∃ f : Fn, Smooth f ∧ Delta q f ∧ (∀ r n, r < n → 0 < free r n f) ∧
      ∃ B : ℕ → ℝ, (∀ r, 0 < B r) ∧ ∀ k : ℕ, ∃ n : ℕ, k + q < n ∧
        ∀ r ∈ Finset.Icc 1 (min k q),
          1 / B r ≤ (n : ℝ)^(q-r) / B r ∧
          (n : ℝ)^(q-r) / B r < conDelta q n f / free r n f := by
  obtain ⟨f,hf,hd,B,hB,h⟩ := simultaneous_survey q hq
  have hnp : ∀ p : Poly, ¬ EqOn f (val p) I := by
    intro p he
    obtain ⟨n,hn,hnr⟩ := h (p.natDegree + 1)
    have hz : conDelta q n f ≤ 0 := by
      rw [conDelta_eq_con hq]
      have hs := (delta_iff_shape hq (hf q)).mp hd
      have hs' : Shape q (val p) := by
        intro x hx
        rw [D, ← iteratedDerivWithin_congr he hx]
        exact hs x hx
      apply csInf_le
      · refine ⟨0, ?_⟩
        rintro b ⟨_, _, _, hb⟩
        exact (abs_nonneg _).trans (hb 0 (by norm_num [I]))
      refine ⟨p, by omega, hs', fun x hx => ?_⟩
      simp [he hx]
    have hh := hnr 1 (Finset.mem_Icc.mpr (by omega))
    rw [polynomial_denominator p he 1 n (by omega), mul_zero] at hh
    exact (mul_nonpos_of_nonneg_of_nonpos (hB 1).le
      (mul_nonpos_of_nonneg_of_nonpos (by positivity) hz)).not_gt hh
  refine ⟨f,hf,hd,fun _ _ hn => free_pos hf hnp hn,B,hB,?_⟩
  intro k
  obtain ⟨n,hn,hu⟩ := h k
  refine ⟨n,hn,?_⟩
  intro r hr
  obtain ⟨hr1,hr2⟩ := Finset.mem_Icc.mp hr
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hn0 := zero_lt_one.trans_le hn1
  refine ⟨div_le_div_of_nonneg_right (one_le_pow₀ hn1) (hB r).le, ?_⟩
  apply (div_lt_div_iff₀ (hB r) (free_pos hf hnp (by omega : r < n))).mpr
  apply lt_of_mul_lt_mul_left _ (pow_nonneg hn0.le r)
  have hh := hu r (Finset.mem_Icc.mpr ⟨hr1, by omega⟩)
  rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : r ≤ q)]
  convert hh using 1
  ring

end KLPS

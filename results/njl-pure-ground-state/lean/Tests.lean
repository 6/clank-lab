import Comparison

/-! Positive tests that detect the signs of the limiting means. -/
namespace NJL.Model
open Filter Topology Choquet
open scoped ComplexOrder
noncomputable section

section
variable {E : Type} [CStarAlgebra E] {φ : E →L[ℂ] ℂ}

/-- Test functions: continuous, contracting and at most |x|. -/
structure TestFunction (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  contract : ∀ x y, (f x - f y) ^ 2 ≤ (x - y) ^ 2
  small : ∀ x, |f x| ≤ |x|

theorem cfc_positive (h : φ ∈ stateSet E) {M : E} {f : ℝ → ℝ} (cont : Continuous f)
    (pos : ∀ x, 0 ≤ f x) : 0 ≤ (φ (cfc f M)).re := by
  have e : cfc f M = star (cfc (fun x => √(f x)) M) * cfc (fun x => √(f x)) M := by
    rw [(cfc_predicate (fun x => √(f x)) M).star_eq, ← cfc_mul (fun x => √(f x)) (fun x => √(f x)) M
      (cont.sqrt.continuousOn) (cont.sqrt.continuousOn)]
    exact cfc_congr fun x _ => (Real.mul_self_sqrt (pos x)).symm
  rw [e]
  exact (state_value h _).1

theorem square_cfc {M : E} (hM : IsSelfAdjoint M) {f : ℝ → ℝ} (cont : Continuous f) (c : ℝ) :
    star (cfc f M - (c:ℂ) • (1:E)) * (cfc f M - (c:ℂ) • 1) = cfc (fun x => (f x - c) * (f x - c)) M := by
  have e : cfc f M - (c:ℂ) • (1:E) = cfc (fun x => f x - c) M := by
    rw [cfc_sub f (fun _ => c) M cont.continuousOn continuousOn_const, cfc_const c M hM,
      Algebra.algebraMap_eq_smul_one, Complex.coe_smul]
  rw [e, (cfc_predicate (fun x => f x - c) M).star_eq]
  exact (cfc_mul (fun x => f x - c) (fun x => f x - c) M (cont.sub continuous_const).continuousOn
    (cont.sub continuous_const).continuousOn).symm

/-- A contraction of the mean fluctuates no more than the mean. -/
theorem test_size (h : φ ∈ stateSet E) {M : E} (hM : IsSelfAdjoint M) {f : ℝ → ℝ} (hf : TestFunction f)
    (m : ℝ) : size φ (cfc f M - (f m : ℂ) • 1) ≤ size φ (M - (m:ℂ) • 1) := by
  have e1 := square_cfc hM hf.cont (f m)
  have e2 := square_cfc hM continuous_id m
  rw [cfc_id ℝ M hM] at e2
  have c1 : Continuous fun x => (f x - f m) * (f x - f m) :=
    (hf.cont.sub continuous_const).mul (hf.cont.sub continuous_const)
  have c2 : Continuous fun x : ℝ => (id x - m) * (id x - m) :=
    (continuous_id.sub continuous_const).mul (continuous_id.sub continuous_const)
  have c3 : Continuous fun x : ℝ => (id x - m) * (id x - m) - (f x - f m) * (f x - f m) := c2.sub c1
  have p := cfc_positive h (M := M) c3 fun x => by
    have := hf.contract x m
    simp only [id]
    nlinarith
  rw [cfc_sub _ _ M c2.continuousOn c1.continuousOn, map_sub, Complex.sub_re] at p
  rw [size, size, e1, e2]
  linarith

theorem test_norm {M : E} {K : ℝ} (hK : ‖M‖ ≤ K) {f : ℝ → ℝ} (hf : TestFunction f) :
    ‖cfc f M‖ ≤ K := by
  have one : ‖(1:E)‖ ≤ 1 := norm_cube (star_one _) (by rw [mul_one, mul_one])
  refine norm_cfc_le ((norm_nonneg _).trans hK) fun x hx => ?_
  have := spectrum.norm_le_norm_mul_of_mem hx
  rw [Real.norm_eq_abs] at this ⊢
  exact (hf.small x).trans (this.trans ((mul_le_of_le_one_right (norm_nonneg _) one).trans hK))

/-- If Z is close to c in the state, its size is close to c². -/
theorem size_near {φ : ℕ → E →L[ℂ] ℂ} (h : ∀ n, φ n ∈ stateSet E) {Z : ℕ → E} {c : ℝ}
    (lim : Tendsto (fun n => size (φ n) (Z n - (c:ℂ) • 1)) atTop (𝓝 0)) :
    Tendsto (fun n => size (φ n) (Z n)) atTop (𝓝 (c ^ 2)) := by
  have r : Tendsto (fun n => (φ n (Z n - (c:ℂ) • 1)).re) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) (by simpa using lim.sqrt)
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans (Real.le_sqrt_of_sq_le ?_)
    exact size_first (h n) _
  have t := (lim.add (r.const_mul (2 * c))).add_const (c ^ 2)
  rw [mul_zero, zero_add, zero_add] at t
  refine t.congr fun n => ?_
  obtain ⟨R, hR⟩ : ∃ R, R = Z n - (c:ℂ) • (1:E) := ⟨_, rfl⟩
  have z : Z n = R + (c:ℂ) • 1 := by rw [hR, sub_add_cancel]
  rw [← hR, z]
  have e : star (R + (c:ℂ) • (1:E)) * (R + (c:ℂ) • 1) = star R * R + (c:ℂ) • star R + (c:ℂ) • R +
      ((c ^ 2 : ℝ) : ℂ) • 1 := by
    rw [star_add, star_smul, star_one, RCLike.star_def, Complex.conj_ofReal]
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add]
    push_cast
    module
  rw [size, size, e]
  simp only [map_add, map_smul, Frequency.state_star (h n), (h n).1, Complex.add_re, smul_eq_mul,
    Complex.re_ofReal_mul, RCLike.star_def, Complex.conj_re, Complex.one_re]
  ring
end

/-! ## Sharp means of the four fields -/

theorem mean_star {F : Site → CAR} (h : ∀ x, star (F x) = F x) (n : ℕ) : star (mean F n) = mean F n := by
  simp only [mean, star_smul, star_sum, h]
  congr 1
  simp

theorem mean_norm {F : Site → CAR} {M : ℝ} (h : ∀ x, ‖F x‖ ≤ M) (n : ℕ) : ‖mean F n‖ ≤ M := by
  have hM := (norm_nonneg _).trans (h 0)
  rw [mean, norm_smul, norm_inv, Complex.norm_natCast]
  have b := (norm_sum_le (cube n) F).trans (Finset.sum_le_sum fun x _ => h x)
  rw [Finset.sum_const, nsmul_eq_mul] at b
  rcases eq_or_ne ((cube n).card : ℝ) 0 with z | z
  · rw [z]; simpa using hM
  · calc _ ≤ ((cube n).card : ℝ)⁻¹ * ((cube n).card * M) :=
          mul_le_mul_of_nonneg_left b (by positivity)
      _ = M := inv_mul_cancel_left₀ z M

theorem cube_large : Tendsto (fun n : ℕ => ((cube n).card : ℝ)⁻¹) atTop (𝓝 0) := by
  refine tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
    (tendsto_atTop_mono (fun n => ?_) tendsto_id))
  rw [cube, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc]
  have : ((n:ℤ) + 1 - -(n:ℤ)).toNat = 2 * n + 1 := by omega
  rw [this]
  change n ≤ _
  nlinarith [Nat.le_self_pow (n := 3) (by norm_num) (2 * n + 1)]

/-- The cube means of an on-site bilinear commute asymptotically with every element. -/
theorem mean_central (B : Dirac) (T : Flavour) {K : ℝ} (hK : ∀ x, ‖bilinear B T x x‖ ≤ K) (A : CAR) :
    Tendsto (fun n => ‖A * mean (fun x => bilinear B T x x) n - mean (fun x => bilinear B T x x) n * A‖)
      atTop (𝓝 0) := by
  classical
  refine central_all (mean_norm hK) local_dense ?_ A
  rintro D ⟨s, hD⟩
  have far (x : Site) (hx : x ∉ s) : bilinear B T x x * D = D * bilinear B T x x := by
    rw [bilinear_eq]; exact quad_commute_far _ hx hD
  have lim := cube_large.mul_const ((s.card : ℝ) * (2 * K * ‖D‖))
  rw [zero_mul] at lim
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) lim
  have e := average_commutator (F := fun x => bilinear B T x x) far (cube n) ((cube n).card : ℂ)⁻¹
  have K0 := (norm_nonneg _).trans (hK 0)
  change ‖D * _ - _ * D‖ ≤ _
  rw [mean, e, norm_smul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have t (x : Site) : ‖D * bilinear B T x x - bilinear B T x x * D‖ ≤ 2 * K * ‖D‖ := by
    have h1 := norm_sub_le (D * bilinear B T x x) (bilinear B T x x * D)
    have h2 := (norm_mul_le D (bilinear B T x x)).trans (mul_le_mul_of_nonneg_left (hK x) (norm_nonneg D))
    have h3 := (norm_mul_le (bilinear B T x x) D).trans (mul_le_mul_of_nonneg_right (hK x) (norm_nonneg D))
    linarith
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun x _ => t x).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast Finset.card_le_card Finset.inter_subset_right

/-- The cube means of F tend to m in mean square in the state φ. -/
def SharpMean (φ : CAR →L[ℂ] ℂ) (F : Site → CAR) (m : ℝ) : Prop :=
  Tendsto (fun n => size φ (mean F n - (m:ℂ) • 1)) atTop (𝓝 0)

theorem SharpMean.lim {φ : CAR →L[ℂ] ℂ} (hφ : φ ∈ States) {F : Site → CAR} {m : ℝ} (h : SharpMean φ F m) :
    Tendsto (fun n => φ (mean F n)) atTop (𝓝 (m:ℂ)) := by
  have : Tendsto (fun n => φ (mean F n - (m:ℂ) • 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => Real.le_sqrt_of_sq_le (size_first hφ _)) (by simpa using h.sqrt)
  have t := this.add_const (m:ℂ)
  rw [zero_add] at t
  refine t.congr fun n => ?_
  rw [map_sub, map_smul, hφ.1, smul_eq_mul, mul_one, sub_add_cancel]

/-- Convergence in the GNS representation: the means tend to m on every vector A Ω. -/
theorem SharpMean.strong {φ : CAR →L[ℂ] ℂ} (hφ : φ ∈ States) {B : Dirac} {T : Flavour} {K m : ℝ}
    (hK : ∀ x, ‖bilinear B T x x‖ ≤ K) (h : SharpMean φ (fun x => bilinear B T x x) m) (A : CAR) :
    Tendsto (fun n => size φ ((mean (fun x => bilinear B T x x) n - (m:ℂ) • 1) * A)) atTop (𝓝 0) := by
  have c := mean_central B T hK A
  have b := (h.const_mul (2 * ‖A‖ ^ 2)).add ((c.pow 2).const_mul 4)
  rw [mul_zero, zero_add, zero_pow two_ne_zero, mul_zero] at b
  refine squeeze_zero (fun n => size_nonneg hφ _) (fun n => ?_) b
  let R := mean (fun x => bilinear B T x x) n
  have e : (R - (m:ℂ) • 1) * A = A * (R - (m:ℂ) • 1) + -(A * R - R * A) := by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; abel
  have s1 := size_mul hφ (le_refl ‖A‖) (R - (m:ℂ) • 1)
  have s2 : size φ (-(A * R - R * A)) ≤ 2 * ‖A * R - R * A‖ ^ 2 := by
    refine (le_abs_self _).trans ((state_norm hφ _).trans ?_)
    rw [CStarRing.norm_star_mul_self, norm_neg, sq]
  change size φ ((R - (m:ℂ) • 1) * A) ≤ 2 * ‖A‖ ^ 2 * size φ (R - (m:ℂ) • 1) + 4 * ‖A * R - R * A‖ ^ 2
  rw [e]
  linarith [size_add hφ (A * (R - (m:ℂ) • 1)) (-(A * R - R * A))]

/-- All four means are sharp, with the values v. -/
def Settled (φ : CAR →L[ℂ] ℂ) (v : Means ℝ) : Prop :=
  SharpMean φ (S 1) v.a ∧ SharpMean φ (S 2) v.b ∧ SharpMean φ (P 1) v.c ∧ SharpMean φ (P 2) v.d

/-- The positive test built from f. -/
def probe (f : ℝ → ℝ) (n : ℕ) : CAR := cfc f (mean (P 2) n) * cfc f (mean (S 1) n)

theorem probe_norm {f : ℝ → ℝ} (hf : TestFunction f) (n : ℕ) : ‖probe f n‖ ≤ 16 := by
  have h1 := test_norm (mean_norm (fun x => (order_norm x).2.2.2) n) hf
  have h2 := test_norm (mean_norm (fun x => (order_norm x).1) n) hf
  calc _ ≤ _ := norm_mul_le _ _
    _ ≤ 4 * 4 := mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)
    _ = 16 := by norm_num

/-- The value of the test in a state with sharp means. -/
theorem probe_limit {φ : CAR →L[ℂ] ℂ} (hφ : φ ∈ States) {v : Means ℝ} (h : Settled φ v) {f : ℝ → ℝ}
    (hf : TestFunction f) :
    Tendsto (fun n => size φ (probe f n)) atTop (𝓝 ((f v.d * f v.a) ^ 2)) := by
  refine size_near (fun _ => hφ) ?_
  have t := (h.1.const_mul (2 * 4 ^ 2)).add (h.2.2.2.const_mul (2 * (f v.a) ^ 2))
  rw [mul_zero, mul_zero, add_zero] at t
  refine squeeze_zero (fun n => size_nonneg hφ _) (fun n => ?_) t
  obtain ⟨p, hp⟩ : ∃ p, p = cfc f (mean (P 2) n) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = cfc f (mean (S 1) n) := ⟨_, rfl⟩
  have e : probe f n - ((f v.d * f v.a : ℝ) : ℂ) • 1 =
      p * (s - (f v.a : ℂ) • 1) + (f v.a : ℂ) • (p - (f v.d : ℂ) • 1) := by
    rw [probe, ← hp, ← hs]
    simp only [mul_sub, mul_smul_comm, mul_one, smul_sub, smul_smul]
    push_cast
    rw [mul_comm (f v.a : ℂ)]
    abel
  have np : ‖p‖ ≤ 4 := by
    rw [hp]; exact test_norm (mean_norm (fun x => (order_norm x).2.2.2) n) hf
  have s1 := size_mul hφ np (s - (f v.a : ℂ) • 1)
  have s2 := size_smul φ (f v.a : ℂ) (p - (f v.d : ℂ) • 1)
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs] at s2
  have t1 := test_size hφ (mean_star (S_star 1) n) hf v.a
  have t2 := test_size hφ (mean_star (P_star 2) n) hf v.d
  rw [← hs] at t1
  rw [← hp] at t2
  have m2 := mul_le_mul_of_nonneg_left t2 (sq_nonneg (f v.a))
  rw [e]
  linarith [size_add hφ (p * (s - (f v.a : ℂ) • 1)) ((f v.a : ℂ) • (p - (f v.d : ℂ) • 1))]

#print axioms SharpMean.strong
#print axioms probe_limit
end
end NJL.Model

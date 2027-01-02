import Existence

/-! In a pure state the cube means of an order field have no fluctuations in
the limit, once they are Cauchy in mean square. This is the statement that
the means converge strongly to scalars in the GNS representation, expressed
by expectation values. -/
namespace NJL.Model
open Filter Topology Choquet MeasureTheory
open scoped ComplexOrder
noncomputable section

/-! ## Elementary estimates in a state -/

section
variable {E : Type} [CStarAlgebra E] {φ : E →L[ℂ] ℂ}

/-- The squared length of A in the state φ. -/
def size (φ : E →L[ℂ] ℂ) (A : E) : ℝ := (φ (star A * A)).re

theorem size_nonneg (h : φ ∈ stateSet E) (A : E) : 0 ≤ size φ A := (state_value h A).1

theorem size_parallel (φ : E →L[ℂ] ℂ) (A B : E) :
    size φ (A + B) + size φ (A - B) = 2 * size φ A + 2 * size φ B := by
  have e : star (A + B) * (A + B) + star (A - B) * (A - B) =
      (2:ℂ) • (star A * A) + (2:ℂ) • (star B * B) := by
    simp only [star_add, star_sub, add_mul, mul_add, sub_mul, mul_sub, two_smul]; abel
  have := congrArg (fun X => (φ X).re) e
  simp only [map_add, map_smul, Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.re_ofNat,
    Complex.im_ofNat, zero_mul, sub_zero] at this
  exact this

theorem size_add (h : φ ∈ stateSet E) (A B : E) : size φ (A + B) ≤ 2 * size φ A + 2 * size φ B := by
  linarith [size_parallel φ A B, size_nonneg h (A - B)]

theorem size_smul (φ : E →L[ℂ] ℂ) (c : ℂ) (A : E) : size φ (c • A) = ‖c‖ ^ 2 * size φ A := by
  have : star (c • A) * (c • A) = ((‖c‖ ^ 2 : ℝ) : ℂ) • (star A * A) := by
    rw [star_smul, smul_mul_smul_comm]
    congr 1
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [size, this, map_smul, smul_eq_mul, Complex.re_ofReal_mul]; rfl

theorem size_mul (h : φ ∈ stateSet E) {X : E} {K : ℝ} (hX : ‖X‖ ≤ K) (A : E) :
    size φ (X * A) ≤ K ^ 2 * size φ A := state_sandwich h hX A

/-- |φ(A)|² ≤ φ(A* A). -/
theorem size_first (h : φ ∈ stateSet E) (A : E) : ‖φ A‖ ^ 2 ≤ size φ A := by
  have p := size_nonneg h (A - (φ A) • (1:E))
  have e : star (A - (φ A) • (1:E)) * (A - (φ A) • 1) = star A * A - (φ A) • star A -
      star (φ A) • A + (star (φ A) * φ A) • 1 := by
    rw [star_sub, star_smul, star_one]
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub, mul_smul]
    rw [smul_comm (star (φ A)) (φ A) (1:E)]
    abel
  rw [size, e, map_add, map_sub, map_sub, map_smul, map_smul, map_smul, Frequency.state_star h, h.1,
    smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_one, mul_comm (φ A)] at p
  have n : star (φ A) * φ A = ((‖φ A‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [n, sub_add_cancel, Complex.sub_re, Complex.ofReal_re] at p
  exact sub_nonneg.mp p

/-- Twice the cross term is at most the sum of the squares. -/
theorem size_cross (h : φ ∈ stateSet E) (A B : E) : 2 * (φ (star A * B)).re ≤ size φ A + size φ B := by
  have p := size_nonneg h (A - B)
  have e : star (A - B) * (A - B) = star A * A - star A * B - star (star A * B) + star B * B := by
    simp only [star_sub, star_mul, star_star, sub_mul, mul_sub]; abel
  rw [size, e, map_add, map_sub, map_sub, Frequency.state_star h] at p
  simp only [Complex.add_re, Complex.sub_re, RCLike.star_def, Complex.conj_re] at p
  simp only [size]
  linarith

/-- A pure state dominates only itself. -/
theorem pure_dominated (h : φ ∈ Set.extremePoints ℝ (stateSet E)) {ψ : E →L[ℂ] ℂ}
    (hψ : ψ ∈ stateSet E) {K : ℝ} (dom : ∀ A, size ψ A ≤ K * size φ A) : ψ = φ := by
  have hφ := h.1
  let C : ℝ := max K 2
  have C2 : 2 ≤ C := le_max_right _ _
  have dom' (A : E) : size ψ A ≤ C * size φ A :=
    (dom A).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (size_nonneg hφ A))
  have c1 : 0 < C - 1 := by linarith
  let χ : E →L[ℂ] ℂ := ((C - 1)⁻¹ : ℝ) • (C • φ - ψ)
  have val (A : E) : χ A = (((C - 1)⁻¹ : ℝ) : ℂ) * ((C:ℂ) * φ A - ψ A) := by
    change ((C - 1)⁻¹ : ℝ) • (C • φ A - ψ A) = _
    rw [Complex.real_smul, Complex.real_smul]
  have hχ : χ ∈ stateSet E := by
    refine ⟨?_, fun A => ?_⟩
    · rw [val, hφ.1, hψ.1, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_mul,
        inv_mul_cancel₀ c1.ne']
    · rw [val, (state_value hφ A).2, (state_value hψ A).2, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
        ← Complex.ofReal_mul]
      exact Complex.zero_le_real.mpr (mul_nonneg (inv_nonneg.mpr c1.le) (sub_nonneg.mpr (dom' A)))
  refine (mem_extremePoints.mp h).2 ψ hψ χ hχ ⟨C⁻¹, C⁻¹ * (C - 1), by positivity, by positivity, ?_, ?_⟩ |>.1
  · field_simp; ring
  · ext A
    change C⁻¹ • ψ A + (C⁻¹ * (C - 1)) • χ A = φ A
    rw [val, Complex.real_smul, Complex.real_smul]
    have : (C:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have : ((C - 1 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr c1.ne'
    push_cast at this ⊢
    field_simp
    ring

/-- A sequence that commutes asymptotically with a dense set does so with every element. -/
theorem central_all {M : ℕ → E} {K : ℝ} (hM : ∀ n, ‖M n‖ ≤ K) {S : Set E} (dense : Dense S)
    (c : ∀ D ∈ S, Tendsto (fun n => ‖D * M n - M n * D‖) atTop (𝓝 0)) (A : E) :
    Tendsto (fun n => ‖A * M n - M n * A‖) atTop (𝓝 0) := by
  have K0 : 0 ≤ K := (norm_nonneg _).trans (hM 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨D, hD, near⟩ := dense.exists_dist_lt A (show 0 < ε / (2 * (2 * K + 1)) by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (c D hD) (ε/2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h1 ⊢
  have e : A * M n - M n * A = (A - D) * M n - M n * (A - D) + (D * M n - M n * D) := by
    simp only [sub_mul, mul_sub]; abel
  rw [dist_eq_norm] at near
  have n1 : ‖(A - D) * M n - M n * (A - D)‖ ≤ 2 * K * ‖A - D‖ := by
    have := norm_sub_le ((A - D) * M n) (M n * (A - D))
    have h2 := (norm_mul_le (A - D) (M n)).trans (mul_le_mul_of_nonneg_left (hM n) (norm_nonneg _))
    have h3 := (norm_mul_le (M n) (A - D)).trans (mul_le_mul_of_nonneg_right (hM n) (norm_nonneg _))
    linarith
  have n2 : 2 * K * ‖A - D‖ ≤ ε / 2 := by
    calc _ ≤ (2 * K + 1) * (ε / (2 * (2 * K + 1))) :=
          mul_le_mul (by linarith) near.le (norm_nonneg _) (by positivity)
      _ = ε / 2 := by field_simp
  rw [e]
  linarith [norm_add_le ((A - D) * M n - M n * (A - D)) (D * M n - M n * D)]

/-- The state A ↦ φ(X A X) / φ(X²). -/
def tilt (φ : E →L[ℂ] ℂ) (X : E) : E →L[ℂ] ℂ :=
  (φ (X * X))⁻¹ • φ.comp ((ContinuousLinearMap.mul ℂ E X).comp ((ContinuousLinearMap.mul ℂ E).flip X))

theorem tilt_apply (φ : E →L[ℂ] ℂ) (X A : E) : tilt φ X A = (φ (X * X))⁻¹ * φ (X * A * X) := by
  change _ * φ (X * (A * X)) = _
  rw [mul_assoc]

theorem tilt_state (h : φ ∈ stateSet E) {X : E} (sa : star X = X) {δ : ℝ} (hδ : 0 < δ)
    (low : δ ≤ size φ X) : tilt φ X ∈ stateSet E := by
  have v := (state_value h X).2
  rw [sa] at v
  have s : (φ (X * X)).re = size φ X := by rw [size, sa]
  rw [s] at v
  have p : 0 < size φ X := lt_of_lt_of_le hδ low
  refine ⟨?_, fun A => ?_⟩
  · rw [tilt_apply, mul_one, v, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr p.ne')]
  · rw [tilt_apply, v, ← Complex.ofReal_inv]
    refine mul_nonneg (Complex.zero_le_real.mpr (by positivity)) ?_
    have := h.2 (A * X)
    rw [star_mul, sa] at this
    simpa only [mul_assoc] using this
end

/-! ## Asymptotically central sequences in a pure state -/

/-- Tilting a pure state by an asymptotically central sequence has no effect in the limit. -/
theorem tilt_limit {φ : CAR →L[ℂ] ℂ} (h : IsPure φ) {X : ℕ → CAR} (sa : ∀ n, star (X n) = X n) {K δ : ℝ}
    (hX : ∀ n, ‖X n‖ ≤ K) (hδ : 0 < δ) (low : ∀ n, δ ≤ size φ (X n))
    (c : ∀ A, Tendsto (fun n => ‖A * X n - X n * A‖) atTop (𝓝 0)) (A : CAR) :
    Tendsto (fun n => tilt φ (X n) A) atTop (𝓝 (φ A)) := by
  have K0 : 0 ≤ K := (norm_nonneg _).trans (hX 0)
  have st n := tilt_state h.1 (sa n) hδ (low n)
  refine tendsto_of_subseq_tendsto fun k hk => ?_
  obtain ⟨ψ, hψ, m, hm, lim⟩ := subsequence fun n => st (k n)
  refine ⟨m, ?_⟩
  have e : ψ = φ := by
    refine pure_dominated h hψ (K := δ⁻¹ * K ^ 2) fun D => ?_
    have err := ((c D).comp (hk.comp hm.tendsto_atTop)).const_mul (δ⁻¹ * (4 * (K * ‖D‖)))
    have r := (tendsto_const_nhds (x := δ⁻¹ * (K ^ 2 * size φ D))).add err
    rw [mul_zero, add_zero] at r
    rw [mul_assoc]
    refine le_of_tendsto_of_tendsto' ((Complex.continuous_re.tendsto _).comp (lim (star D * D))) r
      fun n => ?_
    have b := state_commute h.1 (sa (k (m n))) (hX (k (m n))) (le_refl ‖D * X (k (m n)) - X (k (m n)) * D‖)
    have v := (state_value h.1 (X (k (m n)))).2
    rw [sa] at v
    have s : (φ (X (k (m n)) * X (k (m n)))).re = size φ (X (k (m n))) := by rw [size, sa]
    rw [s] at v
    have p := lt_of_lt_of_le hδ (low (k (m n)))
    have q : 0 ≤ (φ (X (k (m n)) * (star D * D) * X (k (m n)))).re := by
      have := size_nonneg h.1 (D * X (k (m n)))
      rw [size, star_mul, sa] at this
      simpa only [mul_assoc] using this
    change (tilt φ (X (k (m n))) (star D * D)).re ≤ δ⁻¹ * (K ^ 2 * size φ D) +
      δ⁻¹ * (4 * (K * ‖D‖)) * ‖D * X (k (m n)) - X (k (m n)) * D‖
    rw [tilt_apply, v, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
    calc _ ≤ δ⁻¹ * (φ (X (k (m n)) * (star D * D) * X (k (m n)))).re :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hδ (low _)) q
      _ ≤ δ⁻¹ * (K ^ 2 * size φ D + 4 * (K * ‖D‖) * ‖D * X (k (m n)) - X (k (m n)) * D‖) :=
          mul_le_mul_of_nonneg_left b (inv_nonneg.mpr hδ.le)
      _ = _ := by ring
  have t := lim A
  rwa [e] at t

/-- In a pure state an asymptotically central sequence decorrelates from each fixed element. -/
theorem decorrelate {φ : CAR →L[ℂ] ℂ} (h : IsPure φ) {M : ℕ → CAR} (sa : ∀ n, star (M n) = M n) {K : ℝ}
    (hM : ∀ n, ‖M n‖ ≤ K) (c : ∀ A, Tendsto (fun n => ‖A * M n - M n * A‖) atTop (𝓝 0)) (A : CAR) :
    Tendsto (fun n => φ (M n * A) - φ (M n) * φ A) atTop (𝓝 0) := by
  have K0 : 0 ≤ K := (norm_nonneg _).trans (hM 0)
  have one := norm_cube (A := CAR) (star_one _) (by rw [mul_one, mul_one])
  -- the two signs of the tilt
  have key (s : ℂ) (hs : s = 1 ∨ s = -1) : Tendsto (fun n =>
      φ (((2 * K + 1 : ℝ) : ℂ) • M n * A) * (2 * s) + φ (M n * M n * A) -
        (φ (M n) * (((2 * K + 1 : ℝ) : ℂ) * (2 * s)) + φ (M n * M n)) * φ A) atTop (𝓝 0) := by
    have ss : star s = s := by rcases hs with rfl | rfl <;> simp
    have s1 : s * s = 1 := by rcases hs with rfl | rfl <;> simp
    have ns : ‖s‖ = 1 := by rcases hs with rfl | rfl <;> simp
    let k : ℂ := ((2 * K + 1 : ℝ) : ℂ)
    let X : ℕ → CAR := fun n => k • 1 + s • M n
    have nk : ‖k‖ = 2 * K + 1 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have sX (n) : star (X n) = X n := by
      simp only [X, star_add, star_smul, star_one, sa, ss]
      congr 2
      exact Complex.conj_ofReal _
    have bX (n) : ‖X n‖ ≤ 3 * K + 1 := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, nk, ns, one_mul]
      nlinarith [hM n]
    have low (n) : (1:ℝ) ≤ size φ (X n) := by
      have f := size_first h.1 (X n)
      have v : φ (X n) = k + s * φ (M n) := by
        simp only [X, map_add, map_smul, h.1.1, smul_eq_mul, mul_one]
      have b := state_adjoint h.1 (show IsSelfAdjoint (M n) from sa n)
      have r : 1 ≤ ‖φ (X n)‖ := by
        rw [v]
        have := norm_sub_le (k + s * φ (M n)) (s * φ (M n))
        rw [add_sub_cancel_right, nk, norm_mul, ns, one_mul] at this
        linarith [hM n]
      nlinarith
    have cX (B : CAR) : Tendsto (fun n => ‖B * X n - X n * B‖) atTop (𝓝 0) := by
      refine (c B).congr fun n => ?_
      have : B * X n - X n * B = s • (B * M n - M n * B) := by
        simp only [X, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_sub]
        abel
      rw [this, norm_smul, ns, one_mul]
    have t := tilt_limit h sX bX one_pos low cX A
    -- clear the denominator
    have dn (n) : φ (X n * X n) ≠ 0 := by
      have v := (state_value h.1 (X n)).2
      rw [sX] at v
      have e : (φ (X n * X n)).re = size φ (X n) := by rw [size, sX]
      rw [v, e]
      exact Complex.ofReal_ne_zero.mpr (by linarith [low n])
    have bd (n) : ‖φ (X n * X n)‖ ≤ 2 * ((3 * K + 1) * (3 * K + 1)) :=
      (state_bound h.1 _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (mul_le_mul (bX n) (bX n) (norm_nonneg _) (by linarith))) (by norm_num))
    have z1 : Tendsto (fun n => φ (X n * X n) * (tilt φ (X n) A - φ A)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => ?_) (a := fun n => 2 * ((3 * K + 1) * (3 * K + 1)) *
        ‖tilt φ (X n) A - φ A‖) ?_
      · rw [norm_mul]; exact mul_le_mul_of_nonneg_right (bd n) (norm_nonneg _)
      · simpa using (tendsto_iff_norm_sub_tendsto_zero.mp t).const_mul (2 * ((3 * K + 1) * (3 * K + 1)))
    have z2 : Tendsto (fun n => φ (X n * (A * X n - X n * A))) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun n => (state_bound h.1 _).trans (mul_le_mul_of_nonneg_left
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (bX n) (norm_nonneg _)))
        (by norm_num))) ?_
      simpa [mul_assoc] using ((cX A).const_mul (3 * K + 1)).const_mul 2
    have z := z1.sub z2
    rw [sub_zero] at z
    refine z.congr fun n => ?_
    rw [tilt_apply, mul_sub, mul_inv_cancel_left₀ (dn n), mul_sub, map_sub, ← mul_assoc, ← mul_assoc]
    have x2 : X n * X n = (k * k) • 1 + (k * (2 * s)) • M n + M n * M n := by
      simp only [X, add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one, s1, one_smul]
      rw [show k * (2 * s) = k * s + s * k by ring, add_smul]
      abel
    rw [x2]
    simp only [add_mul, smul_mul_assoc, one_mul, map_add, map_smul, smul_eq_mul, h.1.1]
    ring
  have d := (key 1 (Or.inl rfl)).sub (key (-1) (Or.inr rfl))
  rw [sub_zero] at d
  have k0 : (4 * ((2 * K + 1 : ℝ) : ℂ)) ≠ 0 :=
    mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr (by linarith))
  have q := d.const_mul (4 * ((2 * K + 1 : ℝ) : ℂ))⁻¹
  rw [mul_zero] at q
  refine q.congr fun n => ?_
  rw [smul_mul_assoc, map_smul, smul_eq_mul]
  field_simp
  ring

/-- Means that are Cauchy in mean square have no fluctuation in a pure state. -/
theorem sharp {φ : CAR →L[ℂ] ℂ} (h : IsPure φ) {M : ℕ → CAR} (sa : ∀ n, star (M n) = M n) {K : ℝ}
    (hM : ∀ n, ‖M n‖ ≤ K) (c : ∀ A, Tendsto (fun n => ‖A * M n - M n * A‖) atTop (𝓝 0))
    (cauchy : ∀ ε > 0, ∃ N, ∀ n ≥ N, (φ ((M n - M N) * (M n - M N))).re < ε) {m : ℝ}
    (lim : Tendsto (fun n => φ (M n)) atTop (𝓝 (m:ℂ))) :
    Tendsto (fun n => size φ (M n - (m:ℂ) • 1)) atTop (𝓝 0) := by
  have sN (n) : star (M n - (m:ℂ) • (1:CAR)) = M n - (m:ℂ) • 1 := by
    rw [star_sub, sa, star_smul, star_one, RCLike.star_def, Complex.conj_ofReal]
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := cauchy (ε/4) (by linarith)
  obtain ⟨B, hB⟩ : ∃ B, B = M k - (m:ℂ) • (1:CAR) := ⟨_, rfl⟩
  have z : Tendsto (fun n => φ ((M n - (m:ℂ) • 1) * B)) atTop (𝓝 0) := by
    have := (decorrelate h sa hM c B).add ((lim.sub_const (m:ℂ)).mul_const (φ B))
    rw [sub_self, zero_mul, add_zero] at this
    refine this.congr fun n => ?_
    have e : (M n - (m:ℂ) • 1) * B = M n * B - (m:ℂ) • B := by rw [sub_mul, smul_mul_assoc, one_mul]
    rw [e, map_sub, map_smul, smul_eq_mul]
    ring
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp z (ε/8) (by linarith)
  refine ⟨max N k, fun n hn => ?_⟩
  have h1 := hN n ((le_max_left _ _).trans hn)
  have h2 := hk n ((le_max_right _ _).trans hn)
  rw [dist_zero_right] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (size_nonneg h.1 _)]
  have cr := size_cross h.1 (M n - (m:ℂ) • 1) (M n - M k)
  have e : star (M n - (m:ℂ) • 1) * (M n - (m:ℂ) • 1) =
      star (M n - (m:ℂ) • 1) * (M n - M k) + (M n - (m:ℂ) • 1) * B := by
    rw [sN, ← mul_add]
    congr 1
    rw [hB]; abel
  have s1 : size φ (M n - M k) < ε / 4 := by
    rw [size, star_sub, sa, sa]; exact h2
  have s2 := (Complex.abs_re_le_norm _).trans h1.le
  have s3 : size φ (M n - (m:ℂ) • 1) = (φ (star (M n - (m:ℂ) • 1) * (M n - M k))).re +
      (φ ((M n - (m:ℂ) • 1) * B)).re := by rw [← Complex.add_re, ← map_add, ← e]; rfl
  have s4 := (le_abs_self _).trans s2
  linarith

#print axioms pure_dominated
#print axioms decorrelate
#print axioms sharp
end
end NJL.Model

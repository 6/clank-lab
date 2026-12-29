import MLeaf

/-!
# Chance costs degree (D1), with a bounded multiplier

`1/u ≥ 1 + y + … + y⁵` for `u ≤ 1 - y`. So the series is cut after six terms and errors are multiplied by at most 6.
-/

namespace TheoremM

open Finset

/-- `1 + y + … + y⁵` -/
def mul5 (y : ℝ) : ℝ := 1 + y + y ^ 2 + y ^ 3 + y ^ 4 + y ^ 5
/-- its integral from 0 -/
noncomputable def int6 (y : ℝ) : ℝ := y + y ^ 2 / 2 + y ^ 3 / 3 + y ^ 4 / 4 + y ^ 5 / 5 + y ^ 6 / 6

lemma mul5_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : mul5 y ≤ 6 := by
  have a := fun m : ℕ => pow_le_one₀ (n := m) h0 h1
  unfold mul5
  linarith [a 2, a 3, a 4, a 5]

lemma mul5_nonneg {y : ℝ} (h0 : 0 ≤ y) : 0 ≤ mul5 y := by unfold mul5; positivity

lemma int6_step {y b : ℝ} (y0 : 0 ≤ y) (y1 : y ≤ 1) (b0 : 0 ≤ b) (b1 : b ≤ 1) :
    int6 (y + b) ≤ int6 y + b * mul5 y + 20 * b ^ 2 := by
  have e : int6 y + b * mul5 y + 20 * b ^ 2 - int6 (y + b) = b ^ 2 * (20 -
      (1 / 2 + y + 3 / 2 * y ^ 2 + 2 * y ^ 3 + 5 / 2 * y ^ 4 + b * (1 / 3 + y + 2 * y ^ 2 + 10 / 3 * y ^ 3) +
        b ^ 2 * (1 / 4 + y + 5 / 2 * y ^ 2) + b ^ 3 * (1 / 5 + y) + b ^ 4 / 6)) := by
    unfold int6 mul5; ring
  have a := fun m : ℕ => pow_le_one₀ (n := m) y0 y1
  have b' := fun m : ℕ => pow_le_one₀ (n := m) b0 b1
  have h1 : b * (1 / 3 + y + 2 * y ^ 2 + 10 / 3 * y ^ 3) ≤ 1 * (1 / 3 + 1 + 2 * 1 + 10 / 3 * 1) := by
    gcongr <;> exact a _
  have h2 : b ^ 2 * (1 / 4 + y + 5 / 2 * y ^ 2) ≤ 1 * (1 / 4 + 1 + 5 / 2 * 1) := by
    gcongr <;> first | exact a _ | exact b' _
  have h3 : b ^ 3 * (1 / 5 + y) ≤ 1 * (1 / 5 + 1) := by
    gcongr; exact b' _
  have : 0 ≤ b ^ 2 * (20 -
      (1 / 2 + y + 3 / 2 * y ^ 2 + 2 * y ^ 3 + 5 / 2 * y ^ 4 + b * (1 / 3 + y + 2 * y ^ 2 + 10 / 3 * y ^ 3) +
        b ^ 2 * (1 / 4 + y + 5 / 2 * y ^ 2) + b ^ 3 * (1 / 5 + y) + b ^ 4 / 6)) :=
    mul_nonneg (sq_nonneg _) (by linarith [a 2, a 3, a 4, b' 4])
  linarith

/-- The tangent of `int6` lies below it. -/
lemma int6_tangent {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) : int6 y + mul5 y * (x - y) ≤ int6 x := by
  have e : int6 x - (int6 y + mul5 y * (x - y)) = (x - y) ^ 2 * (1 / 2 + (x + 2 * y) / 3 +
      (x ^ 2 + 2 * x * y + 3 * y ^ 2) / 4 + (x ^ 3 + 2 * x ^ 2 * y + 3 * x * y ^ 2 + 4 * y ^ 3) / 5 +
      (x ^ 4 + 2 * x ^ 3 * y + 3 * x ^ 2 * y ^ 2 + 4 * x * y ^ 3 + 5 * y ^ 4) / 6) := by
    unfold int6 mul5; ring
  have : 0 ≤ (x - y) ^ 2 * (1 / 2 + (x + 2 * y) / 3 +
      (x ^ 2 + 2 * x * y + 3 * y ^ 2) / 4 + (x ^ 3 + 2 * x ^ 2 * y + 3 * x * y ^ 2 + 4 * y ^ 3) / 5 +
      (x ^ 4 + 2 * x ^ 3 * y + 3 * x ^ 2 * y ^ 2 + 4 * x * y ^ 3 + 5 * y ^ 4) / 6) := by positivity
  linarith

variable {ι κ : Type} [Fintype ι] [LinearOrder ι] [Fintype κ]

lemma telescope {a : ι → ℝ} (h0 : ∀ i, 0 ≤ a i) (h1 : ∀ i, a i ≤ 1) (hY : ∀ i, ∑ j with j < i, a j ≤ 1) :
    int6 (∑ i, a i) ≤ ∑ i, (a i * mul5 (∑ j with j < i, a j) + 20 * a i ^ 2) := by
  have key : ∀ s : Finset ι, int6 (∑ i ∈ s, a i) ≤
      ∑ i ∈ s, (a i * mul5 (∑ j ∈ s with j < i, a j) + 20 * a i ^ 2) := by
    intro s
    induction s using Finset.induction_on_max with
    | empty => simp [int6]
    | insert m s hm ih =>
      have hms : m ∉ s := fun h => lt_irrefl _ (hm m h)
      rw [sum_insert hms, sum_insert hms]
      have f1 : (insert m s).filter (· < m) = s := by
        ext j; simp only [mem_filter, mem_insert]
        exact ⟨fun h => h.1.resolve_left h.2.ne, fun h => ⟨.inr h, hm j h⟩⟩
      have f2 : ∀ i ∈ s, (insert m s).filter (· < i) = s.filter (· < i) := by
        intro i hi; ext j; simp only [mem_filter, mem_insert]
        exact ⟨fun h => ⟨h.1.resolve_left fun e => absurd (hm i hi) (by rw [← e]; exact h.2.asymm), h.2⟩,
          fun h => ⟨.inr h.1, h.2⟩⟩
      have f3 : ∑ i ∈ s, (a i * mul5 (∑ j ∈ insert m s with j < i, a j) + 20 * a i ^ 2) =
          ∑ i ∈ s, (a i * mul5 (∑ j ∈ s with j < i, a j) + 20 * a i ^ 2) :=
        sum_congr rfl fun i hi => by rw [f2 i hi]
      rw [f1, f3]
      have y1 : ∑ i ∈ s, a i ≤ 1 := by
        refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ => h0 i) (hY m)
        intro j hj; simpa using hm j hj
      have := int6_step (sum_nonneg fun i _ => h0 i) y1 (h0 m) (h1 m)
      rw [add_comm (a m)]
      linarith
  exact key univ

/-- One class. -/
lemma chance_class {w χ n f u : ι → ℝ} {V τ : ℝ} (hw : ∀ i, 0 ≤ w i) (χ0 : ∀ i, 0 ≤ χ i) (χ1 : ∀ i, χ i ≤ 1)
    (hn : ∀ i, 0 ≤ n i) (hf : ∀ i, 0 ≤ f i) (hV : 0 < V) (u0 : ∀ i, 0 ≤ u i)
    (hu : ∀ i, V * u i ≤ V - ∑ j with j < i, w j * n j) (τ1 : τ ≤ 1) (mesh : ∀ i, w i * n i ≤ τ * V) :
    V * int6 ((∑ i, χ i * w i * n i) / V) ≤
      ∑ i, χ i * w i * (f i + 6 * max (n i - f i * u i) 0 + 20 * τ * n i) := by
  set b : ι → ℝ := fun i => χ i * w i * n i / V with hb
  have b0 : ∀ i, 0 ≤ b i := fun i =>
    div_nonneg (mul_nonneg (mul_nonneg (χ0 i) (hw i)) (hn i)) hV.le
  have bw : ∀ i, χ i * w i * n i ≤ w i * n i := fun i => by
    have := mul_le_mul_of_nonneg_right (χ1 i) (mul_nonneg (hw i) (hn i))
    linarith
  have bτ : ∀ i, b i ≤ τ := fun i => by
    rw [hb]; simp only; rw [div_le_iff₀ hV]; exact (bw i).trans (mesh i)
  have hY : ∀ i, ∑ j with j < i, b j ≤ 1 - u i := fun i => by
    have h1 : ∑ j with j < i, b j ≤ (∑ j with j < i, w j * n j) / V := by
      rw [sum_div]; exact sum_le_sum fun j _ => div_le_div_of_nonneg_right (bw j) hV.le
    refine h1.trans ?_
    rw [div_le_iff₀ hV]; linarith [hu i]
  have T := telescope b0 (fun i => (bτ i).trans τ1) fun i => (hY i).trans (by linarith [u0 i])
  have e1 : (∑ i, χ i * w i * n i) / V = ∑ i, b i := sum_div _ _ _
  rw [e1]
  refine (mul_le_mul_of_nonneg_left T hV.le).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  set Y := ∑ j with j < i, b j with hYi
  have Y0 : 0 ≤ Y := sum_nonneg fun j _ => b0 j
  have Y1 : Y ≤ 1 - u i := hY i
  have Y2 : Y ≤ 1 := by linarith [u0 i]
  have hVb : V * b i = χ i * w i * n i := by rw [hb]; field_simp
  have m0 := mul5_nonneg Y0
  have h1 : n i * mul5 Y ≤ f i + 6 * max (n i - f i * u i) 0 := by
    have a1 : n i ≤ f i * (1 - Y) + max (n i - f i * u i) 0 := by
      have := mul_le_mul_of_nonneg_left (show u i ≤ 1 - Y by linarith) (hf i)
      linarith [le_max_left (n i - f i * u i) 0]
    have a2 : (1 - Y) * mul5 Y ≤ 1 := by
      have : (1 - Y) * mul5 Y = 1 - Y ^ 6 := by unfold mul5; ring
      rw [this]; linarith [pow_nonneg Y0 6]
    have a3 := mul_le_mul_of_nonneg_right a1 m0
    have a4 := mul_le_mul_of_nonneg_left a2 (hf i)
    have a5 := mul_le_mul_of_nonneg_left (mul5_le Y0 Y2) (le_max_right (n i - f i * u i) 0)
    linarith
  have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (χ0 i) (hw i))
  have h3 : V * b i ^ 2 ≤ τ * (χ i * w i * n i) := by
    have := mul_le_mul_of_nonneg_left (bτ i) (mul_nonneg hV.le (b0 i))
    rw [← hVb]; linarith
  calc V * (b i * mul5 Y + 20 * b i ^ 2) = V * b i * mul5 Y + 20 * (V * b i ^ 2) := by ring
    _ ≤ χ i * w i * n i * mul5 Y + 20 * (τ * (χ i * w i * n i)) := by rw [hVb]; linarith
    _ ≤ _ := by linarith

/-- All classes together: the fewest degrees are needed when all classes are used up alike, and with the largest
mass `1/2`. -/
lemma jensen {V v : κ → ℝ} (hV : ∀ k, 0 < V k) (hv : ∀ k, 0 ≤ v k) (hM : ∑ k, V k ≤ 1 / 2) :
    L6 (∑ k, v k) ≤ ∑ k, V k * int6 (v k / V k) := by
  set ν := ∑ k, v k with hν
  have ν0 : 0 ≤ ν := sum_nonneg fun k _ => hv k
  have h1 : ∀ k, V k * (int6 (2 * ν) - mul5 (2 * ν) * (2 * ν)) + mul5 (2 * ν) * v k ≤
      V k * int6 (v k / V k) := fun k => by
    have := mul_le_mul_of_nonneg_left (int6_tangent (x := v k / V k) (y := 2 * ν)
      (div_nonneg (hv k) (hV k).le) (by positivity)) (hV k).le
    have e : V k * (mul5 (2 * ν) * (v k / V k)) = mul5 (2 * ν) * v k := by
      field_simp [(hV k).ne']
    linarith
  refine le_trans ?_ (sum_le_sum fun k _ => h1 k)
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, ← hν]
  have h2 : int6 (2 * ν) - mul5 (2 * ν) * (2 * ν) ≤ 0 := by
    have : int6 (2 * ν) - mul5 (2 * ν) * (2 * ν) = -(2 * ν ^ 2 + 16 / 3 * ν ^ 3 + 12 * ν ^ 4 +
      128 / 5 * ν ^ 5 + 160 / 3 * ν ^ 6) := by unfold int6 mul5; ring
    rw [this]; have : 0 ≤ 2 * ν ^ 2 + 16 / 3 * ν ^ 3 + 12 * ν ^ 4 + 128 / 5 * ν ^ 5 + 160 / 3 * ν ^ 6 := by positivity
    linarith
  have h3 := mul_le_mul_of_nonpos_right hM h2
  have h4 : 1 / 2 * (int6 (2 * ν) - mul5 (2 * ν) * (2 * ν)) + mul5 (2 * ν) * ν = L6 ν := by
    unfold int6 mul5 L6; ring
  linarith

theorem chance_all {w χ d : ι → ℝ} {n f u : ι → κ → ℝ} {V : κ → ℝ} {τ : ℝ} (hw : ∀ i, 0 ≤ w i)
    (χ0 : ∀ i, 0 ≤ χ i) (χ1 : ∀ i, χ i ≤ 1) (hn : ∀ i k, 0 ≤ n i k) (hf : ∀ i k, 0 ≤ f i k) (hV : ∀ k, 0 < V k)
    (hM : ∑ k, V k ≤ 1 / 2) (u0 : ∀ i k, 0 ≤ u i k)
    (hu : ∀ i k, V k * u i k ≤ V k - ∑ j with j < i, w j * n j k) (τ0 : 0 ≤ τ) (τ1 : τ ≤ 1)
    (mesh : ∀ i k, w i * n i k ≤ τ * V k) (hd : ∀ i, ∑ k, f i k ≤ d i)
    (herr : ∀ i, ∑ k, max (n i k - f i k * u i k) 0 ≤ τ) (hm : ∀ i, ∑ k, n i k ≤ 2) :
    L6 (∑ i, χ i * w i * ∑ k, n i k) ≤ ∑ i, χ i * w i * d i + 46 * τ * ∑ i, χ i * w i := by
  have e1 : ∑ i, χ i * w i * ∑ k, n i k = ∑ k, ∑ i, χ i * w i * n i k := by
    rw [sum_comm]; exact sum_congr rfl fun i _ => mul_sum _ _ _
  rw [e1]
  refine (jensen hV (fun k => sum_nonneg fun i _ => mul_nonneg (mul_nonneg (χ0 i) (hw i)) (hn i k)) hM).trans ?_
  refine (sum_le_sum fun k _ => chance_class hw χ0 χ1 (hn · k) (hf · k) (hV k) (u0 · k) (hu · k) τ1
    (mesh · k)).trans ?_
  rw [sum_comm, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [← mul_sum, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
  have h1 := mul_le_mul_of_nonneg_left (hm i) (show 0 ≤ 20 * τ by positivity)
  have h2 := mul_le_mul_of_nonneg_left (show ∑ k, f i k + 6 * ∑ k, max (n i k - f i k * u i k) 0 +
    20 * τ * ∑ k, n i k ≤ d i + 46 * τ by linarith [hd i, herr i]) (mul_nonneg (χ0 i) (hw i))
  linarith

end TheoremM

import FoxLi.Cut
import Mathlib.Topology.Sion
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

set_option linter.unusedSectionVars false

/-! A transport kernel from a rectangle bound, by the minimax theorem. -/

namespace FoxLi
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma int_ioc {a b c : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    ∫ θ in Set.Ioc (0:ℝ) 1, (Set.Ioc a b).indicator (fun _ => c) θ = c * max (b - a) 0 := by
  rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (Set.Ioc_subset_Ioc ha hb)]
  simp [mul_comm]

private lemma int_able (a b c : ℝ) :
    MeasureTheory.IntegrableOn (fun θ => (Set.Ioc a b).indicator (fun _ => c) θ)
      (Set.Ioc (0:ℝ) 1) := by
  refine MeasureTheory.Integrable.indicator ?_ measurableSet_Ioc
  exact MeasureTheory.integrableOn_const (by simp) (by simp)

/-- The value of the fractional cut given by `a` and `b`, by averaging over a threshold. -/
lemma cut_value {μ l : V → ℝ} (μ0 : ∀ x, 0 ≤ μ x) (l0 : ∀ x, 0 ≤ l x)
    (μs : ∑ x, μ x = 1) (ls : ∑ x, l x = 1) {w : V → V → ℝ} {ε : ℝ} (h : D (fun u v => 1 - w u v) μ l ≤ ε)
    {a b : V → ℝ} (a0 : ∀ x, 0 ≤ a x) (a1 : ∀ x, a x ≤ 1)
    (b0 : ∀ x, 0 ≤ b x) (b1 : ∀ x, b x ≤ 1) :
    1 - ε ≤ ∑ u, ∑ v, w u v * μ u * l v * max (1 - b v - a u) 0
      + ∑ u, μ u * a u + ∑ v, l v * b v := by
  let T : ℝ → ℝ := fun θ =>
    ∑ u, ∑ v, (Set.Ioc (a u) (1 - b v)).indicator (fun _ => w u v * μ u * l v) θ
      + ∑ u, (Set.Ioc 0 (a u)).indicator (fun _ => μ u) θ
      + ∑ v, (Set.Ioc (1 - b v) 1).indicator (fun _ => l v) θ
  have i1 : MeasureTheory.IntegrableOn (fun θ => ∑ u, ∑ v,
      (Set.Ioc (a u) (1 - b v)).indicator (fun _ => w u v * μ u * l v) θ) (Set.Ioc (0:ℝ) 1) :=
    MeasureTheory.integrable_finsetSum _ fun u _ =>
      MeasureTheory.integrable_finsetSum _ fun v _ => int_able _ _ _
  have i2 : MeasureTheory.IntegrableOn (fun θ => ∑ u,
      (Set.Ioc 0 (a u)).indicator (fun _ => μ u) θ) (Set.Ioc (0:ℝ) 1) :=
    MeasureTheory.integrable_finsetSum _ fun u _ => int_able _ _ _
  have i3 : MeasureTheory.IntegrableOn (fun θ => ∑ v,
      (Set.Ioc (1 - b v) 1).indicator (fun _ => l v) θ) (Set.Ioc (0:ℝ) 1) :=
    MeasureTheory.integrable_finsetSum _ fun u _ => int_able _ _ _
  have v1 : ∫ θ in Set.Ioc (0:ℝ) 1, ∑ u, ∑ v,
      (Set.Ioc (a u) (1 - b v)).indicator (fun _ => w u v * μ u * l v) θ
      = ∑ u, ∑ v, w u v * μ u * l v * max (1 - b v - a u) 0 := by
    rw [MeasureTheory.integral_finsetSum]
    · refine sum_congr rfl fun u _ => ?_
      rw [MeasureTheory.integral_finsetSum]
      · exact sum_congr rfl fun v _ => int_ioc (a0 u) (by linarith [b0 v])
      · exact fun v _ => int_able _ _ _
    · exact fun u _ => MeasureTheory.integrable_finsetSum _ fun v _ => int_able _ _ _
  have v2 : ∫ θ in Set.Ioc (0:ℝ) 1, ∑ u, (Set.Ioc 0 (a u)).indicator (fun _ => μ u) θ
      = ∑ u, μ u * a u := by
    rw [MeasureTheory.integral_finsetSum]
    · refine sum_congr rfl fun u _ => ?_
      rw [int_ioc le_rfl (a1 u), sub_zero, max_eq_left (a0 u)]
    · exact fun u _ => int_able _ _ _
  have v3 : ∫ θ in Set.Ioc (0:ℝ) 1, ∑ v, (Set.Ioc (1 - b v) 1).indicator (fun _ => l v) θ
      = ∑ v, l v * b v := by
    rw [MeasureTheory.integral_finsetSum]
    · refine sum_congr rfl fun v _ => ?_
      rw [int_ioc (by linarith [b1 v]) le_rfl, max_eq_left (by linarith [b0 v])]
      ring
    · exact fun u _ => int_able _ _ _
  have i12 : MeasureTheory.IntegrableOn (fun θ => ∑ u, ∑ v,
      (Set.Ioc (a u) (1 - b v)).indicator (fun _ => w u v * μ u * l v) θ
      + ∑ u, (Set.Ioc 0 (a u)).indicator (fun _ => μ u) θ) (Set.Ioc (0:ℝ) 1) := i1.add i2
  have val : ∫ θ in Set.Ioc (0:ℝ) 1, T θ
      = ∑ u, ∑ v, w u v * μ u * l v * max (1 - b v - a u) 0
        + ∑ u, μ u * a u + ∑ v, l v * b v := by
    simp only [T]
    rw [MeasureTheory.integral_add i12 i3, MeasureTheory.integral_add i1 i2, v1, v2, v3]
  have low : ∀ θ ∈ Set.Ioc (0:ℝ) 1, 1 - ε ≤ T θ := by
    intro θ hθ
    classical
    set A := univ.filter fun u => a u < θ
    set B := univ.filter fun v => θ ≤ 1 - b v
    have hD := (le_D (fun u v => 1 - w u v) μ l A B).trans h
    have e1 : ∑ u, ∑ v, (Set.Ioc (a u) (1 - b v)).indicator (fun _ => w u v * μ u * l v) θ
        = ∑ u ∈ A, ∑ v ∈ B, w u v * μ u * l v := by
      rw [sum_filter]
      refine sum_congr rfl fun u _ => ?_
      split_ifs with hu
      · rw [sum_filter]
        refine sum_congr rfl fun v _ => ?_
        simp [Set.indicator, hu]
      · refine sum_eq_zero fun v _ => ?_
        simp [Set.indicator, hu]
    have e2 : ∑ u, (Set.Ioc 0 (a u)).indicator (fun _ => μ u) θ = 1 - ∑ u ∈ A, μ u := by
      have : ∑ u, (Set.Ioc 0 (a u)).indicator (fun _ => μ u) θ
          = ∑ u ∈ univ.filter (fun u => ¬ a u < θ), μ u := by
        rw [sum_filter]
        refine sum_congr rfl fun u _ => ?_
        simp [Set.indicator, hθ.1, not_lt]
      have t := sum_filter_add_sum_filter_not univ (fun u => a u < θ) μ
      rw [this]; linarith
    have e3 : ∑ v, (Set.Ioc (1 - b v) 1).indicator (fun _ => l v) θ = 1 - ∑ v ∈ B, l v := by
      have : ∑ v, (Set.Ioc (1 - b v) 1).indicator (fun _ => l v) θ
          = ∑ v ∈ univ.filter (fun v => ¬ θ ≤ 1 - b v), l v := by
        rw [sum_filter]
        refine sum_congr rfl fun v _ => ?_
        simp only [Set.indicator, Set.mem_Ioc, hθ.2, and_true, not_le]
      have t := sum_filter_add_sum_filter_not univ (fun v => θ ≤ 1 - b v) l
      rw [this]; linarith
    have e4 : ∑ u ∈ A, ∑ v ∈ B, (1 - w u v) * μ u * l v
        = (∑ u ∈ A, μ u) * (∑ v ∈ B, l v) - ∑ u ∈ A, ∑ v ∈ B, w u v * μ u * l v := by
      rw [sum_mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun u _ => ?_
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun v _ => by ring
    have r1 : 0 ≤ 1 - ∑ u ∈ A, μ u := by
      have := sum_le_univ_sum_of_nonneg (s := A) μ0; linarith
    have r2 : 0 ≤ 1 - ∑ v ∈ B, l v := by
      have := sum_le_univ_sum_of_nonneg (s := B) l0; linarith
    simp only [T]
    rw [e1, e2, e3]
    nlinarith [mul_nonneg r1 r2]
  rw [← val]
  calc 1 - ε = ∫ _θ in Set.Ioc (0:ℝ) 1, (1 - ε) := by simp
    _ ≤ _ := MeasureTheory.setIntegral_mono_on
        (MeasureTheory.integrableOn_const (by simp) (by simp)) (i12.add i3)
        measurableSet_Ioc low

private lemma div_max_one (r : ℝ) : r / max 1 r = r - max (r - 1) 0 := by
  rcases le_total r 1 with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith), div_self (by linarith)]; ring

/-- If every rectangle has weighted `w`-mass at least the product of its sides minus `ε`,
there is a kernel below `w` with all row and column integrals at most one and total mass at
least `1 - ε`. -/
theorem exists_kernel {μ l : V → ℝ} (μ0 : ∀ x, 0 ≤ μ x) (l0 : ∀ x, 0 ≤ l x)
    (μs : ∑ x, μ x = 1) (ls : ∑ x, l x = 1) {w : V → V → ℝ} (w0 : ∀ u v, 0 ≤ w u v)
    {ε : ℝ} (h : D (fun u v => 1 - w u v) μ l ≤ ε) :
    ∃ K : V → V → ℝ, (∀ u v, 0 ≤ K u v) ∧ (∀ u v, K u v ≤ w u v) ∧
      (∀ u, ∑ v, K u v * l v ≤ 1) ∧ (∀ v, ∑ u, μ u * K u v ≤ 1) ∧
      1 - ε ≤ ∑ u, μ u * ∑ v, K u v * l v := by
  classical
  let X : Set ((V → ℝ) × (V → ℝ)) := Set.Icc 0 1
  let Y : Set (V → V → ℝ) := Set.Icc 0 w
  let f : (V → ℝ) × (V → ℝ) → (V → V → ℝ) → ℝ := fun p K =>
    ∑ u, ∑ v, K u v * (μ u * l v) * (1 - p.2 v - p.1 u)
      + ∑ u, μ u * p.1 u + ∑ v, l v * p.2 v
  have cont : Continuous fun q : ((V → ℝ) × (V → ℝ)) × (V → V → ℝ) => f q.1 q.2 := by
    simp only [f]; fun_prop
  have affX : ∀ K (p q : (V → ℝ) × (V → ℝ)) (s t : ℝ), s + t = 1 →
      f (s • p + t • q) K = s * f p K + t * f q K := by
    intro K p q s t hst
    have e : ∀ u v, K u v * (μ u * l v) * (1 - (s • p + t • q).2 v - (s • p + t • q).1 u)
        = s * (K u v * (μ u * l v) * (1 - p.2 v - p.1 u))
          + t * (K u v * (μ u * l v) * (1 - q.2 v - q.1 u)) := by
      intro u v
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      linear_combination (- (K u v * (μ u * l v))) * hst
    have e1 : ∀ u, μ u * (s • p + t • q).1 u = s * (μ u * p.1 u) + t * (μ u * q.1 u) := by
      intro u; simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    have e2 : ∀ u, l u * (s • p + t • q).2 u = s * (l u * p.2 u) + t * (l u * q.2 u) := by
      intro u; simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [f, e, e1, e2, sum_add_distrib, ← mul_sum]
    ring
  have affY : ∀ p (K K' : V → V → ℝ) (s t : ℝ), s + t = 1 →
      f p (s • K + t • K') = s * f p K + t * f p K' := by
    intro p K K' s t hst
    have e : ∀ u v, (s • K + t • K') u v * (μ u * l v) * (1 - p.2 v - p.1 u)
        = s * (K u v * (μ u * l v) * (1 - p.2 v - p.1 u))
          + t * (K' u v * (μ u * l v) * (1 - p.2 v - p.1 u)) := by
      intro u v
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    simp only [f, e, sum_add_distrib, ← mul_sum]
    linear_combination (- (∑ u, μ u * p.1 u + ∑ v, l v * p.2 v)) * hst
  have cX : Convex ℝ X := by
    have hc : Convex ℝ (Set.Icc (0 : V → ℝ) 1) := convex_Icc _ _
    have := hc.prod hc
    rwa [Set.Icc_prod_Icc] at this
  have hw : (0 : V → V → ℝ) ≤ w := fun u v => w0 u v
  obtain ⟨p, hp, K, hK, sad⟩ := Sion.exists_isSaddlePointOn' (X := X) (Y := Y) (f := f)
    (Set.nonempty_Icc.mpr zero_le_one) isCompact_Icc
    (fun K _ => (cont.comp (by fun_prop : Continuous fun p => (p, K))).lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun K _ => ConvexOn.quasiconvexOn ⟨cX, fun p _ q _ s t _ _ hst => (affX K p q s t hst).le⟩)
    (convex_Icc _ _) isCompact_Icc
    (fun p _ => (cont.comp (by fun_prop : Continuous fun K => (p, K))).upperSemicontinuous.upperSemicontinuousOn _)
    (fun p _ => ConcaveOn.quasiconcaveOn ⟨convex_Icc _ _, fun K _ K' _ s t _ _ hst => (affY p K K' s t hst).ge⟩)
    cX (Set.nonempty_Icc.mpr hw)
  -- the value of the game is at least `1 - ε`
  have value : ∀ a b : V → ℝ, (∀ x, 0 ≤ a x) → (∀ x, a x ≤ 1) → (∀ x, 0 ≤ b x) →
      (∀ x, b x ≤ 1) → 1 - ε ≤ f (a, b) K := by
    intro a b a0 a1 b0 b1
    let K' : V → V → ℝ := fun u v => if 0 ≤ 1 - p.2 v - p.1 u then w u v else 0
    have hK' : K' ∈ Y := by
      constructor
      · intro u v; simp only [K']; split_ifs <;> simp [w0]
      · intro u v; simp only [K']; split_ifs <;> simp [w0]
    refine le_trans ?_ (sad (a, b) ⟨⟨a0, b0⟩, ⟨a1, b1⟩⟩ K' hK')
    refine (cut_value μ0 l0 μs ls h (a := p.1) (b := p.2) (fun x => hp.1.1 x) (fun x => hp.2.1 x)
      (fun x => hp.1.2 x) (fun x => hp.2.2 x)).trans (le_of_eq ?_)
    simp only [f]
    congr 2
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    simp only [K']
    split_ifs with hc
    · rw [max_eq_left hc]; ring
    · rw [max_eq_right (not_le.mp hc).le]; ring
  have K0 : ∀ u v, 0 ≤ K u v := fun u v => hK.1 u v
  have K1 : ∀ u v, K u v ≤ w u v := fun u v => hK.2 u v
  let r : V → ℝ := fun u => ∑ v, K u v * l v
  let c : V → ℝ := fun v => ∑ u, μ u * K u v
  have r0 : ∀ u, 0 ≤ r u := fun u => sum_nonneg fun v _ => mul_nonneg (K0 u v) (l0 v)
  let K₁ : V → V → ℝ := fun u v => K u v / max 1 (r u)
  have m1 : ∀ x : ℝ, 0 < max 1 x := fun x => lt_of_lt_of_le one_pos (le_max_left _ _)
  have K₁0 : ∀ u v, 0 ≤ K₁ u v := fun u v => div_nonneg (K0 u v) (m1 _).le
  have K₁1 : ∀ u v, K₁ u v ≤ K u v := fun u v => div_le_self (K0 u v) (le_max_left _ _)
  let c₁ : V → ℝ := fun v => ∑ u, μ u * K₁ u v
  have c₁0 : ∀ v, 0 ≤ c₁ v := fun v => sum_nonneg fun u _ => mul_nonneg (μ0 u) (K₁0 u v)
  have c₁c : ∀ v, c₁ v ≤ c v := fun v =>
    sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (K₁1 u v) (μ0 u)
  let K₂ : V → V → ℝ := fun u v => K₁ u v / max 1 (c₁ v)
  have K₂0 : ∀ u v, 0 ≤ K₂ u v := fun u v => div_nonneg (K₁0 u v) (m1 _).le
  have K₂1 : ∀ u v, K₂ u v ≤ K₁ u v := fun u v => div_le_self (K₁0 u v) (le_max_left _ _)
  have row : ∀ u, ∑ v, K₁ u v * l v = r u / max 1 (r u) := fun u => by
    simp only [K₁, r, sum_div]; exact sum_congr rfl fun v _ => by ring
  have col : ∀ v, ∑ u, μ u * K₂ u v = c₁ v / max 1 (c₁ v) := fun v => by
    simp only [K₂, c₁, sum_div]; exact sum_congr rfl fun u _ => by ring
  refine ⟨K₂, K₂0, fun u v => (K₂1 u v).trans ((K₁1 u v).trans (K1 u v)), fun u => ?_,
    fun v => ?_, ?_⟩
  · refine (sum_le_sum fun v _ => mul_le_mul_of_nonneg_right (K₂1 u v) (l0 v)).trans ?_
    rw [row]; exact (div_le_one (m1 _)).mpr (le_max_right _ _)
  · rw [col]; exact (div_le_one (m1 _)).mpr (le_max_right _ _)
  · have v1 := value (fun u => if 1 < r u then 1 else 0) (fun v => if 1 < c v then 1 else 0)
      (fun x => by split_ifs <;> norm_num) (fun x => by split_ifs <;> norm_num)
      (fun x => by split_ifs <;> norm_num) (fun x => by split_ifs <;> norm_num)
    have s1 : ∀ x : ℝ, (if 1 < x then (1:ℝ) else 0) * (x - 1) = max (x - 1) 0 := by
      intro x
      split_ifs with hx
      · rw [max_eq_left (by linarith)]; ring
      · rw [max_eq_right (by linarith)]; ring
    have fval : f (fun u => if 1 < r u then 1 else 0, fun v => if 1 < c v then 1 else 0) K
        = ∑ u, μ u * r u - ∑ u, μ u * max (r u - 1) 0 - ∑ v, l v * max (c v - 1) 0 := by
      simp only [f]
      have t1 : ∑ u, ∑ v, K u v * (μ u * l v) * (1 - (if 1 < c v then (1:ℝ) else 0)
            - (if 1 < r u then (1:ℝ) else 0))
          = ∑ u, μ u * r u - ∑ v, l v * ((if 1 < c v then (1:ℝ) else 0) * c v)
            - ∑ u, μ u * ((if 1 < r u then (1:ℝ) else 0) * r u) := by
        have t2 : ∑ v, l v * ((if 1 < c v then (1:ℝ) else 0) * c v)
            = ∑ u, ∑ v, K u v * (μ u * l v) * (if 1 < c v then (1:ℝ) else 0) := by
          rw [sum_comm]
          refine sum_congr rfl fun v _ => ?_
          simp only [c, mul_sum]
          exact sum_congr rfl fun u _ => by ring
        rw [t2, ← sum_sub_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun u _ => ?_
        simp only [r, mul_sum]
        rw [← sum_sub_distrib, ← sum_sub_distrib]
        exact sum_congr rfl fun v _ => by ring
      rw [t1]
      simp only [← s1]
      have t3 : ∀ g : V → ℝ, ∀ q : V → ℝ, ∑ u, q u * ((if 1 < g u then (1:ℝ) else 0) * (g u - 1))
          = ∑ u, q u * ((if 1 < g u then (1:ℝ) else 0) * g u)
            - ∑ u, q u * (if 1 < g u then (1:ℝ) else 0) := by
        intro g q
        rw [← sum_sub_distrib]; exact sum_congr rfl fun u _ => by ring
      rw [t3, t3]; ring
    rw [fval] at v1
    have total : ∑ u, μ u * ∑ v, K₂ u v * l v = ∑ v, l v * (c₁ v - max (c₁ v - 1) 0) := by
      have : ∑ u, μ u * ∑ v, K₂ u v * l v = ∑ v, l v * ∑ u, μ u * K₂ u v := by
        simp only [mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by ring
      rw [this]
      exact sum_congr rfl fun v _ => by rw [col, div_max_one (c₁ v)]
    have total₁ : ∑ v, l v * c₁ v = ∑ u, μ u * (r u - max (r u - 1) 0) := by
      have : ∑ v, l v * c₁ v = ∑ u, μ u * ∑ v, K₁ u v * l v := by
        simp only [c₁, mul_sum]; rw [sum_comm]
        exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by ring
      rw [this]
      exact sum_congr rfl fun u _ => by rw [row, div_max_one (r u)]
    have mono : ∑ v, l v * max (c₁ v - 1) 0 ≤ ∑ v, l v * max (c v - 1) 0 :=
      sum_le_sum fun v _ => mul_le_mul_of_nonneg_left
        (max_le_max (by linarith [c₁c v]) le_rfl) (l0 v)
    rw [total]
    have x1 : ∀ q g k : V → ℝ, ∑ u, q u * (g u - k u) = ∑ u, q u * g u - ∑ u, q u * k u := by
      intro q g k; rw [← sum_sub_distrib]; exact sum_congr rfl fun u _ => mul_sub _ _ _
    rw [x1] at total₁ ⊢
    linarith

end FoxLi

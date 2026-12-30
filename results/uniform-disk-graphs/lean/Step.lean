/-
Copyright (c) 2026. Released under the Apache 2.0 license.

One step of straightening: a curve that crosses the middle line of a strip becomes vertical on
one side of the line, or on both.
-/
import Push

open Set Topology

namespace DiskGraphs

variable {S : Type*} [TopologicalSpace S] [T2Space S]

/-- The curve becomes vertical on the upper side, and nothing changes on the lower side. -/
theorem half_step (Φ : OpenPartialHomeomorph (ℝ × ℝ) S) {ξ : ℝ} (hξ : (ξ, (0 : ℝ)) ∈ Φ.source)
    {K K' : Set S} (ax : ∀ᶠ q in 𝓝 (ξ, (0 : ℝ)), Φ q ∈ K ↔ q.2 = 0)
    (h : CrossAt K K' (Φ (ξ, 0))) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ Ψ : OpenPartialHomeomorph (ℝ × ℝ) S,
      (∀ x : ℝ, (x, (0 : ℝ)) ∈ Φ.source → (x, (0 : ℝ)) ∈ Ψ.source ∧ Ψ (x, 0) = Φ (x, 0)) ∧
      (∀ᶠ y in 𝓝 (0 : ℝ), 0 ≤ y → Ψ (ξ, y) ∈ K') ∧
      (∀ᶠ y in 𝓝 (0 : ℝ), y ≤ 0 → Ψ (ξ, y) = Φ (ξ, y)) ∧
      ∀ x₀ : ℝ, ε ≤ |x₀ - ξ| → (x₀, (0 : ℝ)) ∈ Φ.source →
        ∀ᶠ q in 𝓝 (x₀, (0 : ℝ)), Ψ q = Φ q := by
  -- the part of the strip near the crossing
  obtain ⟨N₁, hN₁, oN₁, in₁⟩ := eventually_nhds_iff.1 ax
  let N := N₁ ∩ {q : ℝ × ℝ | |q.1 - ξ| < ε / 2}
  have oN : IsOpen N := oN₁.inter (isOpen_lt (by fun_prop) continuous_const)
  have inN : (ξ, (0 : ℝ)) ∈ N := ⟨in₁, by simpa using ε0⟩
  let Φ₀ := Φ.restrOpen N oN
  have s₀ : ∀ q, q ∈ Φ₀.source ↔ q ∈ Φ.source ∧ q ∈ N := fun q => Iff.rfl
  obtain ⟨φ, h1, sub, h2⟩ := exists_hat Φ₀ (ξ := ξ) ((s₀ _).2 ⟨hξ, inN⟩) (K := K) (K' := K')
    (fun q hq => hN₁ q ((s₀ q).1 hq).2.1) h
  have back : ∀ Q ∈ φ.source, Φ.symm Q ∈ Φ.source ∧ |(Φ.symm Q).1 - ξ| < ε / 2 ∧
      Φ (Φ.symm Q) = Q := by
    intro Q hQ
    have a := Φ₀.map_target (sub hQ)
    have b := Φ₀.right_inv (sub hQ)
    exact ⟨((s₀ _).1 a).1, ((s₀ _).1 a).2.2, b⟩
  have h2' : ∀ q ∈ Φ.source, Φ q ∈ φ.source → q.2 ≤ 0 → φ (Φ q) = q := by
    intro q hq hQ l
    have := (h2 _ hQ).1 (by change (Φ.symm (Φ q)).2 ≤ 0; rw [Φ.left_inv hq]; exact l)
    rw [this]; exact Φ.left_inv hq
  have e0 : φ (Φ (ξ, 0)) = (ξ, 0) := h2' _ hξ h1 le_rfl
  -- the size of the push
  have ev : ∀ᶠ q in 𝓝 (ξ, (0 : ℝ)), (q ∈ Φ.source ∧ Φ q ∈ φ.source) ∧ q ∈ φ.target := by
    refine Filter.Eventually.and ?_ (φ.open_target.mem_nhds (by rw [← e0]; exact φ.map_source h1))
    exact Filter.Eventually.and (Φ.open_source.mem_nhds hξ)
      ((Φ.continuousAt hξ).preimage_mem_nhds (φ.open_source.mem_nhds h1))
  obtain ⟨r, r0, hr⟩ := Metric.eventually_nhds_iff.1 ev
  let b := min (r / 3) (ε / 2)
  have b0 : 0 < b := lt_min (by linarith) (by linarith)
  have br : b ≤ r / 3 := min_le_left _ _
  have bε : b ≤ ε / 2 := min_le_right _ _
  have box : ∀ q : ℝ × ℝ, |q.1 - ξ| ≤ b → |q.2| ≤ 2 * b →
      (q ∈ Φ.source ∧ Φ q ∈ φ.source) ∧ q ∈ φ.target := fun q a c => hr (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact max_lt (by linarith) (by linarith))
  have low : ∀ q : ℝ × ℝ, |q.1 - ξ| ≤ b → |q.2| ≤ 2 * b → q.2 ≤ 0 →
      φ (Φ q) = q ∧ φ.symm q = Φ q := by
    intro q a c l
    obtain ⟨⟨k1, k2⟩, -⟩ := box q a c
    have := h2' q k1 k2 l
    refine ⟨this, ?_⟩
    nth_rw 1 [← this]; exact φ.left_inv k2
  obtain ⟨σ, hσ⟩ := exists_shift ξ b0
  let B : Set (ℝ × ℝ) := Icc (ξ - b) (ξ + b) ×ˢ Icc (-(2 * b)) (2 * b)
  have Bt : B ⊆ φ.target := fun q hq => (box q (abs_le.2 ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩)
    (abs_le.2 hq.2)).2
  have hB : ∀ y ∉ B, σ y = y := by
    intro y hy
    rw [hσ]
    by_cases k : b ≤ |y.1 - ξ|
    · rw [lam_far k, zero_mul, add_zero]
    · by_cases k' : 2 * b ≤ |y.2|
      · rw [kap_far b0 k', mul_zero, add_zero]
      · exfalso
        have a1 := abs_lt.1 (not_le.1 k)
        have a2 := abs_lt.1 (not_le.1 k')
        exact hy ⟨⟨by linarith, by linarith⟩, a2.1.le, a2.2.le⟩
  obtain ⟨P, P1, P2⟩ := exists_conj φ σ (isCompact_Icc.prod isCompact_Icc : IsCompact B) Bt hB
  have P3 : ∀ Q ∉ φ.source, P Q = Q := fun Q hQ => P2 Q fun ⟨y, hy, e⟩ => hQ (by
    rw [← e]; exact φ.map_target (Bt hy))
  let T : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    { toFun := fun q => (q.1, q.2 - lam ξ b q.1)
      invFun := fun q => (q.1, q.2 + lam ξ b q.1)
      left_inv := fun q => by ext <;> simp
      right_inv := fun q => by ext <;> simp
      continuous_toFun := by have := lam_cont ξ b; fun_prop
      continuous_invFun := by have := lam_cont ξ b; fun_prop }
  have Ta : ∀ q, T q = (q.1, q.2 - lam ξ b q.1) := fun q => rfl
  let Ψ := (T.toOpenPartialHomeomorph.trans Φ).transHomeomorph P
  have Ψs : ∀ q, q ∈ Ψ.source ↔ T q ∈ Φ.source := fun q => by
    change q ∈ (T.toOpenPartialHomeomorph.trans Φ).source ↔ _
    rw [OpenPartialHomeomorph.trans_source]
    simp
  have Ψa : ∀ q, Ψ q = P (Φ (T q)) := fun q => rfl
  -- the push undoes the shift on the lower side
  have push : ∀ x y : ℝ, |x - ξ| ≤ b → |y| ≤ b → y ≤ lam ξ b x → -b ≤ y - lam ξ b x →
      T (x, y) ∈ Φ.source ∧ Ψ (x, y) = φ.symm (x, y) := by
    intro x y hx hy l1 l2
    have c1 : |y - lam ξ b x| ≤ b := abs_le.2 ⟨l2, by linarith⟩
    have c2 : |y - lam ξ b x| ≤ 2 * b := by linarith
    obtain ⟨⟨k1, k2⟩, -⟩ := box (x, y - lam ξ b x) hx c2
    obtain ⟨m1, -⟩ := low (x, y - lam ξ b x) hx c2 (by simp only; linarith)
    refine ⟨k1, ?_⟩
    rw [Ψa, Ta, P1 _ k2, m1, hσ]
    simp only
    rw [kap_one b0 c1, mul_one, sub_add_cancel]
  refine ⟨Ψ, fun x hx => ?_, ?_, ?_, fun x₀ hx₀ m₀ => ?_⟩
  · by_cases k : b ≤ |x - ξ|
    · have t : T (x, 0) = (x, 0) := by rw [Ta]; simp only; rw [lam_far k, sub_zero]
      refine ⟨(Ψs _).2 (by rw [t]; exact hx), ?_⟩
      rw [Ψa, t]
      by_cases m : Φ (x, 0) ∈ φ.source
      · have a := h2' _ hx m le_rfl
        rw [P1 _ m, a, hσ]
        simp only
        rw [lam_far k, zero_mul, add_zero]
        nth_rw 1 [← a]; exact φ.left_inv m
      · exact P3 _ m
    · have k' := (not_le.1 k).le
      have l := lam_le (ξ := ξ) b0 x
      obtain ⟨m1, m2⟩ := push x 0 k' (by rw [abs_zero]; exact b0.le) (lam_nonneg ..)
        (by linarith)
      refine ⟨(Ψs _).2 m1, m2.trans ?_⟩
      exact (low (x, 0) k' (by simp only [abs_zero]; linarith) le_rfl).2
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < b / 4 by linarith)] with y hy y0
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    have y1 := (abs_lt.1 hy).2
    have kξ : |ξ - ξ| ≤ b := by rw [sub_self, abs_zero]; exact b0.le
    have := (push ξ y kξ (by linarith) (by rw [lam_mid b0]; exact y1.le)
      (by rw [lam_mid b0]; linarith)).2
    rw [this]
    have m := (box (ξ, y) kξ (by simp only; linarith)).2
    exact (h2 _ (φ.map_target m)).2 (by rw [φ.right_inv m]; exact y0) (by rw [φ.right_inv m])
  · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show 0 < b / 4 by linarith)] with y hy y0
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hy
    have y1 := (abs_lt.1 hy).1
    have kξ : |ξ - ξ| ≤ b := by rw [sub_self, abs_zero]; exact b0.le
    have := (push ξ y kξ (by linarith) (by rw [lam_mid b0]; linarith)
      (by rw [lam_mid b0]; linarith)).2
    rw [this]
    exact (low (ξ, y) kξ (by simp only; linarith) y0).2
  · have near : ∀ᶠ q : ℝ × ℝ in 𝓝 (x₀, (0 : ℝ)), ε / 2 < |q.1 - ξ| :=
      (isOpen_lt continuous_const (by fun_prop)).mem_nhds (show ε / 2 < |x₀ - ξ| by linarith)
    filter_upwards [near, Φ.open_source.mem_nhds m₀] with q hq mq
    have t : T q = q := by
      rw [Ta, lam_far (by linarith), sub_zero]
    rw [Ψa, t]
    refine P3 _ fun m => ?_
    have := (back _ m).2.1
    rw [Φ.left_inv mq] at this
    linarith

/-- The curve becomes vertical on both sides. -/
theorem full_step (Φ : OpenPartialHomeomorph (ℝ × ℝ) S) {ξ : ℝ} (hξ : (ξ, (0 : ℝ)) ∈ Φ.source)
    {K K' : Set S} (ax : ∀ (Ψ : OpenPartialHomeomorph (ℝ × ℝ) S),
      (∀ x : ℝ, (x, (0 : ℝ)) ∈ Φ.source → (x, (0 : ℝ)) ∈ Ψ.source ∧ Ψ (x, 0) = Φ (x, 0)) →
      ∀ᶠ q in 𝓝 (ξ, (0 : ℝ)), Ψ q ∈ K ↔ q.2 = 0)
    (h : CrossAt K K' (Φ (ξ, 0))) {ε : ℝ} (ε0 : 0 < ε) :
    ∃ Ψ : OpenPartialHomeomorph (ℝ × ℝ) S,
      (∀ x : ℝ, (x, (0 : ℝ)) ∈ Φ.source → (x, (0 : ℝ)) ∈ Ψ.source ∧ Ψ (x, 0) = Φ (x, 0)) ∧
      (∀ᶠ y in 𝓝 (0 : ℝ), Ψ (ξ, y) ∈ K') ∧
      ∀ x₀ : ℝ, ε ≤ |x₀ - ξ| → (x₀, (0 : ℝ)) ∈ Φ.source →
        ∀ᶠ q in 𝓝 (x₀, (0 : ℝ)), Ψ q = Φ q := by
  obtain ⟨Ψ, a1, a2, a3, a4⟩ := half_step Φ hξ (ax Φ fun x hx => ⟨hx, rfl⟩) h ε0
  -- turn the strip over
  let F : ℝ × ℝ ≃ₜ ℝ × ℝ := (Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)
  have Fa : ∀ q, F q = (q.1, -q.2) := fun q => rfl
  let flip : OpenPartialHomeomorph (ℝ × ℝ) S → OpenPartialHomeomorph (ℝ × ℝ) S :=
    fun Θ => F.toOpenPartialHomeomorph.trans Θ
  have fs : ∀ Θ q, q ∈ (flip Θ).source ↔ F q ∈ Θ.source := fun Θ q => by
    change q ∈ (F.toOpenPartialHomeomorph.trans Θ).source ↔ _
    rw [OpenPartialHomeomorph.trans_source]; simp
  have fa : ∀ Θ q, flip Θ q = Θ (F q) := fun Θ q => rfl
  have F0 : ∀ x : ℝ, F (x, 0) = (x, 0) := fun x => by rw [Fa]; simp
  have Fc : ∀ x : ℝ, Filter.Tendsto F (𝓝 (x, 0)) (𝓝 (x, 0)) := fun x => by
    have := F.continuous.tendsto (x, 0); rwa [F0] at this
  have Nc : Filter.Tendsto (fun y : ℝ => -y) (𝓝 0) (𝓝 0) := by
    have := (continuous_neg (G := ℝ)).tendsto 0; rwa [neg_zero] at this
  have b0 : (ξ, (0 : ℝ)) ∈ (flip Ψ).source := by rw [fs, F0]; exact (a1 ξ hξ).1
  have bax : ∀ᶠ q in 𝓝 (ξ, (0 : ℝ)), flip Ψ q ∈ K ↔ q.2 = 0 := by
    filter_upwards [(Fc ξ).eventually (ax Ψ a1)] with q hq
    rw [fa, hq, Fa]; exact neg_eq_zero
  have bh : CrossAt K K' (flip Ψ (ξ, 0)) := by rw [fa, F0, (a1 ξ hξ).2]; exact h
  obtain ⟨Θ, c1, c2, c3, c4⟩ := half_step (flip Ψ) b0 bax bh ε0
  have back : ∀ x : ℝ, (x, (0 : ℝ)) ∈ Φ.source → (x, (0 : ℝ)) ∈ (flip Ψ).source := fun x hx => by
    rw [fs, F0]; exact (a1 x hx).1
  refine ⟨flip Θ, fun x hx => ?_, ?_, fun x₀ hx₀ m₀ => ?_⟩
  · obtain ⟨k1, k2⟩ := c1 x (back x hx)
    rw [fs, fa, F0]
    exact ⟨k1, by rw [k2, fa, F0, (a1 x hx).2]⟩
  · filter_upwards [Nc.eventually c2, Nc.eventually c3, a2] with y h1 h2 h3
    rw [fa, Fa]
    simp only
    rcases le_total 0 y with k | k
    · rw [h2 (by linarith), fa, Fa]
      simp only [neg_neg]; exact h3 k
    · exact h1 (by linarith)
  · filter_upwards [(Fc x₀).eventually (c4 x₀ hx₀ (back x₀ m₀)), a4 x₀ hx₀ m₀] with q h1 h2
    rw [fa, h1, fa]
    have : F (F q) = q := by rw [Fa, Fa]; simp
    rw [this, h2]

end DiskGraphs

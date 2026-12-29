import Uniform

namespace TrianglePacking
open Filter Topology

theorem uniform_bound (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℕ, ∀ m c : ℕ, 1 ≤ c → C*c ≤ m → cost m c ≤ ε :=
  Slit.uniform.bound ε he

theorem no_fixed_gap {c : ℕ} (hc : 1 ≤ c) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ m in atTop, L (T m+c) < (m : ℝ)-1+ε := by
  obtain ⟨C,hC⟩ := uniform_bound (ε/2) (by positivity)
  filter_upwards [eventually_ge_atTop (C*c)] with m hm
  have h := hC m c hc hm
  unfold cost at h
  linarith

theorem all_q :
    ∃ p₀ : ℕ, ∀ p q : ℕ, p₀ ≤ p → 1 ≤ q → ∀ (s : ℝ) (u w e : ℕ → ℝ),
      0 ≤ s → Pattern p q s u w e → cost ((p+1)*(q+1)-2) q < s :=
  Slit.uniform.all_q

theorem sublinear_upper (c : ℕ → ℕ) (hc : ∀ m, 1 ≤ c m)
    (h : Tendsto (fun m => (c m : ℝ) / m) atTop (𝓝 0)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ m in atTop, cost m (c m) < ε :=
  Slit.uniform.eventually_lt c hc h

/-- Theorem 1 with only the external geometric inequality as input. -/
theorem main_of_oler (ho : OlerBound) : Claim := by
  intro c hc
  refine ⟨ho.necessary c,fun h => ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [sublinear_upper c hc h ε he] with m hm
  rwa [Real.dist_eq,sub_zero,abs_of_nonneg (ho.lower m (c m)).1]

theorem fixed_cost (ho : OlerBound) {c : ℕ} (hc : 1 ≤ c) :
    Tendsto (fun m => cost m c) atTop (𝓝 0) :=
  (main_of_oler ho (fun _ => c) (fun _ => hc)).mpr
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)

end TrianglePacking

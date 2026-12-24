import CriticalAngle.Incident

/-! # The detachment angle `θ_d` and the inequality `θ_d < π/4 < θ_s` of Corollary 3

`γ = 5/4`, `ρ₀/ρ₁ ≤ 2⁻⁴⁰`, units `ρ₁ = c₁ = 1` (`IsStrong`). No cited theorem is used here: the two states (2) are
constructed for every wedge angle with `tan θ ≥ 19/20`. `D` is the case `ρ₀/ρ₁ = 2⁻⁴⁰`. -/

open Set Filter Topology Complex

namespace DetachedShock
namespace Data

variable (D : Data)

/-- The pseudo-velocity `Dϕ₁(P₀) = (u₁, 0) - P₀` of state (1) at the reflection point. -/
noncomputable def W₀ (θ : ℝ) : ℂ := (D.u₁ : ℂ) - D.P₀ θ

/-- **A state (2) at `P₀`, [B] (7.1.5)–(7.1.7).** `q = Dϕ₂(P₀)`; the uniform state is determined by `q` and
`ϕ₂(P₀) = ϕ₁(P₀)`. With `ν = D(ϕ₁ - ϕ₂)/|D(ϕ₁ - ϕ₂)|`:
* (7.1.5): `ρ₂ Dϕ₂·ν = ρ₁ Dϕ₁·ν` and equal tangential derivatives (which `W₀ - q = a ν` says);
  `ρ₂ = ρ(|Dϕ₂|², ϕ₂)` by (2.2.9), with a positive `c²`;
* (7.1.6): `Dϕ₁·ν > Dϕ₂·ν > 0`;
* (7.1.7): `Dϕ₂·ν_w = 0`. -/
def IsState₂ (θ : ℝ) (q : ℂ) : Prop :=
  ∃ ν : ℂ, normSq ν = 1 ∧ (∃ a : ℝ, 0 < a ∧ D.W₀ θ - q = a * ν) ∧
    0 < D.cSq (normSq q) (D.φ₁ (D.P₀ θ)) ∧
    D.ρ (normSq q) (D.φ₁ (D.P₀ θ)) * dot q ν = D.ρ₁ * dot (D.W₀ θ) ν ∧
    dot q ν < dot (D.W₀ θ) ν ∧ 0 < dot q ν ∧ dot q (wedgeNormal θ) = 0

/-- Angles in `(0, π/2)` above which there are always two states (2) at `P₀`. -/
def twoStateAngles : Set ℝ :=
  {θ' | θ' ∈ Ioo 0 (Real.pi / 2) ∧ ∀ θ ∈ Ioo θ' (Real.pi / 2),
    ∃ q q' : ℂ, q ≠ q' ∧ D.IsState₂ θ q ∧ D.IsState₂ θ q'}

/-- **The detachment angle `θ_d`**: the smallest angle above which two states (2) exist at `P₀`.
`θd_eq_of_localTheory` shows that this is the angle of [B] Theorem 7.1.1. -/
noncomputable def θd : ℝ := sInf D.twoStateAngles

theorem twoStateAngles_bdd : BddBelow D.twoStateAngles := ⟨0, fun _ h => h.1.1.le⟩

theorem θd_nonneg : 0 ≤ D.θd := Real.sInf_nonneg fun _ h => h.1.1.le

/-- The clauses (a) and (b) of [B] Theorem 7.1.1 that single out the detachment angle: "(a) For each
θ_w ∈ (θ_w^d, π/2), there are exactly two states (2) satisfying (7.1.5)–(7.1.7) …
(b) For the detachment angle θ_w = θ_w^d, there exists the unique state (2)". -/
def LocalTheory (θ' : ℝ) : Prop :=
  θ' ∈ Ioo 0 (Real.pi / 2) ∧
    (∀ θ ∈ Ioo θ' (Real.pi / 2),
      ∃ q q' : ℂ, q ≠ q' ∧ ∀ p, D.IsState₂ θ p ↔ p = q ∨ p = q') ∧
    ∃! q : ℂ, D.IsState₂ θ' q

/-- An angle with the properties in [B] Theorem 7.1.1 (a), (b) is `θd`. -/
theorem θd_eq_of_localTheory {θ' : ℝ} (h : D.LocalTheory θ') : D.θd = θ' := by
  obtain ⟨h0, ha, q₀, -, hq₀⟩ := h
  have hmem : θ' ∈ D.twoStateAngles := ⟨h0, fun θ hθ => by
    obtain ⟨q, q', hne, hq⟩ := ha θ hθ
    exact ⟨q, q', hne, (hq q).2 (Or.inl rfl), (hq q').2 (Or.inr rfl)⟩⟩
  refine le_antisymm (csInf_le D.twoStateAngles_bdd hmem) (le_csInf ⟨_, hmem⟩ fun t ht => ?_)
  by_contra hlt
  obtain ⟨q, q', hne, hq, hq'⟩ := ht.2 θ' ⟨not_le.1 hlt, h0.2⟩
  exact hne ((hq₀ q hq).trans (hq₀ q' hq').symm)

end Data

namespace Example

/-- **Two shock states along a wall**, for `γ = 5/4`. Upstream speed `M`, `M² > 7`; `a` is the
component of the upstream velocity along the wall, `4M² ≤ 9a²`. The mass balance
`ρ(v)(v a - v²) = M² - v a` has two roots in `(0, a)`. -/
theorem two_roots {M2 a : ℝ} (ha : 0 < a) (hM : 7 < M2) (hk : 4 * M2 ≤ 9 * a ^ 2)
    (hb : a ^ 2 < M2) :
    ∃ v v' : ℝ, 0 < v ∧ v < v' ∧ v' < a ∧
      (1 + (M2 - v ^ 2) / 8) ^ 4 * (v * a - v ^ 2) = M2 - v * a ∧
      (1 + (M2 - v' ^ 2) / 8) ^ 4 * (v' * a - v' ^ 2) = M2 - v' * a := by
  set G : ℝ → ℝ := fun v => (1 + (M2 - v ^ 2) / 8) ^ 4 * (v * a - v ^ 2) - (M2 - v * a) with hG
  have hcont : Continuous G := by fun_prop
  set m := M2 / (4 * a) with hm
  have hm0 : 0 < m := by positivity
  have hma : m * a = M2 / 4 := by rw [hm]; field_simp
  have hm2 : m ^ 2 ≤ 9 / 64 * M2 := by
    rw [hm, div_pow, div_le_iff₀ (by positivity)]
    nlinarith
  have hmlt : m < a := by
    rw [hm, div_lt_iff₀ (by positivity)]
    nlinarith
  have hGm : 0 < G m := by
    have h1 : (7 / 4 : ℝ) ≤ 1 + (M2 - m ^ 2) / 8 := by linarith
    have h2 : (9 : ℝ) ≤ (1 + (M2 - m ^ 2) / 8) ^ 4 :=
      le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h1 4)
    have h3 : 7 / 64 * M2 ≤ m * a - m ^ 2 := by linarith
    have h4 : 9 * (7 / 64 * M2) ≤ (1 + (M2 - m ^ 2) / 8) ^ 4 * (m * a - m ^ 2) :=
      mul_le_mul h2 h3 (by linarith) (by linarith)
    simp only [hG]
    linarith
  have hG0 : G 0 < 0 := by simp only [hG]; ring_nf; linarith
  have hGa : G a < 0 := by
    have : G a = -(M2 - a ^ 2) := by simp only [hG]; ring
    linarith
  obtain ⟨v, hv, hv0⟩ := intermediate_value_Ioo hm0.le hcont.continuousOn
    (show (0 : ℝ) ∈ Ioo (G 0) (G m) from ⟨hG0, hGm⟩)
  obtain ⟨w, hw, hw0⟩ := intermediate_value_Ioo' hmlt.le hcont.continuousOn
    (show (0 : ℝ) ∈ Ioo (G a) (G m) from ⟨hGa, hGm⟩)
  exact ⟨v, w, hv.1, hv.2.trans hw.1, hw.2, sub_eq_zero.1 hv0, sub_eq_zero.1 hw0⟩

/-- **The case of Corollary 3** in the units `ρ₁ = c₁ = 1`: `γ = 5/4` and `ρ₀ ≤ 2⁻⁴⁰`. -/
structure IsStrong (D : Data) : Prop where
  γ : D.γ = 5 / 4
  ρ₁ : D.ρ₁ = 1
  ρ₀ : D.ρ₀ ≤ (1 / 2) ^ 40

section
variable {D : Data}

theorem IsStrong.r_lt (h : IsStrong D) : D.ρ₀ < 1 / 1000 := h.ρ₀.trans_lt (by norm_num)

theorem IsStrong.c₁sq (h : IsStrong D) : D.c₁sq = 1 := by rw [Data.c₁sq, h.ρ₁, Real.one_rpow]

/-- `k^(1/4) ≤ 2⁻¹⁰`. -/
theorem IsStrong.root (h : IsStrong D) : D.ρ₀ ^ (D.γ - 1) ≤ (1 / 2) ^ 10 := by
  rw [h.γ, show ((5 : ℝ) / 4 - 1) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
  calc D.ρ₀ ^ ((4 : ℕ) : ℝ)⁻¹ ≤ (((1 / 2 : ℝ) ^ 10) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ := by
        refine Real.rpow_le_rpow D.ρ₀_pos.le (h.ρ₀.trans_eq (by norm_num)) (by positivity)
    _ = _ := Real.pow_rpow_inv_natCast (by positivity) (by norm_num)

theorem IsStrong.X_sq_gt (h : IsStrong D) : 799 / 100 < D.ξ₀ ^ 2 := by
  have h1 := D.ξ₀_sq h.ρ₁
  have h2 := h.root
  rw [h.γ] at h1 h2
  have h3 : (1 / 2 : ℝ) ^ 10 < 1 / 1000 := by norm_num
  have h4 := mul_nonneg (sq_nonneg D.ρ₀) (sq_nonneg D.ξ₀)
  linarith

/-- `u₁² > 7`; as `ρ₀/ρ₁` decreases, `u₁²` increases to `8`. -/
theorem IsStrong.u₁_sq_gt (h : IsStrong D) : 7 < D.u₁ ^ 2 := by
  have h1 := h.X_sq_gt
  have h2 := h.r_lt
  have h3 := D.ρ₀_pos
  rw [D.u₁_eq h.ρ₁, mul_pow]
  have h4 : (998 / 1000 : ℝ) ≤ (1 - D.ρ₀) ^ 2 := by nlinarith
  nlinarith

theorem IsStrong.exponent (h : IsStrong D) : 1 / (D.γ - 1) = ((4 : ℕ) : ℝ) := by
  rw [h.γ]; norm_num

/-- A steady shock turns the stream by every angle in `(0, π/2)` with `cos² ≥ 4/9`. -/
theorem IsStrong.mem_turnAngles (h : IsStrong D) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2)
    (hc : 4 ≤ 9 * Real.cos θ ^ 2) : θ ∈ D.turnAngles := by
  have hu := D.u₁_pos
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsin : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hsc := Real.sin_sq_add_cos_sq θ
  obtain ⟨v, v', hv0, hvv, hva, hv, -⟩ := two_roots (M2 := D.u₁ ^ 2) (a := D.u₁ * Real.cos θ)
    (by positivity) h.u₁_sq_gt (by nlinarith [sq_nonneg D.u₁])
    (by have : 0 < D.u₁ ^ 2 * Real.sin θ ^ 2 := by positivity
        nlinarith)
  have hvu : v < D.u₁ := (hvv.trans hva).trans_le (mul_le_of_le_one_right hu.le (Real.cos_le_one θ))
  refine ⟨⟨h0.le, h1.le⟩, v, hv0, (D.shock_polar_iff hv0.le hvu).2 ?_⟩
  have hR : (D.c₁sq + (D.γ - 1) / 2 * (D.u₁ ^ 2 - v ^ 2)) ^ (1 / (D.γ - 1))
      = (1 + (D.u₁ ^ 2 - v ^ 2) / 8) ^ 4 := by
    rw [h.exponent, Real.rpow_natCast, h.c₁sq]
    congr 1
    rw [h.γ]; ring
  have hp : 0 < (1 + (D.u₁ ^ 2 - v ^ 2) / 8) ^ 4 := by
    have : v ^ 2 < D.u₁ ^ 2 := by gcongr
    have : 0 < 1 + (D.u₁ ^ 2 - v ^ 2) / 8 := by linarith
    positivity
  simp only [Data.polarX, hR]
  rw [h.ρ₁, eq_div_iff (by positivity)]
  linear_combination hv

theorem IsStrong.lt_θs (h : IsStrong D) : Real.pi / 4 < D.θs := by
  have hpi := Real.pi_pos
  have h1 : Real.arccos (2 / 3) ∈ D.turnAngles := by
    refine h.mem_turnAngles (Real.arccos_pos.2 (by norm_num))
      (Real.arccos_lt_pi_div_two.2 (by norm_num)) ?_
    rw [Real.cos_arccos (by norm_num) (by norm_num)]; norm_num
  refine lt_of_lt_of_le ?_ (le_csSup D.turnAngles_bdd h1)
  rw [← Real.arccos_cos (by positivity : 0 ≤ Real.pi / 4) (by linarith), Real.cos_pi_div_four]
  refine Real.arccos_lt_arccos (by norm_num) ?_ ?_
  · have := Real.lt_sqrt (by norm_num : (0 : ℝ) ≤ 4 / 3) (y := 2)
    linarith [this.2 (by norm_num)]
  · have := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)).2 (by norm_num : (2 : ℝ) < 2 ^ 2)
    linarith

/-- A root of the mass balance gives a state (2) at `P₀`, with pseudo-velocity `-w (cos θ, sin θ)`. -/
theorem IsStrong.state_of_root (h : IsStrong D) {θ M2 a w : ℝ} (hWn : normSq (D.W₀ θ) = M2)
    (hWa : (D.W₀ θ).re * Real.cos θ + (D.W₀ θ).im * Real.sin θ = -a) (hb : a ^ 2 < M2)
    (hw0 : 0 < w) (hwa : w < a)
    (hw : (1 + (M2 - w ^ 2) / 8) ^ 4 * (w * a - w ^ 2) = M2 - w * a) :
    D.IsState₂ θ ((-w : ℝ) * wedgeDir θ) := by
  have hqn : normSq (((-w : ℝ) : ℂ) * wedgeDir θ) = w ^ 2 := by
    rw [Data.normSq_polar]; ring
  have hWq : dot (D.W₀ θ) (((-w : ℝ) : ℂ) * wedgeDir θ) = w * a := by
    simp only [dot, wedgeDir, re_ofReal_mul, im_ofReal_mul]; linear_combination (-w) * hWa
  have hcS : D.cSq (normSq (((-w : ℝ) : ℂ) * wedgeDir θ)) (D.φ₁ (D.P₀ θ))
      = 1 + (M2 - w ^ 2) / 8 := by
    rw [D.cSq_of_eq, h.c₁sq, hqn]
    rw [h.γ, show (D.u₁ : ℂ) - D.P₀ θ = D.W₀ θ from rfl, hWn]; ring
  have hslip : dot (((-w : ℝ) : ℂ) * wedgeDir θ) (wedgeNormal θ) = 0 := by
    simp only [dot, wedgeDir, wedgeNormal, re_ofReal_mul, im_ofReal_mul]; ring
  unfold Data.IsState₂
  generalize ((-w : ℝ) : ℂ) * wedgeDir θ = q at *
  generalize D.W₀ θ = W at *
  have hw2 : w ^ 2 < M2 := lt_trans (by gcongr) hb
  have hdiff : normSq (W - q) = M2 - 2 * (w * a) + w ^ 2 := by
    rw [← hWn, ← hqn, ← hWq]; simp only [normSq_apply, sub_re, sub_im, dot]; ring
  have hpos : 0 < normSq (W - q) := by rw [hdiff]; nlinarith [sq_nonneg (a - w)]
  set l := Real.sqrt (normSq (W - q)) with hl
  have hl0 : 0 < l := Real.sqrt_pos.2 hpos
  have hl2 : l * l = normSq (W - q) := Real.mul_self_sqrt hpos.le
  have hqν : dot q (((l⁻¹ : ℝ) : ℂ) * (W - q)) = l⁻¹ * (w * a - w ^ 2) := by
    rw [← hWq, ← hqn, normSq_apply]
    simp only [dot, re_ofReal_mul, im_ofReal_mul, sub_re, sub_im]; ring
  have hWν : dot W (((l⁻¹ : ℝ) : ℂ) * (W - q)) = l⁻¹ * (M2 - w * a) := by
    rw [← hWq, ← hWn, normSq_apply]
    simp only [dot, re_ofReal_mul, im_ofReal_mul, sub_re, sub_im]; ring
  refine ⟨((l⁻¹ : ℝ) : ℂ) * (W - q), ?_, ⟨l, hl0, ?_⟩, ?_, ?_, ?_, ?_, hslip⟩
  · rw [normSq_mul, normSq_ofReal, ← hl2]; field_simp
  · rw [← mul_assoc, ← ofReal_mul, mul_inv_cancel₀ hl0.ne', ofReal_one, one_mul]
  · rw [hcS]; linarith
  · rw [hqν, hWν, Data.ρ, hcS, h.exponent, Real.rpow_natCast, h.ρ₁]
    linear_combination l⁻¹ * hw
  · rw [hqν, hWν]
    exact mul_lt_mul_of_pos_left (by rw [hdiff] at hpos; linarith) (inv_pos.2 hl0)
  · rw [hqν]
    exact mul_pos (inv_pos.2 hl0) (by nlinarith)

/-- The inequalities for `two_roots` at `P₀`, with `T = tan² θ`. -/
theorem ineq_k {r T : ℝ} (hr : 0 < r) (hr1 : r < 1) (hT : 361 / 400 ≤ T) :
    4 * ((r ^ 2 + T) * (1 + T)) ≤ 9 * (r + T) ^ 2 := by
  have hT0 : 0 < T := by linarith
  have h1 : 0 < r * T * (18 - 4 * r) := mul_pos (mul_pos hr hT0) (by linarith)
  have h2 : 0 < T * (5 * T - 4) := mul_pos hT0 (by linarith)
  have h3 := sq_nonneg r
  linarith

theorem ineq_b {r T : ℝ} (hr : r < 1) (hT : 0 < T) :
    (r + T) ^ 2 < (r ^ 2 + T) * (1 + T) := by
  have : 0 < T * (1 - r) ^ 2 := mul_pos hT (pow_pos (by linarith) 2)
  linarith

/-- **Two states (2) at `P₀`** for every wedge angle below `π/2` with `tan θ ≥ 19/20`. -/
theorem IsStrong.two_states (h : IsStrong D) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < Real.pi / 2) (ht : 19 / 20 ≤ Real.tan θ) :
    ∃ q q' : ℂ, q ≠ q' ∧ D.IsState₂ θ q ∧ D.IsState₂ θ q' := by
  have hcos : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩
  have hsc := Real.sin_sq_add_cos_sq θ
  have hs : Real.sin θ = Real.tan θ * Real.cos θ := (Real.tan_mul_cos hcos.ne').symm
  have hWre : (D.W₀ θ).re = -(D.ξ₀ * D.ρ₀) := by
    simp only [Data.W₀, Data.P₀, wedgeDir, sub_re, re_ofReal_mul, ofReal_re]
    rw [D.u₁_eq h.ρ₁, div_mul_cancel₀ _ hcos.ne']; ring
  have hWim : (D.W₀ θ).im = -(D.ξ₀ * Real.tan θ) := by
    simp only [Data.W₀, Data.P₀, wedgeDir, sub_im, im_ofReal_mul, ofReal_im]
    show 0 - D.ξ₀ / Real.cos θ * Real.sin θ = _
    rw [hs]; field_simp; ring
  generalize Real.tan θ = t at *
  have hT : 361 / 400 ≤ t ^ 2 := by nlinarith
  have hT0 : 0 < t ^ 2 := by linarith
  have hX := sq_pos_of_pos D.ξ₀_pos
  have hWn : normSq (D.W₀ θ) = D.ξ₀ ^ 2 * (D.ρ₀ ^ 2 + t ^ 2) := by
    rw [normSq_apply, hWre, hWim]; ring
  have hWa : (D.W₀ θ).re * Real.cos θ + (D.W₀ θ).im * Real.sin θ
      = -(D.ξ₀ * Real.cos θ * (D.ρ₀ + t ^ 2)) := by rw [hWre, hWim, hs]; ring
  have hc2 : Real.cos θ ^ 2 * (1 + t ^ 2) = 1 := by rw [hs] at hsc; linarith
  have ha0 : 0 < D.ξ₀ * Real.cos θ * (D.ρ₀ + t ^ 2) :=
    mul_pos (mul_pos D.ξ₀_pos hcos) (by linarith [D.ρ₀_pos])
  have ha2 : (D.ξ₀ * Real.cos θ * (D.ρ₀ + t ^ 2)) ^ 2 * (1 + t ^ 2) = D.ξ₀ ^ 2 * (D.ρ₀ + t ^ 2) ^ 2 := by
    linear_combination D.ξ₀ ^ 2 * (D.ρ₀ + t ^ 2) ^ 2 * hc2
  have hp : 0 < 1 + t ^ 2 := by linarith
  have hM : 7 < D.ξ₀ ^ 2 * (D.ρ₀ ^ 2 + t ^ 2) := by
    have h3 : 361 / 400 ≤ D.ρ₀ ^ 2 + t ^ 2 := by linarith [sq_nonneg D.ρ₀]
    have h4 := mul_le_mul h.X_sq_gt.le h3 (by norm_num) hX.le
    linarith
  have hb : (D.ξ₀ * Real.cos θ * (D.ρ₀ + t ^ 2)) ^ 2 < D.ξ₀ ^ 2 * (D.ρ₀ ^ 2 + t ^ 2) := by
    refine lt_of_mul_lt_mul_right ?_ hp.le
    rw [ha2, mul_assoc]
    exact mul_lt_mul_of_pos_left (ineq_b (by linarith [h.r_lt]) hT0) hX
  have hk : 4 * (D.ξ₀ ^ 2 * (D.ρ₀ ^ 2 + t ^ 2)) ≤ 9 * (D.ξ₀ * Real.cos θ * (D.ρ₀ + t ^ 2)) ^ 2 := by
    refine le_of_mul_le_mul_right ?_ hp
    rw [mul_assoc 9, ha2]
    have := mul_le_mul_of_nonneg_left (ineq_k D.ρ₀_pos (by linarith [h.r_lt]) hT) hX.le
    linarith
  obtain ⟨v, v', hv0, hvv, hva, hv, hv'⟩ := two_roots ha0 hM hk hb
  refine ⟨_, _, ?_, h.state_of_root hWn hWa hb hv0 (hvv.trans hva) hv,
    h.state_of_root hWn hWa hb (hv0.trans hvv) hva hv'⟩
  intro he
  have h2 := congrArg Complex.re he
  simp only [wedgeDir, re_ofReal_mul] at h2
  have := mul_right_cancel₀ hcos.ne' h2
  linarith

theorem IsStrong.θd_lt (h : IsStrong D) : D.θd < Real.pi / 4 := by
  have hpi := Real.pi_pos
  have h1 : Real.arctan (19 / 20) < Real.pi / 4 := by
    rw [← Real.arctan_one]; exact Real.arctan_strictMono (by norm_num)
  refine lt_of_le_of_lt (csInf_le D.twoStateAngles_bdd ?_) h1
  refine ⟨⟨Real.arctan_pos.2 (by norm_num), Real.arctan_lt_pi_div_two _⟩, fun θ hθ => ?_⟩
  have h0 : 0 < θ := lt_trans (Real.arctan_pos.2 (by norm_num)) hθ.1
  refine h.two_states h0 hθ.2 ?_
  rw [← Real.tan_arctan (19 / 20)]
  exact (Real.tan_lt_tan_of_lt_of_lt_pi_div_two (Real.neg_pi_div_two_lt_arctan _) hθ.2 hθ.1).le

end

/-- `r = ρ₀ = 2⁻⁴⁰`. -/
noncomputable def r : ℝ := (1 / 2) ^ 40

/-- `ξ₁⁰`, from the relations of the incident shock. -/
noncomputable def X : ℝ := Real.sqrt (8 * (1 - (1 / 2) ^ 10) / (1 - r ^ 2))

theorem r_pos : 0 < r := by unfold r; positivity
theorem r_lt : r < 1 / 1000 := by unfold r; norm_num

theorem X_sq : X ^ 2 = 8 * (1 - (1 / 2) ^ 10) / (1 - r ^ 2) :=
  Real.sq_sqrt (by unfold r; norm_num)

theorem X_sq_mul : X ^ 2 * (1 - r ^ 2) = 8 * (1 - (1 / 2) ^ 10) := by
  rw [X_sq]
  exact div_mul_cancel₀ _ (by unfold r; norm_num)

theorem X_sq_gt : 799 / 100 < X ^ 2 := by rw [X_sq]; unfold r; norm_num

theorem X_pos : 0 < X := Real.sqrt_pos.2 (by unfold r; norm_num)

/-- The example: `γ = 5/4`, `ρ₁ = 1`, `ρ₀ = 2⁻⁴⁰`. -/
noncomputable def D : Data where
  γ := 5 / 4
  ρ₀ := r
  ρ₁ := 1
  u₁ := (1 - r) * X
  ξ₀ := X
  one_lt_γ := by norm_num
  ρ₀_pos := r_pos
  ρ₀_lt := by linarith [r_lt]
  u₁_pos := mul_pos (by linarith [r_lt]) X_pos
  bernoulli := by
    have h : r ^ ((5 : ℝ) / 4 - 1) = (1 / 2) ^ 10 := by
      rw [show r = ((1 / 2 : ℝ) ^ 10) ^ 4 by unfold r; norm_num,
        show ((5 : ℝ) / 4 - 1) = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
      exact Real.pow_rpow_inv_natCast (by positivity) (by norm_num)
    rw [h, Real.one_rpow]
    linear_combination (-1 / 8) * X_sq_mul
  mass := by ring

theorem isStrong : IsStrong D := ⟨rfl, rfl, le_rfl⟩

/-- **The example.** `θ_d < π/4 < θ_s`. -/
theorem θd_lt_θs : D.θd < Real.pi / 4 ∧ Real.pi / 4 < D.θs := ⟨isStrong.θd_lt, isStrong.lt_θs⟩

end Example
end DetachedShock

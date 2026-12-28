import AbsResponse
import TripleCost

/-! The law may be clipped or have atoms at either endpoint. Only
interior cells near the support of a response enter a difference. -/
namespace Traffic.V2.LevelWeights
noncomputable section
open Response WidthMass CurlSums

structure Params where
  γ : ℝ
  κ : ℝ
  m : ℝ
  ξ : ℝ
  c : ℝ
  U : ℝ
  τ : ℝ
  ν : ℝ
  L : ℕ
  hg : 0 < γ
  hk : 0 < κ
  hx : 0 < ξ
  ht : 0 < τ
  hn : 0 < ν
  small : 32 * (1 + γ + κ) * τ ≤ ξ
  xc : 4 * ξ ≤ c
  cu : 4 * c ≤ U
  cap_eq : (L : ℝ) * τ = U

namespace Params
variable (s : Params)

theorem hc : 0 < s.c := by linarith only [s.hx, s.xc]
theorem hU : 0 < s.U := by linarith only [s.hc, s.cu]
theorem cU : s.c ≤ s.U := by linarith only [s.hc, s.cu]
theorem tiny : 4 * s.τ ≤ s.ξ := by
  linarith only [s.small, s.ht, mul_pos s.hg s.ht, mul_pos s.hk s.ht]

def p (l : ℕ) := (l : ℝ) * s.τ
def r (l : ℕ) := R s.ξ s.c s.U (s.p l)
def b (l : ℕ) := θ s.ξ s.U (s.p l)
def outerW (μ : ℕ → ℝ) (l : ℕ) := μ l * s.r l
def midW (μ : ℕ → ℝ) (l : ℕ) := μ (l + 1) * s.b (l + 1)

def Paid (l : ℕ) : Prop := s.ξ / 2 ≤ s.p l ∧ s.p l ≤ 7 * s.U / 8

theorem p_nn (l : ℕ) : 0 ≤ s.p l := mul_nonneg (Nat.cast_nonneg _) s.ht.le
theorem succ (l : ℕ) : s.p (l+1) = s.p l + s.τ := by
  simp [p, add_mul]
theorem r_unit (l : ℕ) : 0 ≤ s.r l ∧ s.r l ≤ 1 :=
  ⟨R_nonneg .., R_le_one ..⟩

theorem interior {l : ℕ} (h : s.Paid l) : 3 ≤ l ∧ l + 2 ≤ s.L := by
  have h₁ : (3 : ℝ) * s.τ ≤ (l : ℝ) * s.τ := by
    change _ ≤ s.p l
    linarith only [h.1, s.small, s.ht, mul_pos s.hg s.ht, mul_pos s.hk s.ht]
  have h₂ : ((l : ℝ) + 2) * s.τ ≤ (s.L : ℝ) * s.τ := by
    rw [s.cap_eq, add_mul]
    change s.p l + _ ≤ _
    linarith only [h.2, s.tiny, s.xc, s.cu, s.hU]
  exact ⟨by exact_mod_cast (le_of_mul_le_mul_right h₁ s.ht),
    by exact_mod_cast (le_of_mul_le_mul_right h₂ s.ht)⟩

theorem prev_mid (μ : ℕ → ℝ) (l : ℕ) :
    prev (s.midW μ) l = μ l * s.b l := by
  cases l with
  | zero =>
    have h : s.p 0 ≤ 2 * s.ξ := by simp [p, s.hx.le]
    rw [prev_zero, b, θ_zero_left s.hx h, mul_zero]
  | succ => rfl

theorem outer_off (μ : ℕ → ℝ) {l : ℕ} (h : ¬s.Paid l) :
    s.outerW μ l = 0 ∧ prev (s.outerW μ) l = 0 := by
  have z {j : ℕ} (h₁ : s.p j ≤ s.p l) (h₂ : s.p l ≤ s.p j + s.τ) :
      s.outerW μ j = 0 := by
    have hn : s.r j = 0 := by
      by_contra hn
      have hp := (R_pos_iff s.hc s.hU).mp (lt_of_le_of_ne (s.r_unit j).1 (Ne.symm hn))
      exact h ⟨by linarith only [hp.1, h₁, s.hx],
        by linarith only [hp.2, h₂, s.tiny, s.xc, s.cu, s.hU]⟩
    rw [outerW, hn, mul_zero]
  refine ⟨z le_rfl (le_add_of_nonneg_right s.ht.le), ?_⟩
  cases l with
  | zero => rfl
  | succ j => exact z (by rw [s.succ]; exact le_add_of_nonneg_right s.ht.le) (s.succ j).le

theorem mid_off (μ : ℕ → ℝ) {l : ℕ} (h : ¬s.Paid l) :
    s.midW μ l = 0 ∧ prev (s.midW μ) l = 0 := by
  have z {j : ℕ} (h₁ : s.p l ≤ s.p j) (h₂ : s.p j ≤ s.p l + s.τ) :
      s.b j = 0 := by
    by_contra hn
    have hp := (θ_pos_iff s.hx s.hU).mp
      (lt_of_le_of_ne (θ_nonneg (s.p_nn j)) (Ne.symm hn))
    exact h ⟨by linarith only [hp.1, h₂, s.tiny, s.hx],
      by linarith only [hp.2, h₁, s.hU]⟩
  rw [midW, s.prev_mid, z (by rw [s.succ]; exact le_add_of_nonneg_right s.ht.le)
      (s.succ l).le, z le_rfl (le_add_of_nonneg_right s.ht.le), mul_zero, mul_zero]
  exact ⟨rfl, rfl⟩

end Params

structure Cell (s : Params) (μ : ℕ → ℝ) : Prop where
  nn : ∀ l ≤ s.L, 0 ≤ μ l
  clock : ∃ t : ℝ, 2 * s.c ≤ Real.exp (t - s.m - s.ν) ∧
    ∀ l : ℕ, 2 ≤ l → l + 2 ≤ s.L →
      Bounds s.γ s.κ s.m t s.τ s.ν l ∧
      μ l = mass s.γ s.κ s.m t s.τ s.ν l ∧
      μ (l+1) = mass s.γ s.κ s.m t s.τ s.ν (l+1)

namespace Cell
variable {s : Params} {μ : ℕ → ℝ} (a : Cell s μ) {l : ℕ}
include a

theorem outer_weight : Weight s.L (s.outerW μ) := by
  refine ⟨fun j hj => mul_nonneg (a.nn j hj) (s.r_unit j).1,
    (s.outer_off μ ?_).1, (s.outer_off μ ?_).1⟩
  · intro h
    have := s.interior h
    omega
  · intro h
    have := s.interior h
    omega

theorem mid_weight : Weight s.L (s.midW μ) := by
  refine ⟨?_, (s.mid_off μ ?_).1, (s.mid_off μ ?_).1⟩
  · intro j hj
    by_cases h : s.Paid j
    · have := s.interior h
      exact mul_nonneg (a.nn (j+1) (by omega)) (θ_nonneg (s.p_nn _))
    · exact (s.mid_off μ h).1.ge
  · intro h
    have := s.interior h
    omega
  · intro h
    have := s.interior h
    omega

theorem outer_step (hl : l ≤ s.L) :
    s.outerW μ l - prev (s.outerW μ) l ≤ (8 * s.γ + 1) / s.c * s.τ * μ l ∧
    |s.outerW μ l - prev (s.outerW μ) l| ≤ AbsResponse.A s.γ s.κ s.c * s.τ * μ l := by
  have hg := s.hg
  have hk := s.hk
  have hc := s.hc
  have ht := s.ht
  have hm := a.nn l hl
  by_cases h : s.Paid l
  · have hi := s.interior h
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show l ≠ 0 by omega)
    obtain ⟨t, -, hp⟩ := a.clock
    obtain ⟨b, h₁, h₂⟩ := hp j (by omega) (by omega)
    rw [prev_succ, Params.outerW, Params.outerW, Params.r, Params.r, s.succ,
      Params.p, h₁, h₂]
    refine ⟨?_, AbsResponse.mass_R b s.hx s.hc s.cU s.hg s.hk s.ht s.small⟩
    have ht' := Response.outer s.hx.le s.hc s.hU s.ht.le
      (add_nonneg (s.p_nn j) s.ht.le) b.next_nonneg s.hg.le b.drop
    rw [add_sub_cancel_right] at ht'
    exact ht'.trans_eq (by ring)
  · rw [(s.outer_off μ h).1, (s.outer_off μ h).2, sub_zero, abs_zero]
    unfold AbsResponse.A
    constructor <;> positivity

theorem mid_step (hl : l ≤ s.L) :
    s.midW μ l ≤ 10 * s.U * μ l ∧
    |prev (s.midW μ) l - s.midW μ l| ≤ AbsResponse.M s.γ s.κ * s.τ * μ l ∧
    (s.p l ≤ s.U / 2 →
      s.midW μ l ≤ 10 * s.U * μ l * s.r l ∧
      prev (s.midW μ) l - s.midW μ l ≤ (4 * s.κ + 4) * s.τ * μ l * s.r l) := by
  have hg := s.hg
  have hk := s.hk
  have hU := s.hU
  have ht := s.ht
  have hm := a.nn l hl
  have hr := (s.r_unit l).1
  by_cases h : s.Paid l
  · have hi := s.interior h
    obtain ⟨t, he, hp⟩ := a.clock
    obtain ⟨b, h₁, h₂⟩ := hp l (by omega) hi.2
    have hcut : s.ξ ≤ s.p l ∨ s.p l + s.τ ≤ 2 * s.ξ := by
      by_cases hv : s.ξ ≤ s.p l
      · exact Or.inl hv
      · right; linarith only [s.tiny, s.hx, hv]
    rw [s.prev_mid, Params.midW, Params.b, Params.b, s.succ, h₁, h₂]
    have hpair :
        θ s.ξ s.U (s.p l + s.τ) = 0 ∨
        mass s.γ s.κ s.m t s.τ s.ν (l+1) ≤ 2 * mass s.γ s.κ s.m t s.τ s.ν l :=
      hcut.symm.imp (θ_zero_left s.hx) (fun h => (b.comparable hg hk ht s.small h).2)
    have hmul := mul_nonneg (by positivity : 0 ≤ 10 * s.U) b.nonneg
    refine ⟨?_, AbsResponse.mass_θ b s.hx hU hg hk ht s.small, ?_⟩
    · rcases hpair with hz | hv
      · rw [hz, mul_zero]
        exact hmul
      · have hθ := θ_le_U (ξ := s.ξ) hU (add_nonneg (s.p_nn l) ht.le)
        have hu := mul_le_mul hv hθ (θ_nonneg (add_nonneg (s.p_nn l) ht.le))
          (mul_nonneg (by norm_num) b.nonneg)
        linarith only [hu, hmul]
    intro hsmall
    constructor
    · rcases hpair with hz | hv
      · rw [hz, mul_zero]
        exact mul_nonneg hmul hr
      · exact Response.forward s.hx s.hc s.cU ht.le s.tiny (s.p_nn l) b.nonneg hv hsmall
    · apply Response.middle_R s.hx s.hc hU ht.le (s.p_nn l) b.nonneg hk.le b.excess hsmall
      by_cases hlow : s.c + s.ξ ≤ s.p l
      · exact Or.inl hlow
      right
      constructor
      · apply b.right_of_exp ht s.hn
        rw [Nat.cast_add, Nat.cast_ofNat, add_mul]
        change s.p l + _ ≤ _
        linarith only [hlow, s.tiny, s.xc, s.hx, he]
      · linarith only [hlow, s.tiny, s.xc, s.hx, s.cu]
  · rw [(s.mid_off μ h).1, (s.mid_off μ h).2, sub_zero, abs_zero]
    unfold AbsResponse.M
    exact ⟨by positivity, by positivity, fun _ => ⟨by positivity, by positivity⟩⟩

end Cell

variable {s : Params} {μ σ π : ℕ → ℝ} {i j k : ℕ}

theorem signed (a : Cell s μ) (b : Cell s σ) (d : Cell s π)
    (hi : i ≤ s.L) (hj : j ≤ s.L) (hk : k ≤ s.L) (hs : s.p j ≤ s.U / 2) :
    TripleCost.Signed (s.outerW μ) (s.midW σ) (s.outerW π) i j k
      (μ i) (σ j) (π k) (s.r i) (s.r j) (s.r k) s.τ
      (10*s.U) (4*s.κ+4) ((8*s.γ+1)/s.c) := by
  have hU := s.hU
  have hg := s.hg
  have hκ := s.hk
  have hc := s.hc
  have h := (b.mid_step hj).2.2 hs
  exact ⟨a.nn i hi, b.nn j hj, d.nn k hk, s.r_unit i, s.r_unit j, s.r_unit k,
    s.ht.le, by positivity, by positivity, by positivity, rfl,
    ⟨b.mid_weight.nonneg j hj, h.1⟩, rfl, (a.outer_step hi).1, h.2, (d.outer_step hk).1⟩

theorem absolute (a : Cell s μ) (b : Cell s σ) (d : Cell s π)
    (hi : i ≤ s.L) (hj : j ≤ s.L) (hk : k ≤ s.L) :
    TripleCost.Absolute (s.outerW μ) (s.midW σ) (s.outerW π) i j k
      (μ i) (σ j) (π k) s.τ (10*s.U) (AbsResponse.M s.γ s.κ) (AbsResponse.A s.γ s.κ s.c) := by
  have hU := s.hU
  have hg := s.hg
  have hκ := s.hk
  have hc := s.hc
  have hw := b.mid_step hj
  unfold AbsResponse.M AbsResponse.A
  exact ⟨s.ht.le, by positivity, by positivity, by positivity, b.nn j hj,
    ⟨a.outer_weight.nonneg i hi, mul_le_of_le_one_right (a.nn i hi) (s.r_unit i).2⟩,
    ⟨b.mid_weight.nonneg j hj, hw.1⟩,
    ⟨d.outer_weight.nonneg k hk, mul_le_of_le_one_right (d.nn k hk) (s.r_unit k).2⟩,
    (a.outer_step hi).2, hw.2.1, (d.outer_step hk).2⟩

theorem terms_off (μ σ π : ℕ → ℝ) (P Q : ℝ) (h : ¬(s.Paid i ∧ s.Paid j ∧ s.Paid k)) :
    terms (s.outerW μ) (s.midW σ) (s.outerW π) i j k P Q = 0 := by
  rw [not_and_or, not_and_or] at h
  rcases h with ha | hb | hc
  · simp [terms, (s.outer_off μ ha).1, (s.outer_off μ ha).2]
  · simp [terms, (s.mid_off σ hb).1, (s.mid_off σ hb).2]
  · simp [terms, (s.outer_off π hc).1, (s.outer_off π hc).2]

end
end Traffic.V2.LevelWeights

#print axioms Traffic.V2.LevelWeights.Params.interior
#print axioms Traffic.V2.LevelWeights.Params.prev_mid
#print axioms Traffic.V2.LevelWeights.Cell.outer_weight
#print axioms Traffic.V2.LevelWeights.Cell.mid_weight
#print axioms Traffic.V2.LevelWeights.signed
#print axioms Traffic.V2.LevelWeights.absolute
#print axioms Traffic.V2.LevelWeights.terms_off

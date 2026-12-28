import KeyTable
import Densities

/-! A clock tick at the left boundary of a strict cell can be paid
from its whole probability. The width factor keeps the site price. -/
namespace Traffic.V2.LevelWeights.Params
noncomputable section
open Real Finset LogWidth

variable (s : Params) {q K u : ℕ} {T : ℝ} {z : ℤ}

def edgeFee : ℝ := 4 * exp 2 * s.ν / s.τ

theorem edgeFee_pos : 0 < s.edgeFee :=
  div_pos (mul_pos (mul_pos (by norm_num) (exp_pos _)) s.hn) s.ht

theorem edge_width (hp : s.ξ ≤ s.p q) (hu : s.p q ≤ s.U)
    (hm : s.ν*s.U ≤ s.τ/4) :
    s.τ ≤ 4 * s.p q * W s.τ s.ν q ∧
    s.κ*s.ν ≤ 2 + -s.γ * W s.τ s.ν q := by
  have h := s.hx.trans_le hp
  have ht : s.τ ≤ s.p q := by linarith only [s.tiny,hp,s.ht]
  have hn : s.ν*s.p q ≤ s.τ/4 :=
    (mul_le_mul_of_nonneg_left hu s.hn.le).trans hm
  constructor
  · have ha : s.τ / (2 * s.p q) ≤ log (s.p (q+1)) - log (s.p q) := by
      have hb := Band.log_gap h (add_pos h s.ht)
      rw [show s.p q + s.τ - s.p q = s.τ by ring] at hb
      rw [s.succ]
      exact (div_le_div_of_nonneg_left s.ht.le (add_pos h s.ht) (by linarith)).trans hb
    have hw : s.τ / (2 * s.p q) ≤ W s.τ s.ν q + s.ν := by
      change _ ≤ Band.roundedLog _ (s.p (q+1)) - Band.roundedLog _ (s.p q) + _
      linarith only [ha, (Band.roundedLog_bounds s.hn (s.p (q+1))).1,
        (Band.roundedLog_bounds s.hn (s.p q)).2]
    linarith only [(div_le_iff₀ (by positivity : 0 < 2 * s.p q)).mp hw, hn]
  · have hn' : s.ν ≤ s.τ / s.ξ :=
      (le_div_iff₀ s.hx).mpr ((mul_le_mul_of_nonneg_left hp s.hn.le).trans
        (by linarith only [hn, s.ht]))
    have hw := ExactMass.width_le (l := q) s.hn s.ht s.hx hp hn'
    have ha : (s.κ + 2*s.γ) * (s.τ/s.ξ) ≤ 2 := by
      rw [← mul_div_assoc, div_le_iff₀ s.hx]
      linarith only [s.small,s.ht,mul_pos s.hg s.ht,mul_pos s.hk s.ht]
    linarith only [ha, mul_le_mul_of_nonneg_left hw s.hg.le,
      mul_le_mul_of_nonneg_left hn' s.hk.le]

theorem edge_mass (hp : s.ξ ≤ s.p q) (hu : s.p q ≤ s.U)
    (hm : s.ν*s.U ≤ s.τ/4) (hi : 0 < u) (hi' : u < 2*K)
    (he : Offsets.point s.ν K u = WidthMass.edge T s.τ s.ν (q+1)) :
    Offsets.mass s.γ s.κ s.m s.ν K u ≤
      s.edgeFee * s.p q * WidthMass.mass s.γ s.κ s.m T s.τ s.ν q := by
  let x := WidthMass.edge T s.τ s.ν (q+1)
  let w := W s.τ s.ν q
  have hx : WidthMass.edge T s.τ s.ν q = x + w := by
    unfold x w WidthMass.edge W
    ring
  obtain ⟨hw,hg⟩ := s.edge_width hp hu hm
  have h := s.hx.trans_le hp
  have hwp : 0 < w := pos_of_mul_pos_right (s.ht.trans_le hw) (by positivity)
  have ha : exp (s.κ*s.ν) ≤ exp 2 * exp (-s.γ*w) := by
    rw [← exp_add]
    exact exp_le_exp.mpr hg
  have hf := Offsets.f_pos (m := s.m) (x := x) s.hg s.hk
  have hb := (Offsets.cdf_add_bounds (m := s.m) (x := x) s.hg s.hk hwp.le).1
  rw [Offsets.mass_eq hi hi', he, WidthMass.mass, hx]
  refine (Offsets.cdf_add_bounds (m := s.m) (x := x) s.hg s.hk s.hn.le).2.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hb (mul_pos s.edgeFee_pos h).le)
  calc
    _ ≤ s.ν * (exp 2 * exp (-s.γ*w)) * Offsets.f s.γ s.κ s.m x :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha s.hn.le) hf.le
    _ = (s.ν * exp 2 * exp (-s.γ*w) * Offsets.f s.γ s.κ s.m x / s.τ) * s.τ := by
      rw [div_mul_cancel₀ _ s.ht.ne']
      ring
    _ ≤ _ := by
      have ht := s.ht
      have hn := s.hn
      exact (mul_le_mul_of_nonneg_left hw (by positivity :
        0 ≤ s.ν * exp 2 * exp (-s.γ*w) * Offsets.f s.γ s.κ s.m x / s.τ)).trans_eq
          (by unfold edgeFee w; ring)

theorem edge_charge (hwide : LawCell.wide s K) (hT : T = (z:ℝ)*s.ν)
    (ht : T ≤ 0) (hc : 2*s.c ≤ exp (T-s.m-s.ν))
    (hp : s.ξ ≤ s.p q) (hu : s.p q ≤ s.U) (hl : 2 ≤ q) (hL : q < s.L)
    (hm : s.ν*s.U ≤ s.τ/4) (hi : 0 < u) (hi' : u < 2*K)
    (he : Offsets.point s.ν K u = WidthMass.edge T s.τ s.ν (q+1)) :
    Offsets.mass s.γ s.κ s.m s.ν K u ≤ s.edgeFee * s.p q *
      LawCell.μ s K (fun v => s.clockLevel false T (Offsets.point s.ν K v)) q := by
  obtain ⟨hlo,hhi⟩ := LawCell.protected_cuts s hwide ht hc q (by omega) hL
  refine (s.edge_mass hp hu hm hi hi' he).trans_eq ?_
  rw [← ExactMass.sum_lt_le s.hn s.ht hT (by omega : 1 ≤ q) hlo hhi]
  congr 1
  unfold LawCell.μ
  exact sum_congr (filter_congr fun v _ =>
    (s.clockLevel_eq_iff false T (Offsets.point s.ν K v) hl hL).symm) fun _ _ => rfl

end
end Traffic.V2.LevelWeights.Params

#print axioms Traffic.V2.LevelWeights.Params.edge_charge

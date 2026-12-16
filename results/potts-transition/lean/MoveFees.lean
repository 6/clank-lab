import FlowBatch
import FlowCount

/-! Per-step fee bounds. -/

namespace Potts.FlowTest
open Cut Network SliceFinite

variable {d b s k P Vn Q : Nat}

def energy (d b : Nat) : Rat := ↑(4*(b * strength d)*strength d : Nat)
def routes (d b k : Nat) := b*(2*d)*(d-12)^k
def unitMass (d k : Nat) : Rat := (strength d : Rat) / ↑((d-12)^k : Nat)
def earlyFee (k : Nat) : Rat := if k = 0 then 4/5 else 1/100
def growFee (s : Nat) : Rat := 1 / (200 * (s : Rat) * s)
def endFee (H Q : Nat) : Rat := 1 / (20 * (H : Rat) * Q)

private theorem nonneg_of_mul_eq {x a z : Rat} (h : x * a = z) (ha : 0 < a)
    (hz : 0 ≤ z) : 0 ≤ x := by
  apply Rat.le_of_mul_le_mul_right _ ha
  simpa only [Rat.zero_mul, h] using hz

theorem fee_early (hd : 1000000000 ≤ d) (hk : k < 6) (hP : P ≤ 720)
    (h0 : k = 0 → P ≤ 1) :
    let m := unitMass d (k+1)
    (P : Rat) * m * (↑(routes d b (k+1)) * m) ≤ energy d b * earlyFee k * earlyFee k := by
  let a : Rat := ↑((d-12)^(k+1) : Nat)
  let z : Rat := ↑(strength d)
  let m := unitMass d (k+1)
  let f := earlyFee k
  have hbase : 0 < d-12 := by omega
  have ha : 0 < a := Rat.natCast_pos.mpr (Nat.pow_pos hbase)
  have hm : m * a = z := Rat.div_mul_cancel (Rat.ne_of_gt ha)
  have hscale : 0 ≤ 2*(b : Rat)*z*m :=
    Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
      Rat.natCast_nonneg) (nonneg_of_mul_eq hm ha Rat.natCast_nonneg)
  have hcoef : (P : Rat)*d ≤ 2*a*f*f := by
    have hlevels : k = 0 ∨ 2 ≤ k+1 ∧ k < 6 := by omega
    rcases hlevels with rfl | ⟨hexp, _⟩
    · have hp : (P : Rat) ≤ 1 := Rat.natCast_le_natCast.mpr (h0 rfl)
      have hn : 25*d ≤ 32*(d-12) := by omega
      have hr : 25*(d : Rat) ≤ 32*((d-12 : Nat) : Rat) := by
        simpa only [Rat.natCast_mul, Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr hn
      have hpd := Rat.mul_le_mul_of_nonneg_right hp (Rat.natCast_nonneg (a := d))
      change (P : Rat)*d ≤ 2*(((d-12)^1 : Nat) : Rat)*earlyFee 0*earlyFee 0
      simp only [Nat.pow_one, earlyFee]
      grind only
    · have hk0 : k ≠ 0 := by omega
      have hp : (P : Rat) ≤ 720 := Rat.natCast_le_natCast.mpr hP
      have hlarge : 7200000 ≤ d-12 := by omega
      have hdouble : d ≤ 2*(d-12) := by omega
      have hn : 3600000*d ≤ (d-12)^(k+1) := calc
        _ ≤ 3600000*(2*(d-12)) := Nat.mul_le_mul_left _ hdouble
        _ = 7200000*(d-12) := by grind only
        _ ≤ (d-12)^2 := by
          simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul] using
            Nat.mul_le_mul_right (d-12) hlarge
        _ ≤ _ := Nat.pow_le_pow_right hbase hexp
      have hr : 3600000*(d : Rat) ≤ a := by
        simpa only [Rat.natCast_mul, Rat.natCast_ofNat] using Rat.natCast_le_natCast.mpr hn
      have hpd := Rat.mul_le_mul_of_nonneg_right hp (Rat.natCast_nonneg (a := d))
      change (P : Rat)*d ≤ 2*a*earlyFee k*earlyFee k
      simp only [earlyFee, ite_eq_right hk0]
      grind only
  simp only [routes, energy, Rat.natCast_mul, Rat.natCast_ofNat]
  change (P : Rat)*m*((b : Rat)*(2*(d : Rat))*a*m) ≤ 4*((b : Rat)*z)*z*f*f
  calc
    _ = (P : Rat)*d*(2*(b : Rat)*z*m) := calc
      _ = (m*a)*((P : Rat)*d*(2*(b : Rat)*m)) := by grind only
      _ = _ := by rw [hm]; grind only
    _ ≤ (2*a*f*f)*(2*(b : Rat)*z*m) := Rat.mul_le_mul_of_nonneg_right hcoef hscale
    _ = _ := calc
      _ = (m*a)*(4*((b : Rat)*z)*f*f) := by grind only
      _ = _ := by rw [hm]; grind only

private theorem grow_cleared (hd : 1000000000 ≤ d) (hs : 0 < s) (hv : s^6 ≤ Vn) :
    ((d^2 + 2*(14+12*s))*8640)*d*(200*s*s)*(200*s*s) ≤ 8*(d-12)^6*Vn := by
  have hs2 : s ≤ s^2 := by
    have hm : s*1 ≤ s*s := Nat.mul_le_mul_left s hs
    simpa only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_one] using hm
  have hs2' : 1 ≤ s^2 := Nat.le_trans hs hs2
  have hd2 : 52 ≤ d^2 := Nat.le_trans (by decide : 52 ≤ 8^2)
    (Nat.pow_le_pow_left (show 8 ≤ d by omega) 2)
  have hc : (d^2 + 2*(14+12*s))*8640 ≤ 17280*d^2*s^2 := calc
    _ ≤ (d^2*s^2 + 2*(14*s^2+12*s^2))*8640 := by
      have hds := Nat.mul_le_mul_left (d^2) hs2'
      have h14 := Nat.mul_le_mul_left 14 hs2'
      have h12 := Nat.mul_le_mul_left 12 hs2
      simp only [Nat.mul_one] at hds h14
      exact Nat.mul_le_mul_right _ (Nat.add_le_add hds
        (Nat.mul_le_mul_left _ (Nat.add_le_add h14 h12)))
    _ = (d^2+52)*s^2*8640 := by grind only
    _ ≤ (d^2+d^2)*s^2*8640 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.add_le_add_left hd2 _))
    _ = _ := by grind only
  have hdouble : d ≤ 2*(d-12) := by omega
  have hlarge : 691200000 ≤ (d-12)^3 := Nat.le_trans (by decide : 691200000 ≤ 1000^3)
    (Nat.pow_le_pow_left (show 1000 ≤ d-12 by omega) 3)
  have hd3 : 691200000*d^3 ≤ 8*(d-12)^6 := calc
    _ ≤ 691200000*(2*(d-12))^3 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hdouble 3)
    _ = 8*(691200000*(d-12)^3) := by grind only
    _ ≤ 8*((d-12)^3*(d-12)^3) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlarge)
    _ = _ := by grind only
  calc
    _ ≤ (17280*d^2*s^2)*d*(200*s*s)*(200*s*s) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc))
    _ = (691200000*d^3)*s^6 := by grind only
    _ ≤ _ := Nat.mul_le_mul hd3 hv

theorem fee_grow (hd : 1000000000 ≤ d) (hs : 0 < s) (hv : s^6 ≤ Vn) :
    let m := unitMass d 6 / ↑Vn / 2
    (↑((d^2 + 2*(14+12*s))*8640 : Nat) : Rat) * m * (↑(routes d b 6 * Vn : Nat) * m) ≤
      energy d b * growFee s * growFee s := by
  let a : Rat := ↑((d-12)^6 : Nat)
  let z : Rat := ↑(strength d)
  let m := unitMass d 6 / (Vn : Rat) / 2
  let f := growFee s
  let t := 200*(s : Rat)*s
  let c : Rat := ↑((d^2 + 2*(14+12*s))*8640 : Nat)
  have ha : 0 < a := Rat.natCast_pos.mpr (Nat.pow_pos (by omega : 0 < d-12))
  have hvpos : 0 < (Vn : Rat) := Rat.natCast_pos.mpr (Nat.lt_of_lt_of_le (Nat.pow_pos hs) hv)
  have hspos : 0 < (s : Rat) := Rat.natCast_pos.mpr hs
  have ht : 0 < t := Rat.mul_pos (Rat.mul_pos (by decide) hspos) hspos
  have hm : ((m * 2) * (Vn : Rat)) * a = z := by
    dsimp only [m, unitMass, a, z]
    rw [Rat.div_mul_cancel (by decide : (2 : Rat) ≠ 0),
      Rat.div_mul_cancel (Rat.ne_of_gt hvpos), Rat.div_mul_cancel (Rat.ne_of_gt ha)]
  have hm' : m * (2*(Vn : Rat)*a) = z := by
    calc
      _ = ((m*2)*(Vn : Rat))*a := by grind only
      _ = _ := hm
  have hscale : 0 ≤ (b : Rat)*z*m :=
    Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
      (nonneg_of_mul_eq hm' (Rat.mul_pos (Rat.mul_pos (by decide) hvpos) ha)
        Rat.natCast_nonneg)
  have hf : f*t = 1 := Rat.div_mul_cancel (Rat.ne_of_gt ht)
  have hf0 : 0 ≤ f := nonneg_of_mul_eq hf ht (by decide)
  have hc : c*(d : Rat)*t*t ≤ 8*a*(Vn : Rat) := by
    dsimp only [c, t, a]
    simpa only [Rat.natCast_mul, Rat.natCast_ofNat] using
      Rat.natCast_le_natCast.mpr (grow_cleared hd hs hv)
  have hcoef : c*(d : Rat) ≤ 8*a*(Vn : Rat)*f*f := calc
    _ = (c*(d : Rat))*((f*t)*(f*t)) := by rw [hf]; simp
    _ = (c*(d : Rat)*t*t)*(f*f) := by grind only
    _ ≤ (8*a*(Vn : Rat))*(f*f) := Rat.mul_le_mul_of_nonneg_right hc (Rat.mul_nonneg hf0 hf0)
    _ = _ := by grind only
  change c*m*(↑(routes d b 6 * Vn : Nat)*m) ≤ energy d b*f*f
  simp only [routes, energy, Rat.natCast_mul, Rat.natCast_ofNat]
  change c*m*((b : Rat)*(2*(d : Rat))*a*(Vn : Rat)*m) ≤ 4*((b : Rat)*z)*z*f*f
  calc
    _ = (c*(d : Rat))*((b : Rat)*z*m) := calc
      _ = (m*(2*(Vn : Rat)*a))*(c*(d : Rat)*(b : Rat)*m) := by grind only
      _ = _ := by rw [hm']; grind only
    _ ≤ (8*a*(Vn : Rat)*f*f)*((b : Rat)*z*m) := Rat.mul_le_mul_of_nonneg_right hcoef hscale
    _ = _ := calc
      _ = (m*(2*(Vn : Rat)*a))*(4*((b : Rat)*z)*f*f) := by grind only
      _ = _ := by rw [hm']; grind only

theorem fee_end (hd : 1000000000 ≤ d) (hb : 0 < b) (hs : 0 < s) (hq : 0 < Q)
    (h : 20*d*b*Q ≤ s^3) :
    let m := unitMass d 6 / ↑(s^6 : Nat)
    let f := endFee (routes d b 6) Q
    (↑(1 : Nat) : Rat) * m * (↑(s^6 : Nat) * m) ≤ energy d b * f * f := by
  let a : Rat := ↑((d-12)^6 : Nat)
  let z : Rat := ↑(strength d)
  let S := (s : Rat)^3
  let D := 20*(d : Rat)*b*Q
  let m := unitMass d 6 / ↑(s^6 : Nat)
  let f := endFee (routes d b 6) Q
  let g := 2*a*S*f
  have ha : 0 < a := Rat.natCast_pos.mpr (Nat.pow_pos (by omega : 0 < d-12))
  have hspos : 0 < (↑(s^6 : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.pow_pos hs)
  have hD : 0 < D :=
    Rat.mul_pos (Rat.mul_pos (Rat.mul_pos (by decide) (Rat.natCast_pos.mpr (by omega)))
      (Rat.natCast_pos.mpr hb)) (Rat.natCast_pos.mpr hq)
  have hS : S*S = (↑(s^6 : Nat) : Rat) := by
    dsimp only [S]
    rw [Rat.natCast_pow]
    grind only
  have hm : (m * ↑(s^6 : Nat)) * a = z := by
    dsimp only [m, unitMass, a, z]
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hspos), Rat.div_mul_cancel (Rat.ne_of_gt ha)]
  have hm0 : 0 ≤ m := by
    apply nonneg_of_mul_eq (a := (↑(s^6 : Nat) : Rat)*a) (z := z) _ (Rat.mul_pos hspos ha)
      Rat.natCast_nonneg
    rw [← Rat.mul_assoc, hm]
  have hden : 20*(↑(routes d b 6) : Rat)*Q = 2*a*D := by
    dsimp only [routes, a, D]
    simp only [Rat.natCast_mul, Rat.natCast_ofNat]
    grind only
  have ht : 0 < 2*a*D := Rat.mul_pos (Rat.mul_pos (by decide) ha) hD
  have hf : f*(2*a*D) = 1 := by
    dsimp only [f, endFee]
    rw [hden, Rat.div_mul_cancel (Rat.ne_of_gt ht)]
  have hf0 : 0 ≤ f := nonneg_of_mul_eq hf ht (by decide)
  have hDS : D ≤ S := by
    simpa only [D, S, Rat.natCast_mul, Rat.natCast_pow, Rat.natCast_ofNat] using
      Rat.natCast_le_natCast.mpr h
  have hg : 1 ≤ g := calc
    _ = D*(2*a*f) := calc
      _ = f*(2*a*D) := hf.symm
      _ = _ := by grind only
    _ ≤ S*(2*a*f) := Rat.mul_le_mul_of_nonneg_right hDS
      (Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.le_of_lt ha)) hf0)
    _ = g := by dsimp only [g]; grind only
  have hg0 : 0 ≤ g := Rat.le_trans (by decide : (0 : Rat) ≤ 1) hg
  have hgg : 1 ≤ g*g := calc
    _ ≤ g := hg
    _ = 1*g := (Rat.one_mul g).symm
    _ ≤ g*g := Rat.mul_le_mul_of_nonneg_right hg hg0
  have hb1 : (1 : Rat) ≤ b := Rat.natCast_le_natCast.mpr hb
  change (1 : Rat)*m*(↑(s^6 : Nat)*m) ≤ energy d b*f*f
  simp only [energy, Rat.natCast_mul, Rat.natCast_ofNat]
  change (1 : Rat)*m*(↑(s^6 : Nat)*m) ≤ 4*((b : Rat)*z)*z*f*f
  calc
    _ = 1*(m*(↑(s^6 : Nat)*m)) := by rw [Rat.mul_assoc]
    _ ≤ (g*g)*(m*(↑(s^6 : Nat)*m)) := Rat.mul_le_mul_of_nonneg_right hgg
      (Rat.mul_nonneg hm0 (Rat.mul_nonneg Rat.natCast_nonneg hm0))
    _ = 4*z*z*f*f := calc
      _ = 4*((m*↑(s^6 : Nat))*a)*((m*↑(s^6 : Nat))*a)*f*f := by
        dsimp only [g]
        rw [← hS]
        grind only
      _ = _ := by rw [hm]
    _ ≤ _ := calc
      _ = 1*(4*z*z*f*f) := (Rat.one_mul _).symm
      _ ≤ (b : Rat)*(4*z*z*f*f) := Rat.mul_le_mul_of_nonneg_right hb1 (by
        exact Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg
          (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) Rat.natCast_nonneg) hf0) hf0)
      _ = _ := by grind only

end Potts.FlowTest

import Common.Basic

/-! # Integrable loss at the binary collision

Set W = min(v,1/√|x|). The enlarged transverse width 1/W
is offset by using W as the outer scale. Reserve a small power of v
to integrate the borderline singularity in four dimensions. -/

noncomputable section
namespace SixSeven.Flight
open NBody

def cut (v b : ℝ) := min v (b ^ (-(1/2:ℝ)))
def loss (n : ℕ) : ℝ := if n = 6 then 0.005 else 1.005
def rows (n : ℕ) : ℕ := (n-3)^2

lemma cut_one {v b : ℝ} (hv : 1 ≤ v) (hb : 0 < b) (hb' : b ≤ 1) : 1 ≤ cut v b :=
  le_min hv (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hb' (by norm_num))

lemma cut_power {n d : ℕ} (hl : Low n d) {v b : ℝ} (hv : 1 ≤ v) (hb : 0 < b) (hb' : b ≤ 1) :
    (b^(-(1/2:ℝ)))^(d-2) * (1/cut v b)^(d-1) * cut v b ^ rows n ≤
      v ^ loss n * b ^ (-((d:ℝ)-0.0025)) := by
  let W := cut v b
  have hw : 1 ≤ W := cut_one hv hb hb'
  have hw' : 0 < W := zero_lt_one.trans_le hw
  have hd : 2 ≤ d := by rcases hl with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;> decide
  have hl' : 0 ≤ loss n := by unfold loss; split <;> norm_num
  have he : -((d:ℝ)-1)+(rows n:ℝ) ≤ loss n + ((d:ℝ)+2-0.005) := by
    rcases hl with ⟨rfl,rfl|rfl⟩|⟨rfl,rfl⟩ <;> norm_num [rows,loss]
  have h : (1/W)^(d-1)*W^rows n ≤ v ^ loss n * (b^(-(1/2:ℝ)))^((d:ℝ)+2-0.005) := by
    rw [one_div,inv_pow,← Real.rpow_natCast,← Real.rpow_natCast,
      ← Real.rpow_neg hw'.le,← Real.rpow_add hw',Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
    refine (Real.rpow_le_rpow_of_exponent_le hw he).trans ?_
    rw [Real.rpow_add hw']
    exact mul_le_mul (Real.rpow_le_rpow hw'.le (min_le_left _ _) hl')
      (Real.rpow_le_rpow hw'.le (min_le_right _ _) (by linarith [(Nat.cast_nonneg (α := ℝ) d)]))
      (by positivity) (Real.rpow_nonneg (zero_le_one.trans hv) _)
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left h (by positivity :
    0 ≤ (b ^ (-(1/2:ℝ)))^(d-2))).trans_eq ?_
  rw [mul_left_comm,← Real.rpow_natCast,← Real.rpow_add (by positivity),
    ← Real.rpow_mul hb.le,Nat.cast_sub hd,Nat.cast_ofNat]
  congr 2
  ring

lemma cut_spin {n : ℕ} {v b : ℝ} (hv : 1 ≤ v) (hb : 0 < b) :
    lam n v ≤ v ^ eps n / cut v b ∧
    b * b ^ (-(1/2:ℝ)) ≤ v ^ eps n / cut v b := by
  have hv' := zero_lt_one.trans_le hv
  have hw : 0 < cut v b := by unfold cut; positivity
  have he : 1 ≤ v ^ eps n := Real.one_le_rpow hv (by unfold eps;split <;> norm_num)
  constructor
  · rw [le_div_iff₀ hw]
    refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by unfold lam h; positivity :
      0 ≤ lam n v)).trans_eq ?_
    unfold lam h
    nth_rw 1 [← Real.rpow_one v]
    nth_rw 3 [← Real.rpow_one v]
    rw [← Real.rpow_add hv',← Real.rpow_add hv']
    congr 1
    ring
  rw [le_div_iff₀ hw]
  refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity :
    0 ≤ b * b^(-(1/2:ℝ)))).trans (le_trans ?_ he)
  rw [mul_assoc,← Real.rpow_add hb]
  rw [show -(1/2:ℝ) + -(1/2) = -1 by norm_num,Real.rpow_neg_one,mul_inv_cancel₀ hb.ne']

end SixSeven.Flight

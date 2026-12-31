import DensityShift.Periodic
import DensityShift.CutPaste

/-!
# The configurations `Z(βx, βy)` and their square counts
-/

namespace DensityShift

open Finset

namespace Sizes

variable (P : Sizes)

/-- Side of the support. -/
def N : ℤ := P.M + P.w

/-- The change made by the states `β`. -/
def DSW (β : P.Idx → Bool) (x y : ℤ) : ℤ := ∑ i, dsw P.m P.L (gX P.L i) (gY P.L i) (β i) x y

/-- The configuration as an integer function: `P` on `[0,N)²`, with the south-west switches set
to `βy` and the north-east ones to `βx`. -/
def zfun (p : ℤ → ℤ → ℤ) (βx βy : P.Idx → Bool) (x y : ℤ) : ℤ :=
  if (0 ≤ x ∧ x < P.N) ∧ (0 ≤ y ∧ y < P.N) then
    p x y + P.DSW βy x y + P.DSW βx (x - P.M) (y - P.M) else 0

lemma DSW_eq (β : P.Idx → Bool) (x y : ℤ) :
    P.DSW β x y = SW P.m P.L β x y - SW P.m P.L (fun _ : P.Idx => false) x y := by
  unfold DSW dsw SW; rw [sum_sub_distrib]

lemma SW_out (β : P.Idx → Bool) {x y : ℤ} (h : x < 0 ∨ P.w ≤ x ∨ y < 0 ∨ P.w ≤ y) :
    SW P.m P.L β x y = 0 := by
  by_contra hc
  have := SW_range P.hm P.hL β P.hw hc
  have h2 := P.L_pos
  unfold w at h; omega

lemma DSW_out (β : P.Idx → Bool) {x y : ℤ} (h : x < 0 ∨ P.w ≤ x ∨ y < 0 ∨ P.w ≤ y) :
    P.DSW β x y = 0 := by rw [DSW_eq, SW_out _ _ h, SW_out _ _ h]; rfl

variable {P} {p : ℤ → ℤ → ℤ} (hp : P.IsPeriodic p) (βx βy : P.Idx → Bool)

/-- The states used in the window of the cell `(x,y)`. -/
def bz (βx βy : P.Idx → Bool) (x y : ℤ) : P.Idx → Bool :=
  if y < P.M then (if x < P.M then βy else fun _ => false)
  else (if x < P.M then fun _ => false else βx)

lemma mod_cases {x : ℤ} (h0 : 0 ≤ x) (h1 : x < P.N) :
    (x < P.M ∧ x % P.M = x) ∨ (P.M ≤ x ∧ x % P.M = x - P.M ∧ x % P.M < P.w) := by
  have h2 := P.w_lt_M
  unfold N at h1
  by_cases h : x < P.M
  · left; exact ⟨h, Int.emod_eq_of_lt h0 h⟩
  · right
    have : x % P.M = x - P.M := by
      rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
    omega

include hp

lemma per_mod (x y : ℤ) : p (x % P.M) (y % P.M) = p x y := by
  have h1 : ∀ k : ℤ, ∀ x y, p (x + P.M * k) y = p x y := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih => intro x y; rw [← ih x y, ← hp.perX (x + P.M * i)]; congr 1; ring
    | pred i ih => intro x y; rw [← ih x y, ← hp.perX (x + P.M * (-i - 1))]; congr 1; ring
  have h2 : ∀ k : ℤ, ∀ x y, p x (y + P.M * k) = p x y := by
    intro k
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih => intro x y; rw [← ih x y, ← hp.perY x (y + P.M * i)]; congr 1; ring
    | pred i ih => intro x y; rw [← ih x y, ← hp.perY x (y + P.M * (-i - 1))]; congr 1; ring
  rw [← h1 (x / P.M) (x % P.M), Int.emod_add_mul_ediv, ← h2 (y / P.M) x (y % P.M),
    Int.emod_add_mul_ediv]

/-- In a window. -/
lemma z_win {x y : ℤ} (hx : 0 ≤ x ∧ x < P.N) (hy : 0 ≤ y ∧ y < P.N) (h1 : x % P.M < P.w)
    (h2 : y % P.M < P.w) :
    P.zfun p βx βy x y = SW P.m P.L (bz βx βy x y) (x % P.M) (y % P.M) := by
  have hM := P.w_lt_M
  have e := per_mod hp x y
  rw [hp.win _ _ (Int.emod_nonneg _ P.M_pos.ne') h1 (Int.emod_nonneg _ P.M_pos.ne') h2] at e
  unfold zfun bz
  rw [ite_eq_left ⟨hx, hy⟩, ← e]
  rcases mod_cases hx.1 hx.2 with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;>
  rcases mod_cases hy.1 hy.2 with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩
  · rw [P.DSW_out βx (by omega), DSW_eq, a2, b2]; simp [a1, b1]
  · rw [P.DSW_out βx (by omega), P.DSW_out βy (by omega)]; simp [a1, not_lt.2 b1]
  · rw [P.DSW_out βx (by omega), P.DSW_out βy (by omega)]; simp [b1, not_lt.2 a1]
  · rw [P.DSW_out βy (by omega), DSW_eq, a2, b2]; simp [not_lt.2 a1, not_lt.2 b1]

/-- Outside the windows. -/
lemma z_lat {x y : ℤ} (hx : 0 ≤ x ∧ x < P.N) (hy : 0 ≤ y ∧ y < P.N)
    (h : ¬ (x % P.M < P.w ∧ y % P.M < P.w)) :
    P.zfun p βx βy x y = 0 ∨ (P.zfun p βx βy x y = 1 ∧ Lat P.m x y) := by
  have hM := P.w_lt_M
  have : P.zfun p βx βy x y = p x y := by
    unfold zfun
    rw [ite_eq_left ⟨hx, hy⟩]
    rcases mod_cases hx.1 hx.2 with ⟨a1, a2⟩ | ⟨a1, a2, a3⟩ <;>
    rcases mod_cases hy.1 hy.2 with ⟨b1, b2⟩ | ⟨b1, b2, b3⟩ <;>
    · rw [P.DSW_out βx (by omega), P.DSW_out βy (by omega)]; ring
  rw [this]; exact hp.lat x y h

lemma z_01 (x y : ℤ) : P.zfun p βx βy x y = 0 ∨ P.zfun p βx βy x y = 1 := by
  by_cases hin : (0 ≤ x ∧ x < P.N) ∧ (0 ≤ y ∧ y < P.N)
  · by_cases h : x % P.M < P.w ∧ y % P.M < P.w
    · rw [z_win hp _ _ hin.1 hin.2 h.1 h.2]
      have h1 := SW_nonneg P.m P.L (bz βx βy x y) (x % P.M) (y % P.M)
      have h2 := SW_le P.hm P.hL (bz βx βy x y) (x % P.M) (y % P.M)
      omega
    · rcases z_lat hp βx βy hin.1 hin.2 h with h | h
      · exact Or.inl h
      · exact Or.inr h.1
  · left; unfold zfun; rw [ite_eq_right hin]

/-- All points are pairwise `m`-separated. -/
lemma z_sep {x y x' y' : ℤ} (h : P.zfun p βx βy x y ≠ 0) (h' : P.zfun p βx βy x' y' ≠ 0)
    (hx : |x - x'| < P.m) (hy : |y - y'| < P.m) : x = x' ∧ y = y' := by
  have hin : (0 ≤ x ∧ x < P.N) ∧ (0 ≤ y ∧ y < P.N) := by
    by_contra hc; apply h; unfold zfun; rw [ite_eq_right hc]
  have hin' : (0 ≤ x' ∧ x' < P.N) ∧ (0 ≤ y' ∧ y' < P.N) := by
    by_contra hc; apply h'; unfold zfun; rw [ite_eq_right hc]
  have hM := P.w_lt_M
  have hm := P.hm
  have hL := P.hL
  have cx := mod_cases hin.1.1 hin.1.2
  have cy := mod_cases hin.2.1 hin.2.2
  have cx' := mod_cases hin'.1.1 hin'.1.2
  have cy' := mod_cases hin'.2.1 hin'.2.2
  have hx2 := abs_lt.1 hx
  have hy2 := abs_lt.1 hy
  have hwdef : P.w = P.c * (P.m ^ 2 + 1) := rfl
  by_cases hw : x % P.M < P.w ∧ y % P.M < P.w
  · rw [z_win hp _ _ hin.1 hin.2 hw.1 hw.2] at h
    have r := SW_range P.hm P.hL _ P.hw h
    rw [← hwdef] at r
    have hw' : x' % P.M < P.w ∧ y' % P.M < P.w := by omega
    rw [z_win hp _ _ hin'.1 hin'.2 hw'.1 hw'.2] at h'
    have r' := SW_range P.hm P.hL _ P.hw h'
    rw [← hwdef] at r'
    have hb : bz βx βy x' y' = bz βx βy x y := by
      unfold bz
      rw [if_congr (show y' < P.M ↔ y < P.M by omega) rfl rfl,
        if_congr (show x' < P.M ↔ x < P.M by omega) rfl rfl,
        if_congr (show x' < P.M ↔ x < P.M by omega) rfl rfl]
    rw [hb] at h'
    have := SW_sep P.hm P.hL _ h h' (by rw [abs_lt]; omega) (by rw [abs_lt]; omega)
    omega
  · by_cases hw' : x' % P.M < P.w ∧ y' % P.M < P.w
    · rw [z_win hp _ _ hin'.1 hin'.2 hw'.1 hw'.2] at h'
      have r' := SW_range P.hm P.hL _ P.hw h'
      rw [← hwdef] at r'
      omega
    · rcases z_lat hp βx βy hin.1 hin.2 hw with e | e
      · exact absurd e h
      rcases z_lat hp βx βy hin'.1 hin'.2 hw' with e' | e'
      · exact absurd e' h'
      exact lat_sep P.hm e.2 e'.2 hx hy

/-- Small squares. -/
lemma z_small (u v s : ℤ) (k : ℕ) (hs : s ≤ (k + 1) * P.m) :
    rect (P.zfun p βx βy) u (u + s) v (v + s) ≤ (k + 1) ^ 2 := by
  classical
  let A := (Ico u (u + s) ×ˢ Ico v (v + s)).filter (fun c => P.zfun p βx βy c.1 c.2 ≠ 0)
  have h1 : rect (P.zfun p βx βy) u (u + s) v (v + s) = A.card := by
    unfold rect
    rw [← sum_product (f := fun c : ℤ × ℤ => P.zfun p βx βy c.1 c.2), ← sum_filter_ne_zero,
      sum_congr rfl (g := fun _ => (1 : ℤ)), sum_const, nsmul_eq_mul, mul_one]
    intro c hc
    exact (z_01 hp βx βy c.1 c.2).resolve_left (mem_filter.1 hc).2
  have h2 : A.card ≤ (k + 1) ^ 2 := by
    refine card_separated (u := u) (v := v) P.hm ?_ ?_
    · intro c hc
      have := mem_product.1 (mem_filter.1 hc).1
      rw [mem_Ico, mem_Ico] at this; omega
    · intro c hc c' hc' hx hy
      have := z_sep hp βx βy (mem_filter.1 hc).2 (mem_filter.1 hc').2 hx hy
      exact Prod.ext this.1 this.2
  rw [h1]; exact_mod_cast h2

/-- Middle-sized squares. -/
lemma z_middle {u v s : ℤ} (hs : 0 ≤ s) :
    P.E * rect (P.zfun p βx βy) u (u + s) v (v + s) ≤ s * (s + P.E * (12 * P.ρ + 13)) := by
  classical
  have hM := P.w_lt_M
  rw [rect_comm, mul_sum]
  have key : ∀ y ∈ Ico v (v + s), P.E * ∑ x ∈ Ico u (u + s), P.zfun p βx βy x y ≤
      s + P.E * (12 * P.ρ + 13) := by
    intro y _
    let β1 : P.Idx → Bool := if y < P.M then βy else fun _ => false
    let β2 : P.Idx → Bool := if y < P.M then (fun _ => false) else βx
    have pt : ∀ x, P.zfun p βx βy x y ≤ (if Lat P.m x y then 1 else 0) +
        SW P.m P.L β1 x (y % P.M) + SW P.m P.L β2 (x - P.M) (y % P.M) := by
      intro x
      have a1 := SW_nonneg P.m P.L β1 x (y % P.M)
      have a2 := SW_nonneg P.m P.L β2 (x - P.M) (y % P.M)
      have a3 : (0 : ℤ) ≤ (if Lat P.m x y then 1 else 0) := by split_ifs <;> norm_num
      by_cases hin : (0 ≤ x ∧ x < P.N) ∧ (0 ≤ y ∧ y < P.N)
      · by_cases h : x % P.M < P.w ∧ y % P.M < P.w
        · rw [z_win hp _ _ hin.1 hin.2 h.1 h.2]
          rcases mod_cases hin.1.1 hin.1.2 with ⟨c1, c2⟩ | ⟨c1, c2, c3⟩
          · have : bz βx βy x y = β1 := by simp only [bz, β1, c1, ite_true]
            rw [this, c2]; omega
          · have : bz βx βy x y = β2 := by simp only [bz, β2, not_lt.2 c1, ite_false]
            rw [this, c2]; omega
        · rcases z_lat hp βx βy hin.1 hin.2 h with h | h
          · omega
          · rw [ite_eq_left h.2] at *; omega
      · have : P.zfun p βx βy x y = 0 := by unfold zfun; rw [ite_eq_right hin]
        omega
    have b1 := sum_le_sum fun x (_ : x ∈ Ico u (u + s)) => pt x
    simp only [sum_add_distrib] at b1
    have b2 := SW_row (m := P.m) P.L_pos P.hn β1 u (u + s) (y % P.M)
    have b3 := SW_row (m := P.m) P.L_pos P.hn β2 (u - P.M) (u + s - P.M) (y % P.M)
    have b4 := sum_shift (fun x => SW P.m P.L β2 x (y % P.M)) u (u + s) (-P.M)
    simp only [← sub_eq_add_neg] at b4
    rw [b4] at b3
    have b5 := card_modEq_le (a := u) (b := u + s) (c := -(P.m * y)) P.E_pos (by omega)
    have b6 : ∑ x ∈ Ico u (u + s), (if Lat P.m x y then (1 : ℤ) else 0) =
        ((Ico u (u + s)).filter (fun x => x ≡ -(P.m * y) [ZMOD P.E])).card := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      exact_mod_cast congrArg card (filter_congr fun x _ => lat_iff_x)
    rw [← b6] at b5
    have b7 := mul_le_mul_of_nonneg_left (b1.trans (add_le_add (add_le_add le_rfl b2) b3))
      P.E_pos.le
    linarith
  refine (sum_le_sum key).trans ?_
  rw [sum_const, Int.card_Ico, nsmul_eq_mul, Int.toNat_of_nonneg (by omega)]
  simp

omit hp in
/-- The rectangle sum of `z` in terms of the periodic one. -/
lemma rect_z {u u' v v' : ℤ} (hu : 0 ≤ u) (hu' : u' ≤ P.N) (hv : 0 ≤ v) (hv' : v' ≤ P.N)
    (hu1 : u < P.M) (hv1 : v < P.M) (hu2 : P.w < u') (hv2 : P.w < v')
    (huu : u ≤ u') (hvv : v ≤ v') :
    rect (P.zfun p βx βy) u u' v v' = rect p u u' v v' +
      ∑ i : P.Idx, (if βy i then (if u = gX P.L i + 1 then eff P.m P.L (gY P.L i) v else 0) else 0) +
      ∑ i : P.Idx, (if βx i then (if u' - P.M = gX P.L i + 1 then
        eff P.m P.L (gY P.L i) (v' - P.M) else 0) else 0) := by
  have hM := P.w_lt_M
  have hm := P.hm
  have hL := P.L_pos
  have hN : P.N = P.M + P.w := rfl
  have hr : ∀ i : P.Idx, P.L ≤ gX P.L i ∧ gX P.L i + 1 + P.L ≤ P.w ∧ P.L ≤ gY P.L i ∧
      gY P.L i + P.L + 2 * P.m + P.L ≤ P.w := fun i => grid_range P.L_pos P.hw P.hL P.hm i
  rw [rect_congr (q := fun x y => p x y + P.DSW βy x y + P.DSW βx (x - P.M) (y - P.M))
    (fun x y h1 h2 h3 h4 => by unfold zfun; rw [ite_eq_left (by omega)]),
    rect_add (fun x y => p x y + P.DSW βy x y), rect_add]
  congr 1
  · congr 1
    unfold DSW; rw [rect_sum]
    refine sum_congr rfl fun i _ => ?_
    have := hr i
    exact rect_dsw_SW hm hL.le (by omega) (by omega) (by omega) (by omega)
  · have e := rect_shift (P.DSW βx) u u' v v' (-P.M) (-P.M)
    simp only [← sub_eq_add_neg] at e
    rw [← e]
    unfold DSW; rw [rect_sum]
    refine sum_congr rfl fun i _ => ?_
    have := hr i
    exact rect_dsw_NE hm hL.le (by omega) (by omega) (by omega) (by omega)

/-- Squares of side `M`. -/
lemma z_period {u v : ℤ} (hu : 0 ≤ u) (hu' : u ≤ P.w) (hv : 0 ≤ v) (hv' : v ≤ P.w) :
    rect (P.zfun p βx βy) u (u + P.M) v (v + P.M) = P.F +
      ∑ i : P.Idx, (if βy i then (if u = gX P.L i + 1 then eff P.m P.L (gY P.L i) v else 0) else 0) +
      ∑ i : P.Idx, (if βx i then (if u = gX P.L i + 1 then eff P.m P.L (gY P.L i) v else 0) else 0)
      := by
  have hM := P.w_lt_M
  have hN : P.N = P.M + P.w := rfl
  rw [rect_z βx βy hu (by omega) hv (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega),
    rect_full P.M_pos.le hp.perX hp.perY, hp.total]
  simp only [add_sub_cancel_right]

omit hp in
/-- Switch points and corner effects near a block. -/
lemma bits_le (βx βy : P.Idx → Bool) (u v : ℤ) {t : ℤ} :
    ∑ i : P.Idx, rect (sw P.m P.L (gX P.L i) (gY P.L i) false) u (u + t) v (v + t) +
      ∑ i : P.Idx, (if βy i then (if u = gX P.L i + 1 then eff P.m P.L (gY P.L i) v else 0) else 0) +
      ∑ i : P.Idx, (if βx i then (if u + t = gX P.L i + 1 then
        eff P.m P.L (gY P.L i) (v + t) else 0) else 0) ≤
    ∑ i : P.Idx, tot P.m P.L (gX P.L i) (gY P.L i) u v t := by
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h1 := eff_nonneg (m := P.m) (Y := gY P.L i) (v := v) P.L_pos.le
  have h2 := eff_nonneg (m := P.m) (Y := gY P.L i) (v := v + t) P.L_pos.le
  unfold tot
  cases βx i <;> cases βy i <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;>
    split_ifs <;> omega

/-- Squares of side `M + t`. -/
lemma z_larger {u v t : ℤ} (ht : 1 ≤ t) (hu : 0 ≤ u) (hu' : u + (P.M + t) ≤ P.N) (hv : 0 ≤ v)
    (hv' : v + (P.M + t) ≤ P.N) :
    rect (P.zfun p βx βy) u (u + (P.M + t)) v (v + (P.M + t)) ≤
      P.F + ∑ y ∈ Ico v (v + t), P.R y + ∑ x ∈ Ico u (u + t), P.R x +
      ∑ i : P.Idx, tot P.m P.L (gX P.L i) (gY P.L i) u v t := by
  have hM := P.w_lt_M
  have hN : P.N = P.M + P.w := rfl
  rw [rect_z βx βy hu (by omega) hv (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega),
    rect_larger P.M_pos.le hp.perX hp.perY _ _ (by omega), hp.total]
  have e1 : ∑ y ∈ Ico v (v + t), ∑ x ∈ Ico 0 P.M, p x y = ∑ y ∈ Ico v (v + t), P.R y :=
    sum_congr rfl fun y hy => by rw [mem_Ico] at hy; exact hp.row y (by omega) (by omega)
  have e2 : ∑ x ∈ Ico u (u + t), ∑ y ∈ Ico 0 P.M, p x y = ∑ x ∈ Ico u (u + t), P.R x :=
    sum_congr rfl fun y hy => by rw [mem_Ico] at hy; exact hp.col y (by omega) (by omega)
  have e3 : rect p u (u + t) v (v + t) =
      ∑ i : P.Idx, rect (sw P.m P.L (gX P.L i) (gY P.L i) false) u (u + t) v (v + t) := by
    rw [← rect_sum]
    exact rect_congr fun x y h1 h2 h3 h4 =>
      hp.win x y (by omega) (by omega) (by omega) (by omega)
  have e4 := bits_le βx βy u v (t := t)
  rw [e1, e2, e3, show u + (P.M + t) - P.M = u + t by ring,
    show v + (P.M + t) - P.M = v + t by ring]
  linarith

/-- Lower bound for a missing line, after paying for the lattice points of the missing block. -/
def Rlow (P : Sizes) (K : ℤ) (y : ℤ) : ℤ := if 0 ≤ y ∧ y < P.w then P.R y else P.d - K

/-- Squares of side `M - t`. -/
lemma z_smaller {u v t K : ℤ} (ht : 1 ≤ t) (htM : P.w + t < P.M) (hK : t + P.E ≤ P.E * K)
    (hu : 0 ≤ u) (hu' : u + (P.M - t) ≤ P.N) (hv : 0 ≤ v)
    (hv' : v + (P.M - t) ≤ P.N) :
    rect (P.zfun p βx βy) u (u + (P.M - t)) v (v + (P.M - t)) ≤
      P.F - ∑ y ∈ Ico (v - t) v, P.Rlow K y - ∑ x ∈ Ico (u - t) u, P.Rlow K x +
      ∑ i : P.Idx, tot P.m P.L (gX P.L i) (gY P.L i) (u - t) (v - t) t := by
  classical
  have hM := P.w_lt_M
  have hw := P.w_pos
  have hN : P.N = P.M + P.w := rfl
  rw [rect_z βx βy hu (by omega) hv (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega),
    rect_smaller P.M_pos.le hp.perX hp.perY _ _ (by omega) (by omega), hp.total]
  let o : ℤ → ℤ := fun x => if 0 ≤ x ∧ x < P.w then 0 else 1
  have hmod : ∀ x, -t ≤ x → x < P.w + t → (0 ≤ x % P.M ∧ x % P.M < P.M ∧
      (x % P.M < P.w ↔ (0 ≤ x ∧ x < P.w))) := by
    intro x h1 h2
    have m1 := Int.emod_nonneg x P.M_pos.ne'
    have m2 := Int.emod_lt_of_pos x P.M_pos
    refine ⟨m1, m2, ?_⟩
    by_cases h0 : 0 ≤ x
    · rw [Int.emod_eq_of_lt h0 (by omega)]; omega
    · have : x % P.M = x + P.M := by
        rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]
      omega
  have rowp : ∀ y, ∑ x ∈ Ico 0 P.M, p x (y % P.M) = ∑ x ∈ Ico 0 P.M, p x y := by
    intro y; refine sum_congr rfl fun x _ => ?_
    rw [← per_mod hp x (y % P.M), ← per_mod hp x y, Int.emod_emod]
  have colp : ∀ x, ∑ y ∈ Ico 0 P.M, p (x % P.M) y = ∑ y ∈ Ico 0 P.M, p x y := by
    intro x; refine sum_congr rfl fun y _ => ?_
    rw [← per_mod hp (x % P.M) y, ← per_mod hp x y, Int.emod_emod]
  have e1 : ∑ y ∈ Ico (v - t) v, (P.Rlow K y + K * o y) ≤
      ∑ y ∈ Ico (v - t) v, ∑ x ∈ Ico 0 P.M, p x y := by
    refine sum_le_sum fun y hy => ?_
    rw [mem_Ico] at hy
    obtain ⟨m1, m2, m3⟩ := hmod y (by omega) (by omega)
    unfold Rlow; simp only [o]
    split_ifs with h
    · rw [hp.row y h.1 h.2]; omega
    · have := hp.row' (y % P.M) (by by_contra hc; exact h (m3.1 (by omega))) m2
      rw [rowp] at this; omega
  have e2 : ∑ x ∈ Ico (u - t) u, (P.Rlow K x + K * o x) ≤
      ∑ x ∈ Ico (u - t) u, ∑ y ∈ Ico 0 P.M, p x y := by
    refine sum_le_sum fun y hy => ?_
    rw [mem_Ico] at hy
    obtain ⟨m1, m2, m3⟩ := hmod y (by omega) (by omega)
    unfold Rlow; simp only [o]
    split_ifs with h
    · rw [hp.col y h.1 h.2]; omega
    · have := hp.col' (y % P.M) (by by_contra hc; exact h (m3.1 (by omega))) m2
      rw [colp] at this; omega
  have latX : ∀ y, ∑ x ∈ Ico (u - t) u, (if Lat P.m x y then (1 : ℤ) else 0) ≤ K := by
    intro y
    have b5 := card_modEq_le (a := u - t) (b := u) (c := -(P.m * y)) P.E_pos (by omega)
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have : (Ico (u - t) u).filter (fun x => Lat P.m x y) =
        (Ico (u - t) u).filter (fun x => x ≡ -(P.m * y) [ZMOD P.E]) :=
      filter_congr fun x _ => lat_iff_x
    rw [this]
    exact le_of_mul_le_mul_left (b5.trans (by linarith)) P.E_pos
  have latY : ∀ x, ∑ y ∈ Ico (v - t) v, (if Lat P.m x y then (1 : ℤ) else 0) ≤ K := by
    intro x
    have b5 := card_modEq_le (a := v - t) (b := v) (c := P.m * x) P.E_pos (by omega)
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have : (Ico (v - t) v).filter (fun y => Lat P.m x y) =
        (Ico (v - t) v).filter (fun y => y ≡ P.m * x [ZMOD P.E]) :=
      filter_congr fun x _ => lat_iff_y
    rw [this]
    exact le_of_mul_le_mul_left (b5.trans (by linarith)) P.E_pos
  have ho : ∀ x, 0 ≤ o x := fun x => by simp only [o]; split_ifs <;> norm_num
  let q1 : ℤ → ℤ → ℤ := fun x y => o x * (if Lat P.m x y then 1 else 0)
  let q2 : ℤ → ℤ → ℤ := fun x y => o y * (if Lat P.m x y then 1 else 0)
  have e3 : rect p (u - t) u (v - t) v ≤
      ∑ i : P.Idx, rect (sw P.m P.L (gX P.L i) (gY P.L i) false) (u - t) u (v - t) v +
        rect q1 (u - t) u (v - t) v + rect q2 (u - t) u (v - t) v := by
    rw [← rect_sum, ← rect_add, ← rect_add]
    refine rect_mono fun x y h1 h2 h3 h4 => ?_
    obtain ⟨m1, m2, m3⟩ := hmod x (by omega) (by omega)
    obtain ⟨n1, n2, n3⟩ := hmod y (by omega) (by omega)
    have s0 : 0 ≤ ∑ i : P.Idx, sw P.m P.L (gX P.L i) (gY P.L i) false x y :=
      SW_nonneg P.m P.L (fun _ : P.Idx => false) x y
    have i0 : (0 : ℤ) ≤ (if Lat P.m x y then 1 else 0) := by split_ifs <;> norm_num
    have t1 : 0 ≤ q1 x y := mul_nonneg (ho x) i0
    have t2 : 0 ≤ q2 x y := mul_nonneg (ho y) i0
    by_cases h : x % P.M < P.w ∧ y % P.M < P.w
    · have hx := m3.1 h.1
      have hy := n3.1 h.2
      have : p x y = ∑ i : P.Idx, sw P.m P.L (gX P.L i) (gY P.L i) false x y :=
        hp.win x y hx.1 hx.2 hy.1 hy.2
      omega
    · rcases hp.lat x y h with h0 | ⟨h0, h5⟩
      · omega
      · have : 1 ≤ q1 x y ∨ 1 ≤ q2 x y := by
          by_cases hx : x % P.M < P.w
          · right
            have : ¬ (0 ≤ y ∧ y < P.w) := fun hc => h ⟨hx, n3.2 hc⟩
            simp [q2, o, this, h5]
          · left
            have : ¬ (0 ≤ x ∧ x < P.w) := fun hc => hx (m3.2 hc)
            simp [q1, o, this, h5]
        omega
  have e4 : rect q1 (u - t) u (v - t) v ≤ ∑ x ∈ Ico (u - t) u, K * o x := by
    refine sum_le_sum fun x _ => ?_
    simp only [q1]
    rw [← mul_sum, mul_comm K]
    exact mul_le_mul_of_nonneg_left (latY x) (ho x)
  have e5 : rect q2 (u - t) u (v - t) v ≤ ∑ y ∈ Ico (v - t) v, K * o y := by
    rw [rect_comm]
    refine sum_le_sum fun y _ => ?_
    simp only [q2]
    rw [← mul_sum, mul_comm K]
    exact mul_le_mul_of_nonneg_left (latX y) (ho y)
  rw [sum_add_distrib] at e1 e2
  have e6 := bits_le βy βx (u - t) (v - t) (t := t)
  simp only [sub_add_cancel] at e6
  rw [show u + (P.M - t) - P.M = u - t by ring, show v + (P.M - t) - P.M = v - t by ring]
  linarith

end Sizes

end DensityShift

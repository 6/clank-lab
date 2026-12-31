import DensityShift.Counting

/-!
# The counting claim in real numbers
-/

namespace DensityShift

open Finset

/-- Convexity with an explicit quadratic gain. -/
lemma rpow_gain {a x : ℝ} (h1 : 1 < a) (h2 : a < 2) (hx : -1 < x) (hx1 : x ≤ 1) :
    1 + a * x + (a - 1) ^ 2 / 2 * x ^ 2 ≤ (1 + x) ^ a := by
  have hp : 0 < 1 + x := by linarith
  have hD : 0 < 1 + (2 - a) * x := by nlinarith
  -- `(1+x)^(-(a-1)) = (1 - x/(1+x))^(a-1) ≤ 1 - (a-1) x/(1+x)`
  have hb : (1 + -(x / (1 + x))) ^ (a - 1) ≤ 1 + (a - 1) * -(x / (1 + x)) :=
    rpow_one_add_le_one_add_mul_self (by
      rw [neg_le_neg_iff, div_le_one hp]; linarith) (by linarith) (by linarith)
  have e1 : 1 + -(x / (1 + x)) = (1 + x)⁻¹ := by field_simp; ring
  have e2 : 1 + (a - 1) * -(x / (1 + x)) = (1 + (2 - a) * x) / (1 + x) := by field_simp; ring
  rw [e1, e2, Real.inv_rpow hp.le] at hb
  have hq : 0 < (1 + x) ^ (a - 1) := Real.rpow_pos_of_pos hp _
  have h3 : (1 + x) / (1 + (2 - a) * x) ≤ (1 + x) ^ (a - 1) := by
    rw [div_le_iff₀ hD]
    rw [inv_le_iff_one_le_mul₀ hq, div_mul_eq_mul_div, le_div_iff₀ hp] at hb
    linarith
  have h4 : (1 + x) ^ a = (1 + x) * (1 + x) ^ (a - 1) := by
    rw [← Real.rpow_one_add' hp.le (by linarith)]; ring_nf
  rw [h4]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 hp.le)
  rw [mul_div_assoc', le_div_iff₀ hD]
  have h5 : 1 + (2 - a) * x ≤ 2 := by nlinarith
  nlinarith [mul_nonneg (sq_nonneg ((a - 1) * x)) (sub_nonneg.2 h5)]

lemma rpow_gain' {a M t : ℝ} (h1 : 1 < a) (h2 : a < 2) (hM : 0 < M) (ht : -M < t) (ht1 : t ≤ M) :
    M ^ a + a * M ^ (a - 1) * t + (a - 1) ^ 2 / 2 * M ^ (a - 2) * t ^ 2 ≤ (M + t) ^ a := by
  have h := rpow_gain (x := t / M) h1 h2 (by rw [lt_div_iff₀ hM]; linarith)
    (by rw [div_le_one hM]; exact ht1)
  have hMa : 0 < M ^ a := Real.rpow_pos_of_pos hM _
  have e1 : (M + t) ^ a = M ^ a * (1 + t / M) ^ a := by
    have h0 : -1 < t / M := by rw [lt_div_iff₀ hM]; linarith
    rw [← Real.mul_rpow hM.le (by linarith)]
    congr 1; field_simp
  have e2 : M ^ (a - 1) = M ^ a / M := by rw [Real.rpow_sub hM, Real.rpow_one]
  have e3 : M ^ (a - 2) = M ^ a / M ^ 2 := by
    rw [Real.rpow_sub hM]; norm_num
  rw [e1, e2, e3]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hMa.le)
  field_simp

lemma sum_tele (f : ℤ → ℤ) (u : ℤ) {t : ℤ} (ht : 0 ≤ t) :
    ∑ y ∈ Ico u (u + t), (f (y + 1) - f y) = f (u + t) - f u := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ht
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_split _ (b := u + n) (by omega) (by omega), ih (by omega),
      show Ico (u + (n : ℤ)) (u + (n + 1 : ℕ)) = {u + (n : ℤ)} by ext; simp; omega]
    simp only [sum_singleton]
    rw [show u + ((n + 1 : ℕ) : ℤ) = u + n + 1 by push_cast; ring]; ring

/-- The numerical conditions on the sizes. -/
structure Good (a : ℝ) (P : Sizes) (b : ℝ) (T K : ℤ) : Prop where
  ha1 : 1 < a
  ha2 : a < 2
  hb : 2 * b = a * (P.M : ℝ) ^ (a - 1)
  hR : ∀ y, P.R y = ⌊((y + 1 : ℤ) : ℝ) * b⌋ - ⌊(y : ℝ) * b⌋
  hF : P.F = ⌊(P.M : ℝ) ^ a⌋ - 5
  hT : P.w + T < P.M
  hK : T + P.E ≤ P.E * K
  hd : b + K ≤ P.d
  hL : 108 ≤ (a - 1) ^ 2 * (P.M : ℝ) ^ (a - 2) * (P.L : ℝ) ^ 2
  small : ∀ s : ℤ, 1 ≤ s → s ≤ P.M - T →
    (∃ k : ℕ, s ≤ (k + 1) * P.m ∧ ((k : ℝ) + 1) ^ 2 ≤ (s : ℝ) ^ a) ∨
    (s : ℝ) * (s + P.E * (12 * P.ρ + 13)) ≤ P.E * (s : ℝ) ^ a

namespace Good

variable {a b : ℝ} {P : Sizes} {T K : ℤ} (G : Good a P b T K)
include G

lemma M_pos' : (0 : ℝ) < P.M := by exact_mod_cast P.M_pos

lemma b_pos : 0 < b := by
  have := Real.rpow_pos_of_pos G.M_pos' (a - 1)
  have h1 := G.ha1; have := G.hb
  have : 0 < a * (P.M : ℝ) ^ (a - 1) := by positivity
  linarith

/-- Consecutive window lines. -/
lemma sum_R_le (v : ℤ) {t : ℤ} (ht : 0 ≤ t) : (∑ y ∈ Ico v (v + t), P.R y : ℤ) ≤ t * b + 1 := by
  simp only [G.hR]
  have := sum_tele (fun y => ⌊(y : ℝ) * b⌋) v ht
  rw [this]; push_cast
  have h1 := Int.floor_le (((v : ℝ) + t) * b)
  have h2 := Int.lt_floor_add_one ((v : ℝ) * b)
  nlinarith

/-- Consecutive missing lines. -/
lemma sum_Rlow_ge (v : ℤ) {t : ℤ} (ht : 0 ≤ t) :
    t * b - 1 ≤ ((∑ y ∈ Ico v (v + t), P.Rlow K y : ℤ) : ℝ) := by
  have hb := G.b_pos
  have hw : (0 : ℝ) < P.w := by exact_mod_cast P.w_pos
  -- a potential between `b y - 1` and `b y`
  let φ : ℤ → ℝ := fun y => if y ≤ 0 then y * b else if y ≤ P.w then ⌊(y : ℝ) * b⌋ else
    ⌊(P.w : ℝ) * b⌋ + (y - P.w) * b
  have φ1 : ∀ y, φ y ≤ y * b := by
    intro y; simp only [φ]
    have h1 := Int.floor_le ((y : ℝ) * b)
    have h2 := Int.floor_le ((P.w : ℝ) * b)
    split_ifs <;> linarith
  have φ2 : ∀ y, y * b - 1 ≤ φ y := by
    intro y; simp only [φ]
    have h1 := Int.lt_floor_add_one ((y : ℝ) * b)
    have h2 := Int.lt_floor_add_one ((P.w : ℝ) * b)
    split_ifs <;> linarith
  have step : ∀ y, φ (y + 1) - φ y ≤ (P.Rlow K y : ℤ) := by
    intro y
    have hd := G.hd
    unfold Sizes.Rlow
    have hwz := P.w_pos
    rcases lt_or_ge y 0 with h | h
    · rw [ite_eq_right (by omega)]
      simp only [φ]
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]; push_cast; linarith
    · rcases lt_or_ge y P.w with h' | h'
      · rw [ite_eq_left ⟨h, h'⟩, G.hR]
        simp only [φ]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        by_cases h0 : y ≤ 0
        · have : y = 0 := by omega
          subst this; simp
        · rw [ite_eq_right h0, ite_eq_left (by omega)]; push_cast; linarith
      · rw [ite_eq_right (by omega)]
        simp only [φ]
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
        by_cases h0 : y ≤ P.w
        · have : y = P.w := by omega
          rw [ite_eq_left h0, this]; push_cast; linarith
        · rw [ite_eq_right h0]; push_cast; linarith
  have tele : ∀ n : ℕ, φ (v + n) - φ v ≤ ((∑ y ∈ Ico v (v + n), P.Rlow K y : ℤ) : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_split _ (b := v + n) (by omega) (by omega),
        show Ico (v + (n : ℤ)) (v + (n + 1 : ℕ)) = {v + (n : ℤ)} by ext; simp; omega]
      have := step (v + n)
      rw [show v + ((n + 1 : ℕ) : ℤ) = v + n + 1 by push_cast; ring]
      push_cast [sum_singleton] at *; linarith
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le ht
  have h1 := tele n
  have h2 := φ1 v
  have h3 := φ2 (v + n)
  push_cast at *; nlinarith

/-- The switch terms are paid for by convexity. -/
lemma tot_bound (u v : ℤ) {t : ℤ} (ht : 1 ≤ t) :
    ((∑ i : P.Idx, tot P.m P.L (gX P.L i) (gY P.L i) u v t : ℤ) : ℝ) ≤
      3 + (a - 1) ^ 2 / 2 * (P.M : ℝ) ^ (a - 2) * (t : ℝ) ^ 2 := by
  have hq : 0 ≤ (a - 1) ^ 2 / 2 * (P.M : ℝ) ^ (a - 2) := by
    have := Real.rpow_pos_of_pos G.M_pos' (a - 2); positivity
  rcases le_total t P.L with h | h
  · have h1 : ((∑ i : P.Idx, tot P.m P.L (gX P.L i) (gY P.L i) u v t : ℤ) : ℝ) ≤ 3 := by
      exact_mod_cast tot_sum_small P.hm P.hL ht h
    have := mul_nonneg hq (sq_nonneg (t : ℝ)); linarith
  · have h1 : (P.L : ℝ) ^ 2 * ((∑ i : P.Idx, tot P.m P.L (gX P.L i) (gY P.L i) u v t : ℤ) : ℝ) ≤
        54 * (t : ℝ) ^ 2 := by exact_mod_cast tot_sum_large P.hm P.hL h
    have hL : (0 : ℝ) < (P.L : ℝ) ^ 2 := by
      have : (0 : ℝ) < P.L := by exact_mod_cast P.L_pos
      positivity
    have h2 := G.hL
    have h3 : (P.L : ℝ) ^ 2 * ((∑ i : P.Idx, tot P.m P.L (gX P.L i) (gY P.L i) u v t : ℤ) : ℝ) ≤
        (P.L : ℝ) ^ 2 * ((a - 1) ^ 2 / 2 * (P.M : ℝ) ^ (a - 2) * (t : ℝ) ^ 2) := by
      refine h1.trans ?_
      nlinarith [mul_le_mul_of_nonneg_right h2 (sq_nonneg (t : ℝ))]
    have := le_of_mul_le_mul_left h3 hL
    linarith

lemma F_le : (P.F : ℝ) ≤ (P.M : ℝ) ^ a - 5 := by
  rw [G.hF]; push_cast; linarith [Int.floor_le ((P.M : ℝ) ^ a)]

variable {p : ℤ → ℤ → ℤ} (hp : P.IsPeriodic p) (βx βy : P.Idx → Bool)

include hp

/-- The counting claim for squares inside the support. -/
lemma count_inside (hβ : ∀ i, ¬ (βx i = true ∧ βy i = true)) {s u v : ℤ} (hs : 1 ≤ s) (hu : 0 ≤ u)
    (hu' : u + s ≤ P.N) (hv : 0 ≤ v) (hv' : v + s ≤ P.N) :
    (rect (P.zfun p βx βy) u (u + s) v (v + s) : ℝ) ≤ (s : ℝ) ^ a := by
  have hM := G.M_pos'
  have hF := G.F_le
  have hN : P.N = P.M + P.w := rfl
  have hwM := P.w_lt_M
  rcases le_or_gt s (P.M - T) with h | h
  · rcases G.small s hs h with ⟨k, h1, h2⟩ | h1
    · have : (rect (P.zfun p βx βy) u (u + s) v (v + s) : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
        exact_mod_cast Sizes.z_small hp βx βy u v s k h1
      linarith
    · have hE : (0 : ℝ) < P.E := by exact_mod_cast P.E_pos
      have h2 : (P.E : ℝ) * (rect (P.zfun p βx βy) u (u + s) v (v + s) : ℝ) ≤
          s * (s + P.E * (12 * P.ρ + 13)) := by
        exact_mod_cast Sizes.z_middle hp βx βy (u := u) (v := v) (s := s) (by omega)
      exact le_of_mul_le_mul_left (h2.trans h1) hE
  rcases lt_trichotomy s P.M with h' | h' | h'
  · -- `s = M - t`
    obtain ⟨t, rfl⟩ : ∃ t, s = P.M - t := ⟨P.M - s, by ring⟩
    have hT := G.hT
    have hK : t + P.E ≤ P.E * K := by have := G.hK; omega
    have h1 := Sizes.z_smaller hp βx βy (u := u) (v := v) (t := t) (K := K) (by omega) (by omega)
      hK hu hu' hv hv'
    have h1' : (rect (P.zfun p βx βy) u (u + (P.M - t)) v (v + (P.M - t)) : ℝ) ≤
      P.F - ((∑ y ∈ Ico (v - t) v, P.Rlow K y : ℤ) : ℝ)
        - ((∑ x ∈ Ico (u - t) u, P.Rlow K x : ℤ) : ℝ) +
        ((∑ i : P.Idx, tot P.m P.L (gX P.L i) (gY P.L i) (u - t) (v - t) t : ℤ) : ℝ) := by
      exact_mod_cast h1
    have h2 := G.sum_Rlow_ge (v - t) (t := t) (by omega)
    have h3 := G.sum_Rlow_ge (u - t) (t := t) (by omega)
    rw [sub_add_cancel] at h2 h3
    have h4 := G.tot_bound (u - t) (v - t) (t := t) (by omega)
    have ht1 : (t : ℝ) < P.M := by exact_mod_cast (by have := P.w_pos; omega : t < P.M)
    have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    have h5 := rpow_gain' (t := -(t : ℝ)) G.ha1 G.ha2 hM (by linarith) (by linarith)
    rw [← G.hb] at h5
    push_cast
    rw [sub_eq_add_neg (P.M : ℝ) t]
    nlinarith
  · -- `s = M`
    rw [h'] at hu' hv' ⊢
    rw [Sizes.z_period hp βx βy hu (by omega) hv (by omega)]
    have h1 := eff_sum (n := P.n) (u := u) (v := v) P.hm P.hL
    have h2 : ∑ i : P.Idx, (if βy i then (if u = gX P.L i + 1 then
          eff P.m P.L (gY P.L i) v else 0) else 0) +
        ∑ i : P.Idx, (if βx i then (if u = gX P.L i + 1 then
          eff P.m P.L (gY P.L i) v else 0) else 0) ≤ 3 := by
      refine le_trans ?_ h1
      rw [← sum_add_distrib]
      refine sum_le_sum fun i _ => ?_
      have := hβ i
      have h3 := eff_nonneg (m := P.m) (Y := gY P.L i) (v := v) P.L_pos.le
      cases hx : βx i <;> cases hy : βy i <;> simp [hx, hy] at this ⊢ <;> split_ifs <;> omega
    have h2' : (((∑ i : P.Idx, (if βy i then (if u = gX P.L i + 1 then
          eff P.m P.L (gY P.L i) v else 0) else 0) +
        ∑ i : P.Idx, (if βx i then (if u = gX P.L i + 1 then
          eff P.m P.L (gY P.L i) v else 0) else 0) : ℤ)) : ℝ) ≤ 3 := by exact_mod_cast h2
    rw [add_assoc, Int.cast_add]; linarith
  · -- `s = M + t`
    obtain ⟨t, rfl⟩ : ∃ t, s = P.M + t := ⟨s - P.M, by ring⟩
    have h1 := Sizes.z_larger hp βx βy (u := u) (v := v) (t := t) (by omega) hu hu' hv hv'
    have h1' : (rect (P.zfun p βx βy) u (u + (P.M + t)) v (v + (P.M + t)) : ℝ) ≤
      P.F + ((∑ y ∈ Ico v (v + t), P.R y : ℤ) : ℝ) + ((∑ x ∈ Ico u (u + t), P.R x : ℤ) : ℝ) +
        ((∑ i : P.Idx, tot P.m P.L (gX P.L i) (gY P.L i) u v t : ℤ) : ℝ) := by
      exact_mod_cast h1
    have h2 := G.sum_R_le v (t := t) (by omega)
    have h3 := G.sum_R_le u (t := t) (by omega)
    have h4 := G.tot_bound u v (t := t) (by omega)
    have ht1 : (t : ℝ) ≤ P.M := by exact_mod_cast (by omega : t ≤ P.M)
    have ht0 : (0 : ℝ) < t := by exact_mod_cast (by omega : 0 < t)
    have h5 := rpow_gain' (t := (t : ℝ)) G.ha1 G.ha2 hM (by linarith) ht1
    rw [← G.hb] at h5
    push_cast
    nlinarith

omit G in
lemma rect_clip {u v s u' v' : ℤ}
    (h : ∀ x y, u ≤ x → x < u + s → v ≤ y → y < v + s → 0 ≤ x → x < P.N → 0 ≤ y → y < P.N →
      (u' ≤ x ∧ x < u' + s) ∧ (v' ≤ y ∧ y < v' + s)) :
    rect (P.zfun p βx βy) u (u + s) v (v + s) ≤ rect (P.zfun p βx βy) u' (u' + s) v' (v' + s) := by
  classical
  have h0 : ∀ x y, 0 ≤ P.zfun p βx βy x y := fun x y => by
    rcases Sizes.z_01 hp βx βy x y with h | h <;> omega
  unfold rect
  rw [← sum_product (f := fun c : ℤ × ℤ => P.zfun p βx βy c.1 c.2),
    ← sum_product (f := fun c : ℤ × ℤ => P.zfun p βx βy c.1 c.2), ← sum_filter_ne_zero]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun c _ _ => h0 _ _
  intro c hc
  obtain ⟨h1, h2⟩ := mem_filter.1 hc
  have h1 := mem_product.1 h1
  rw [mem_Ico, mem_Ico] at h1
  have hin : (0 ≤ c.1 ∧ c.1 < P.N) ∧ (0 ≤ c.2 ∧ c.2 < P.N) := by
    by_contra hc; apply h2; unfold Sizes.zfun; rw [ite_eq_right hc]
  rw [mem_product, mem_Ico, mem_Ico]
  exact h _ _ h1.1.1 h1.1.2 h1.2.1 h1.2.2 hin.1.1 hin.1.2 hin.2.1 hin.2.2

/-- The counting claim for all squares. -/
lemma count_all (hβ : ∀ i, ¬ (βx i = true ∧ βy i = true)) {s : ℤ} (u v : ℤ) (hs : 1 ≤ s) :
    (rect (P.zfun p βx βy) u (u + s) v (v + s) : ℝ) ≤ (s : ℝ) ^ a := by
  have hN : P.N = P.M + P.w := rfl
  have hMp := P.M_pos
  have hw := P.w_pos
  have ha := G.ha1
  rcases le_or_gt s P.N with h | h
  · let cl : ℤ → ℤ := fun u => max 0 (min u (P.N - s))
    have h1 : rect (P.zfun p βx βy) u (u + s) v (v + s) ≤
        rect (P.zfun p βx βy) (cl u) (cl u + s) (cl v) (cl v + s) :=
      rect_clip hp βx βy fun x y _ _ _ _ _ _ _ _ => by simp only [cl]; omega
    have h2 := G.count_inside hp βx βy hβ (s := s) (u := cl u) (v := cl v) hs
      (by simp only [cl]; omega) (by simp only [cl]; omega) (by simp only [cl]; omega)
      (by simp only [cl]; omega)
    exact le_trans (by exact_mod_cast h1) h2
  · have h1 : rect (P.zfun p βx βy) u (u + s) v (v + s) ≤
        rect (P.zfun p βx βy) 0 (0 + s) 0 (0 + s) :=
      rect_clip hp βx βy fun x y _ _ _ _ _ _ _ _ => by omega
    have h2 : rect (P.zfun p βx βy) 0 (0 + s) 0 (0 + s) =
        rect (P.zfun p βx βy) 0 (0 + P.N) 0 (0 + P.N) := by
      have z0 : ∀ x y, (P.N ≤ x ∨ P.N ≤ y) → P.zfun p βx βy x y = 0 := by
        intro x y hxy; unfold Sizes.zfun; rw [ite_eq_right (by omega)]
      rw [rect_splitX _ (b := 0 + P.N) _ _ (by omega) (by omega),
        rect_splitY _ (b := 0 + P.N) 0 _ (by omega) (by omega)]
      have e1 : rect (P.zfun p βx βy) (0 + P.N) (0 + s) 0 (0 + s) = 0 :=
        sum_eq_zero fun x hx => sum_eq_zero fun y _ => z0 x y (by rw [mem_Ico] at hx; omega)
      have e2 : rect (P.zfun p βx βy) 0 (0 + P.N) (0 + P.N) (0 + s) = 0 :=
        sum_eq_zero fun x _ => sum_eq_zero fun y hy => z0 x y (by rw [mem_Ico] at hy; omega)
      omega
    have h3 := G.count_inside hp βx βy hβ (s := P.N) (u := 0) (v := 0) (by omega) le_rfl
      (by omega) le_rfl (by omega)
    rw [h2] at h1
    have h4 : (P.N : ℝ) ^ a ≤ (s : ℝ) ^ a :=
      Real.rpow_le_rpow (by exact_mod_cast (by omega : 0 ≤ P.N)) (by exact_mod_cast h.le)
        (by linarith)
    exact (le_trans (by exact_mod_cast h1) h3).trans h4

omit hp in
/-- If some `i` has both bits set, one `M × M` square is overfull. -/
lemma count_bad (hp : P.IsPeriodic p) {i : P.Idx} (hx : βx i = true) (hy : βy i = true) :
    ∃ u v : ℤ, (P.M : ℝ) ^ a < (rect (P.zfun p βx βy) u (u + P.M) v (v + P.M) : ℝ) := by
  have hr := grid_range P.L_pos P.hw P.hL P.hm i
  have hw : P.w = P.c * (P.m ^ 2 + 1) := rfl
  rw [← hw] at hr
  have hm := P.hm
  have hL := P.hL
  refine ⟨gX P.L i + 1, gY P.L i + P.L, ?_⟩
  rw [Sizes.z_period hp βx βy (by omega) (by omega) (by omega) (by omega)]
  have he : eff P.m P.L (gY P.L i) (gY P.L i + P.L) = 3 := by
    unfold eff; rw [cnt_three hm (by omega), cnt_zero hm (by omega)]; rfl
  have key : ∀ β : P.Idx → Bool, β i = true → 3 ≤ ∑ j : P.Idx, (if β j then
      (if gX P.L i + 1 = gX P.L j + 1 then eff P.m P.L (gY P.L j) (gY P.L i + P.L) else 0)
        else 0) := by
    intro β hβ
    refine le_trans (le_of_eq ?_) (single_le_sum (fun j _ => ?_) (mem_univ i))
    · simp [hβ, he]
    · have := eff_nonneg (m := P.m) (Y := gY P.L j) (v := gY P.L i + P.L) P.L_pos.le
      split_ifs <;> omega
  have h1 := key βx hx
  have h2 := key βy hy
  have h3 : ⌊(P.M : ℝ) ^ a⌋ + 1 ≤ P.F + ∑ j : P.Idx, (if βy j then
      (if gX P.L i + 1 = gX P.L j + 1 then eff P.m P.L (gY P.L j) (gY P.L i + P.L) else 0)
        else 0) + ∑ j : P.Idx, (if βx j then
      (if gX P.L i + 1 = gX P.L j + 1 then eff P.m P.L (gY P.L j) (gY P.L i + P.L) else 0)
        else 0) := by rw [G.hF]; omega
  have h4 := Int.lt_floor_add_one ((P.M : ℝ) ^ a)
  exact lt_of_lt_of_le h4 (by exact_mod_cast h3)

omit hp in
/-- The family of configurations. -/
theorem family : Nonempty (Family (densityShift a) P.w.toNat P.Idx) := by
  classical
  obtain ⟨p, hp⟩ := P.exists_periodic
  have hwM := P.w_lt_M
  have hw := P.w_pos
  let Z : (P.Idx → Bool) → (P.Idx → Bool) → Config := fun βx βy c =>
    decide (P.zfun p βx βy c.1 c.2 = 1)
  have cnt : ∀ βx βy u v (n : ℕ), (squareCount (Z βx βy) u v n : ℤ) =
      rect (P.zfun p βx βy) u (u + n) v (v + n) := by
    intro βx βy u v n
    unfold squareCount rect
    rw [← sum_product (f := fun c : ℤ × ℤ => P.zfun p βx βy c.1 c.2), card_filter]
    push_cast
    refine sum_congr rfl fun c _ => ?_
    rcases Sizes.z_01 hp βx βy c.1 c.2 with h | h <;> simp [Z, h]
  refine ⟨⟨P.M, Z, ?_, ?_, ?_, ?_⟩⟩
  · intro x y y' c hc
    obtain ⟨h1, h2, h3, h4⟩ := hc
    have : P.zfun p x y c.1 c.2 = P.zfun p x y' c.1 c.2 := by
      unfold Sizes.zfun
      rw [P.DSW_out y (by omega), P.DSW_out y' (by omega)]
    simp only [Z, this]
  · intro x x' y c hc
    have : c.1 - P.M < 0 ∨ P.w ≤ c.1 - P.M ∨ c.2 - P.M < 0 ∨ P.w ≤ c.2 - P.M := by
      by_contra h; apply hc; unfold InBox; omega
    have : P.zfun p x y c.1 c.2 = P.zfun p x' y c.1 c.2 := by
      unfold Sizes.zfun
      rw [P.DSW_out x this, P.DSW_out x' this]
    simp only [Z, this]
  · intro x n hn u v
    have h := G.count_all hp x (fun i => !(x i)) (fun i => by cases x i <;> simp)
      (s := n) u v (by exact_mod_cast hn)
    rw [← cnt] at h
    exact_mod_cast h
  · intro x y i hx hy hmem
    obtain ⟨u, v, h⟩ := G.count_bad x y hp hx hy
    have h1 := hmem P.M.toNat (by have := P.M_pos; omega) u v
    have h2 := cnt x y u v P.M.toNat
    have h3 : ((P.M.toNat : ℕ) : ℤ) = P.M := by have := P.M_pos; omega
    rw [h3] at h2
    rw [← h2] at h
    have h4 : ((P.M.toNat : ℕ) : ℝ) = P.M := by exact_mod_cast h3
    rw [h4] at h1
    have : (squareCount (Z x y) u v P.M.toNat : ℝ) = ((squareCount (Z x y) u v P.M.toNat : ℤ) : ℝ) := by
      simp
    linarith

end Good

end DensityShift

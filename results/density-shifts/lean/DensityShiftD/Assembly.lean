import DensityShiftD.Config
import DensityShiftD.Exist
import DensityShiftD.Numeric
import DensityShiftD.CutPaste

/-!
# From good sizes to a family of disjointness tests
-/

namespace DensityShiftD

open Finset

/-- What the counting needs from the sizes. -/
structure Good {d : ℕ} (P : Par d) (a : ℝ) (B G : ℕ) (τ : ℝ) : Prop where
  ha1 : (d : ℝ) - 1 ≤ a
  ha2 : a ≤ d
  slack : (4 : ℝ) ^ d * d ^ 2 * ((P.w : ℝ) ^ (d - 3) * P.ρ) + d + 3 ≤ (P.M : ℝ) ^ (a - 2)
  Bu : (d : ℝ) * B ≤ a * (P.M : ℝ) ^ (a - 1)
  Bl : a * (P.M : ℝ) ^ (a - 1) ≤ d * B + d
  hτ : τ * d ≤ 1
  hwτ : (P.w : ℝ) ≤ (1 - τ) * P.M
  gap : ∀ t : ℕ, (t : ℝ) ≤ τ * P.M → 2 * d * (P.M ^ (d - 3) * P.Q * t) ≤ G
  small : ∀ n : ℕ, P.m ≤ n → (n : ℝ) < (1 - τ) * P.M →
    (((n / P.m + 1) ^ d + 2 ^ d * ((n + 1) / P.m + 1) ^ d : ℕ) : ℝ) ≤ (n : ℝ) ^ a ∨
    ((n ^ (d - 1) * (n / P.E + 1) + 2 ^ d * ((2 * P.w) ^ (d - 1) * (2 * P.ρ)) : ℕ) : ℝ) ≤
      (n : ℝ) ^ a

/-- The number of points per period. -/
noncomputable def tot (d : ℕ) (M : ℕ) (a : ℝ) : ℕ := ⌊(M : ℝ) ^ a⌋₊ - 1 + d % 2

section

variable {d : ℕ} {P : Par d} {a : ℝ} {B G : ℕ} {τ : ℝ}

lemma tot_le (hM : 1 ≤ ⌊(P.M : ℝ) ^ a⌋₊) : (tot d P.M a : ℝ) ≤ (P.M : ℝ) ^ a := by
  have h1 : tot d P.M a ≤ ⌊(P.M : ℝ) ^ a⌋₊ := by unfold tot; omega
  exact (Nat.cast_le.2 h1).trans (Nat.floor_le (by positivity))

lemma floor_pos (P : Par d) (ha : 0 ≤ a) : 1 ≤ ⌊(P.M : ℝ) ^ a⌋₊ := by
  rw [Nat.one_le_floor_iff]
  exact Real.one_le_rpow (by exact_mod_cast P.M_pos) ha

lemma dev_low (d : ℕ) (p : Prop) [Decidable p] : (if p then (-1 : ℤ) ^ d else 0) ≤ 1 := by
  split_ifs
  · rcases neg_one_pow_eq_or ℤ d with h | h <;> rw [h]; norm_num
  · norm_num

lemma dev_high (p : Prop) [Decidable p] : (if p then (1 : ℤ) else 0) ≤ 1 := by
  split_ifs <;> norm_num

variable (H : Good P a B G τ) (b : Base P B G (tot d P.M a)) (βx βy : (Fin d → ℤ) → Bool)
include H

lemma count_plus (u : Fin d → ℤ) (t : ℕ) (ht : 1 ≤ t) (hu : ∀ i, 0 ≤ u i)
    (hut : ∀ i, u i + t ≤ P.w) :
    (cubeCount (b.Z βx βy) u (P.M + t) : ℝ) ≤ ((P.M + t : ℕ) : ℝ) ^ a := by
  have hd : (3 : ℝ) ≤ d := by exact_mod_cast P.hd
  have ha1 := H.ha1
  have hM : (0 : ℝ) < P.M := by exact_mod_cast P.M_pos
  have hwM := P.w_lt_M
  have e1 := b.cubeCount_eq βx βy u (P.M + t)
  rw [b.sum_zval βx βy u _ (fun i => ⟨hu i, by have := hut i; push_cast; omega⟩)
    (by push_cast; omega)] at e1
  have e2 := b.sum_plus u t hu hut
  push_cast at e1
  have e3 : (cubeCount (b.Z βx βy) u (P.M + t) : ℤ) ≤ (tot d P.M a : ℤ) + d * (t * B) +
      2 ^ d * (d * d * (2 ^ d * (t * t * P.w ^ (d - 3) * P.ρ))) + 1 + 1 := by
    rw [e1]; exact add_le_add (add_le_add e2 (dev_low d _)) (dev_high _)
  have e4 : (cubeCount (b.Z βx βy) u (P.M + t) : ℝ) ≤ (tot d P.M a : ℝ) + d * (t * B) +
      2 ^ d * (d * d * (2 ^ d * (t * t * P.w ^ (d - 3) * P.ρ))) + 1 + 1 := by exact_mod_cast e3
  have e5 := tot_le (P := P) (floor_pos P (a := a) (by linarith))
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have e6 := convex_gain (a := a) (by linarith) hM (t := (t : ℝ)) (by linarith)
    (by have : 0 ≤ a * t := mul_nonneg (by linarith) (by linarith)
        linarith)
  have e7 := mul_le_mul_of_nonneg_right H.slack (sq_nonneg (t : ℝ))
  have e8 := mul_le_mul_of_nonneg_right H.Bu (by linarith : (0 : ℝ) ≤ t)
  have e9 : (4 : ℝ) ^ d = 2 ^ d * 2 ^ d := by rw [← mul_pow]; norm_num
  have ht2 : (1 : ℝ) ≤ (t : ℝ) ^ 2 := one_le_pow₀ ht'
  have e10 : (2 : ℝ) ≤ (d + 3) * (t : ℝ) ^ 2 := by nlinarith
  rw [e9] at e7
  push_cast
  refine le_trans ?_ e6
  linarith

lemma count_minus (u : Fin d → ℤ) (t : ℕ) (ht : 1 ≤ t) (htτ : (t : ℝ) ≤ τ * P.M)
    (hu : ∀ i, 0 ≤ u i ∧ u i + (P.M - t) ≤ P.M + P.w) :
    (cubeCount (b.Z βx βy) u (P.M - t) : ℝ) ≤ ((P.M - t : ℕ) : ℝ) ^ a := by
  have hd : (3 : ℝ) ≤ d := by exact_mod_cast P.hd
  have ha1 := H.ha1
  have hM : (0 : ℝ) < P.M := by exact_mod_cast P.M_pos
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hdt : d * (t : ℝ) ≤ P.M := by
    calc d * (t : ℝ) ≤ d * (τ * P.M) := mul_le_mul_of_nonneg_left htτ (by linarith)
      _ = τ * d * P.M := by ring
      _ ≤ 1 * P.M := mul_le_mul_of_nonneg_right H.hτ hM.le
      _ = _ := one_mul _
  have htM : (t : ℝ) ≤ P.M := le_trans (by nlinarith) hdt
  have htM' : t ≤ P.M := by exact_mod_cast htM
  have hw : (P.w : ℝ) ≤ P.M - t := by have := H.hwτ; linarith
  have hw' : (P.w : ℤ) ≤ P.M - t := by exact_mod_cast hw
  have hcast : ((P.M - t : ℕ) : ℤ) = P.M - t := by push_cast [Nat.cast_sub htM']; ring
  have e1 := b.cubeCount_eq βx βy u (P.M - t)
  rw [hcast, b.sum_zval βx βy u _ hu hw'] at e1
  have e2 := b.sum_minus u t htM' (H.gap t htτ)
  have e3 : (cubeCount (b.Z βx βy) u (P.M - t) : ℤ) ≤ (tot d P.M a : ℤ) - d * (t * B) +
      d * d * (2 ^ d * (t * t * P.w ^ (d - 3) * P.ρ)) + 1 + 1 := by
    rw [e1]; exact add_le_add (add_le_add e2 (dev_low d _)) (dev_high _)
  have e4 : (cubeCount (b.Z βx βy) u (P.M - t) : ℝ) ≤ (tot d P.M a : ℝ) - d * (t * B) +
      d * d * (2 ^ d * (t * t * P.w ^ (d - 3) * P.ρ)) + 1 + 1 := by exact_mod_cast e3
  have e5 := tot_le (P := P) (floor_pos P (a := a) (by linarith))
  have hat : a * t ≤ d * (t : ℝ) := mul_le_mul_of_nonneg_right H.ha2 (by linarith)
  have e6 := convex_gain (a := a) (by linarith) hM (t := -(t : ℝ)) (by linarith) (by linarith)
  have e7 := mul_le_mul_of_nonneg_right H.slack (sq_nonneg (t : ℝ))
  have e8 := mul_le_mul_of_nonneg_right H.Bl (by linarith : (0 : ℝ) ≤ t)
  have e9 : (2 : ℝ) ^ d ≤ 4 ^ d := pow_le_pow_left₀ (by norm_num) (by norm_num) d
  have hK : (0 : ℝ) ≤ d ^ 2 * ((P.w : ℝ) ^ (d - 3) * P.ρ) * (t : ℝ) ^ 2 := by positivity
  have e11 := mul_le_mul_of_nonneg_right e9 hK
  have ht2 : (t : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
  have e10 : d * (t : ℝ) + 2 ≤ (d + 3) * (t : ℝ) ^ 2 := by nlinarith
  have hc2 : ((P.M - t : ℕ) : ℝ) = P.M + -(t : ℝ) := by rw [Nat.cast_sub htM']; ring
  rw [hc2]
  refine le_trans ?_ e6
  rw [neg_sq]
  linarith

omit H in
/-- At side `M` the two corners meet the same switch. -/
lemma count_eq (u : Fin d → ℤ) (hu : ∀ i, 0 ≤ u i ∧ u i ≤ P.w) :
    (cubeCount (b.Z βx βy) u P.M : ℤ) = (tot d P.M a : ℤ) +
      (if (fun i => u i - 1) ∈ P.I ∧ βy (fun i => u i - 1) = true then (-1) ^ d else 0) +
      (if (fun i => u i - 1) ∈ P.I ∧ βx (fun i => u i - 1) = true then 1 else 0) := by
  have hwM : (P.w : ℤ) < P.M := by exact_mod_cast P.w_lt_M
  rw [b.cubeCount_eq, b.sum_zval βx βy u _ (fun i => by have := hu i; omega) hwM.le, b.sum_eq u]
  have : (fun i => u i + (P.M : ℤ) - P.M - 1) = (fun i => u i - 1) := by ext i; ring
  rw [this]

omit H in
lemma one_le_floor_eq (ha : 0 ≤ a) : (tot d P.M a : ℤ) = ⌊(P.M : ℝ) ^ a⌋₊ - 1 + (d % 2 : ℕ) := by
  have := floor_pos P ha
  unfold tot; omega

/-- All cubes inside the support. -/
lemma count_in (hxy : ∀ X ∈ P.I, βx X = true → βy X = decide (Odd d)) (n : ℕ) (hn : 1 ≤ n)
    (u : Fin d → ℤ) (hu : ∀ i, 0 ≤ u i ∧ u i + n ≤ P.M + P.w) :
    (cubeCount (b.Z βx βy) u n : ℝ) ≤ (n : ℝ) ^ a := by
  have hd := P.hd
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have ha1 := H.ha1
  have hocc : cubeCount (b.Z βx βy) u n = (b.occ βx βy u n).card := rfl
  rcases lt_trichotomy n P.M with h | h | h
  · by_cases h2 : (1 - τ) * P.M ≤ n
    · have h3 := count_minus H b βx βy u (P.M - n) (by omega)
        (by rw [Nat.cast_sub h.le]; linarith)
        (fun i => by have := hu i; push_cast [Nat.cast_sub h.le]; omega)
      rwa [Nat.sub_sub_self h.le] at h3
    · push Not at h2
      by_cases h3 : P.m ≤ n
      · rcases H.small n h3 h2 with h4 | h4
        · refine le_trans ?_ h4
          rw [hocc]; exact_mod_cast b.occ_mid βx βy u n
        · refine le_trans ?_ h4
          rw [hocc]; exact_mod_cast b.occ_large βx βy u n
      · push Not at h3
        rcases hn.eq_or_lt with h4 | h4
        · subst h4
          have : cubeCount (b.Z βx βy) u 1 ≤ 1 := by
            refine (Finset.card_filter_le _ _).trans (le_of_eq ?_)
            simp [cube, Fintype.card_piFinset]
          simpa using this
        · have h5 : (cubeCount (b.Z βx βy) u n : ℝ) ≤ ((2 ^ (d - 1) : ℕ) : ℝ) := by
            rw [hocc]; exact_mod_cast b.occ_small βx βy u n h3
          refine h5.trans ?_
          have h6 : (2 : ℝ) ≤ n := by exact_mod_cast h4
          calc ((2 ^ (d - 1) : ℕ) : ℝ) = (2 : ℝ) ^ ((d : ℝ) - 1) := by
                push_cast; rw [← Real.rpow_natCast, Nat.cast_sub (by omega)]; norm_num
            _ ≤ (2 : ℝ) ^ a := Real.rpow_le_rpow_of_exponent_le (by norm_num) ha1
            _ ≤ _ := Real.rpow_le_rpow (by norm_num) h6 (by linarith)
  · subst h
    have e1 := count_eq b βx βy u (fun i => by have := hu i; omega)
    rw [one_le_floor_eq (by linarith)] at e1
    have e2 : cubeCount (b.Z βx βy) u P.M ≤ ⌊(P.M : ℝ) ^ a⌋₊ := by
      by_cases hI : (fun i => u i - 1) ∈ P.I
      · have hx := hxy _ hI
        rcases Nat.even_or_odd d with he | ho
        · have h1 : ¬ Odd d := Nat.not_odd_iff_even.2 he
          rw [he.neg_one_pow] at e1
          rw [Nat.even_iff.1 he] at e1
          simp only [h1, decide_false] at hx
          cases hbx : βx (fun i => u i - 1)
          · simp only [hbx, hI] at e1; simp at e1; split_ifs at e1 <;> omega
          · simp only [hbx, hx hbx, hI] at e1; simp at e1; omega
        · rw [ho.neg_one_pow] at e1
          rw [Nat.odd_iff.1 ho] at e1
          simp only [ho, decide_true] at hx
          cases hbx : βx (fun i => u i - 1)
          · simp only [hbx, hI] at e1; simp at e1; split_ifs at e1 <;> omega
          · simp only [hbx, hx hbx, hI] at e1; simp at e1; omega
      · simp only [hI, false_and, if_false] at e1
        have := Nat.mod_lt d (show 0 < 2 by norm_num)
        omega
    exact (Nat.cast_le.2 e2).trans (Nat.floor_le (by positivity))
  · have h3 := count_plus H b βx βy u (n - P.M) (by omega) (fun i => (hu i).1)
      (fun i => by have := hu i; push_cast [Nat.cast_sub h.le]; omega)
    rwa [Nat.add_sub_of_le h.le] at h3

lemma mem_shift (hxy : ∀ X ∈ P.I, βx X = true → βy X = decide (Odd d)) :
    b.Z βx βy ∈ densityShift d a := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast P.hd
  have ha1 := H.ha1
  have mono : ∀ (u v : Fin d → ℤ) (n n' : ℕ), (∀ z : Fin d → ℤ, (∀ i, u i ≤ z i ∧ z i < u i + n) →
      (∀ i, 0 ≤ z i ∧ z i < P.M + P.w) → ∀ i, v i ≤ z i ∧ z i < v i + n') →
      cubeCount (b.Z βx βy) u n ≤ cubeCount (b.Z βx βy) v n' := by
    intro u v n n' h
    refine Finset.card_le_card fun z hz => ?_
    have h1 := b.mem_occ βx βy (u := u) (n := n) hz
    refine mem_filter.2 ⟨?_, (mem_filter.1 hz).2⟩
    exact Fintype.mem_piFinset.2 fun i => mem_Ico.2 (h z h1.1 h1.2.1 i)
  intro n hn u
  by_cases hN : n ≤ P.M + P.w
  · have h1 := mono u (fun i => max 0 (min (u i) (P.M + P.w - n))) n n (fun z h1 h2 i => by
      have := h1 i; have := h2 i; omega)
    refine (Nat.cast_le.2 h1).trans (count_in H b βx βy hxy n hn _ fun i => ?_)
    omega
  · push Not at hN
    have h1 := mono u (fun _ => 0) n (P.M + P.w) (fun z h1 h2 i => by
      have := h2 i; push_cast; omega)
    refine (Nat.cast_le.2 h1).trans ((count_in H b βx βy hxy (P.M + P.w)
      (by have := P.M_pos; omega) (fun _ => 0) fun i => ⟨le_rfl, by push_cast; omega⟩).trans ?_)
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hN.le) (by linarith)

omit H in
lemma not_mem_shift (ha : 0 ≤ a) {X : Fin d → ℤ} (hX : X ∈ P.I) (hx : βx X = true)
    (hy : βy X = !decide (Odd d)) : b.Z βx βy ∉ densityShift d a := by
  intro h
  have hX' := (Par.mem_I.1 hX).1
  have h1 := h P.M P.M_pos (fun i => X i + 1)
  have e1 := count_eq b βx βy (fun i => X i + 1) (fun i => by have := hX' i; omega)
  rw [one_le_floor_eq ha] at e1
  have e0 : (fun i => X i + 1 - 1) = X := by ext i; ring
  simp only [e0] at e1
  have e2 : cubeCount (b.Z βx βy) (fun i => X i + 1) P.M = ⌊(P.M : ℝ) ^ a⌋₊ + 1 := by
    rcases Nat.even_or_odd d with he | ho
    · have h2 : ¬ Odd d := Nat.not_odd_iff_even.2 he
      rw [he.neg_one_pow, Nat.even_iff.1 he] at e1
      simp only [h2, decide_false, Bool.not_false] at hy
      simp only [hX, hx, hy] at e1; simp at e1; omega
    · rw [ho.neg_one_pow, Nat.odd_iff.1 ho] at e1
      simp only [ho, decide_true, Bool.not_true] at hy
      simp only [hX, hx, hy] at e1; simp at e1; omega
  rw [e2] at h1
  have h3 := Nat.lt_floor_add_one ((P.M : ℝ) ^ a)
  push_cast at h1; linarith

/-- The states of the north-east window. -/
def bx (P : Par d) (x : {X // X ∈ P.I} → Bool) (X : Fin d → ℤ) : Bool :=
  if h : X ∈ P.I then x ⟨X, h⟩ else false

/-- The states of the south-west window; the meaning of a bit depends on the parity of `d`. -/
def byy (P : Par d) (y : {X // X ∈ P.I} → Bool) (X : Fin d → ℤ) : Bool :=
  if h : X ∈ P.I then (if Odd d then !(y ⟨X, h⟩) else y ⟨X, h⟩) else false

/-- The family of disjointness tests. -/
noncomputable def family : Family (densityShift d a) P.w {X // X ∈ P.I} where
  o := P.M
  Z x y := b.Z (bx P x) (byy P y)
  inside := by
    intro x y y' c hc
    unfold Base.Z Base.zval Base.st
    have h1 : ¬ ∀ i, c i < P.M := fun h => by
      have := h ⟨0, by have := P.hd; omega⟩; have := hc ⟨0, by have := P.hd; omega⟩; omega
    simp only [h1, if_false]
  outside := by
    intro x x' y c hc
    unfold Base.Z Base.zval Base.st
    by_cases h0 : ∀ i, 0 ≤ c i ∧ c i < P.M + P.w
    · have h1 : ¬ ∀ i, (P.M : ℤ) ≤ c i := fun h => hc fun i => ⟨h i, (h0 i).2⟩
      simp only [h1, if_false]
    · simp only [h0, if_false]
  mem := by
    intro x
    refine mem_shift H b _ _ fun X hX hx => ?_
    simp only [bx, hX, dif_pos] at hx
    by_cases h : Odd d <;> simp [byy, hX, h, hx]
  not_mem := by
    intro x y X hx hy
    have ha1 := H.ha1
    have hd' : (3 : ℝ) ≤ d := by exact_mod_cast P.hd
    refine not_mem_shift b _ _ (by linarith) X.2 (by simp [bx, hx]) ?_
    by_cases h : Odd d <;> simp [byy, h, hy]

omit H in
/-- The number of tests. -/
lemma card_I_ge (P : Par d) : (P.w - 1) ^ (d - 1) * (P.ρ - 1) ≤ P.I.card := by
  have hd := P.hd
  have hw := P.w_ge
  let k : Fin d := ⟨0, by omega⟩
  have h := le_count (m := P.m) (fun _ : Fin d => Ico (0 : ℤ) (P.w - 1)) k (P.ρ - 1) (fun r => by
    have h1 := (line_count (m := P.m) k 0 r (P.w - 1)).1
    rw [show (0 : ℤ) + (P.w - 1 : ℕ) = P.w - 1 by omega] at h1
    refine le_trans ?_ h1
    rw [show modE d P.m = P.E from rfl, Nat.le_div_iff_mul_le P.E_pos, Nat.sub_mul, one_mul]
    have := P.E_pos
    unfold Par.w; omega)
  have h2 : ∏ _l ∈ univ.erase k, (Ico (0 : ℤ) (P.w - 1)).card = (P.w - 1) ^ (d - 1) := by
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin, Int.card_Ico]
    congr 1; omega
  rwa [h2] at h

end

end DensityShiftD

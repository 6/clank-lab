import FoxLi.Host
import FoxLi.Embed

set_option linter.unusedSectionVars false

/-! Inside a usable leaf the wanted edges are spread out, up to a small rectangle loss. -/

namespace FoxLi
open Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma subset_mean (f : V → ℝ) {z : ℕ} (hz : 0 < z) : ∀ (c : ℕ) (B : Finset V), B.card = c → z ≤ c →
    ∃ Y ⊆ B, Y.card = z ∧ B.card * ∑ v ∈ Y, f v ≤ z * ∑ v ∈ B, f v := by
  intro c
  induction c with
  | zero => intro B _ h; omega
  | succ c ih =>
    intro B hB hzc
    by_cases e : z = c + 1
    · exact ⟨B, subset_rfl, by omega, by rw [hB, e]⟩
    · have ne : B.Nonempty := card_pos.mp (by omega)
      obtain ⟨v, hv, hmax⟩ := exists_max_image B f ne
      obtain ⟨Y, h1, h2, h3⟩ := ih (B.erase v) (by rw [card_erase_of_mem hv]; omega) (by omega)
      refine ⟨Y, h1.trans (erase_subset _ _), h2, ?_⟩
      have c0 : (0:ℝ) < c := by exact_mod_cast (by omega : 0 < c)
      have e1 : ((B.erase v).card : ℝ) = c := by
        have : (B.erase v).card = c := by rw [card_erase_of_mem hv]; omega
        exact_mod_cast this
      have e2 : ∑ x ∈ B.erase v, f x = ∑ x ∈ B, f x - f v := by
        rw [← add_sum_erase B f hv]; ring
      have e3 : (B.card : ℝ) = c + 1 := by exact_mod_cast hB
      have m : ∑ x ∈ B, f x ≤ (c + 1) * f v := by
        have := sum_le_sum fun x hx => hmax x hx
        rwa [sum_const, nsmul_eq_mul, e3] at this
      rw [e1, e2] at h3
      rw [e3]
      have hz' : (0:ℝ) < z := by exact_mod_cast hz
      have h4 := mul_le_mul_of_nonneg_left h3 (by linarith : (0:ℝ) ≤ c + 1)
      have h5 := mul_le_mul_of_nonneg_left m hz'.le
      refine le_of_mul_le_mul_left ?_ c0
      nlinarith

lemma rows {G : V → V → ℝ} (G0 : ∀ u v, 0 ≤ G u v) {S A B : Finset V} (hA : A ⊆ S) (hB : B ⊆ S)
    {z : ℕ} (hz : 0 < z) {ϑ : ℝ} (hϑ : 0 < ϑ)
    (h : ∀ X ⊆ A, ∀ Y ⊆ B, X.card = z → Y.card = z → Disjoint X Y →
      ϑ * z ^ 2 < ∑ u ∈ X, ∑ v ∈ Y, G u v) :
    ∑ u ∈ A, ∑ v ∈ B, (1 - 2 / ϑ * G u v) ≤ 2 * z * S.card := by
  have cA : (A.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card hA
  have cB : (B.card : ℝ) ≤ S.card := by exact_mod_cast card_le_card hB
  have hz' : (0:ℝ) < z := by exact_mod_cast hz
  have B0 : (0:ℝ) ≤ B.card := Nat.cast_nonneg _
  have row : ∀ u, ∑ v ∈ B, (1 - 2 / ϑ * G u v) = B.card - 2 / ϑ * ∑ v ∈ B, G u v := by
    intro u; rw [sum_sub_distrib, ← mul_sum]; simp
  simp only [row]
  have g0 : ∀ u, 0 ≤ 2 / ϑ * ∑ v ∈ B, G u v := fun u =>
    mul_nonneg (by positivity) (sum_nonneg fun v _ => G0 u v)
  let A0 := A.filter fun u => ∑ v ∈ B, G u v < ϑ * B.card / 2
  have le1 : ∑ u ∈ A, ((B.card:ℝ) - 2 / ϑ * ∑ v ∈ B, G u v) ≤ A0.card * B.card := by
    rw [← sum_filter_add_sum_filter_not A (fun u => ∑ v ∈ B, G u v < ϑ * B.card / 2)]
    have p1 : ∑ u ∈ A.filter (fun u => ∑ v ∈ B, G u v < ϑ * B.card / 2),
        ((B.card:ℝ) - 2 / ϑ * ∑ v ∈ B, G u v) ≤ A0.card * B.card := by
      refine (sum_le_sum fun u _ => sub_le_self _ (g0 u)).trans ?_
      rw [sum_const, nsmul_eq_mul]
    have p2 : ∑ u ∈ A.filter (fun u => ¬ ∑ v ∈ B, G u v < ϑ * B.card / 2),
        ((B.card:ℝ) - 2 / ϑ * ∑ v ∈ B, G u v) ≤ 0 := by
      refine sum_nonpos fun u hu => ?_
      have := not_lt.mp (mem_filter.mp hu).2
      have h2 := mul_le_mul_of_nonneg_left this (by positivity : (0:ℝ) ≤ 2 / ϑ)
      have : 2 / ϑ * (ϑ * B.card / 2) = B.card := by field_simp
      linarith
    linarith
  by_cases hA0 : A0.card < z
  · have : (A0.card : ℝ) ≤ z := by exact_mod_cast hA0.le
    have := mul_le_mul this cB B0 hz'.le
    nlinarith [mul_nonneg hz'.le (Nat.cast_nonneg (α := ℝ) S.card)]
  · have cA0 : (A0.card : ℝ) ≤ S.card :=
      le_trans (by exact_mod_cast card_le_card (filter_subset _ _)) cA
    have key : (B.card : ℝ) ≤ 2 * z := by
      by_contra hn
      push Not at hn
      obtain ⟨X, hX, cX⟩ := exists_subset_card_eq (not_lt.mp hA0)
      have cBX : (B.card : ℝ) ≤ (B \ X).card + z := by
        have : B.card ≤ (B \ X).card + X.card := by
          have := card_le_card (show B ⊆ (B \ X) ∪ X from fun v hv => by
            by_cases h : v ∈ X <;> simp [h, hv])
          exact this.trans (card_union_le _ _)
        rw [cX] at this; exact_mod_cast this
      have big : z ≤ (B \ X).card := by
        have : (z:ℝ) ≤ (B \ X).card := by linarith
        exact_mod_cast this
      obtain ⟨Y, hY, cY, mY⟩ := subset_mean (fun v => ∑ u ∈ X, G u v) hz _ (B \ X) rfl big
      have sm : ∑ v ∈ B \ X, ∑ u ∈ X, G u v ≤ z * (ϑ * B.card / 2) := by
        rw [sum_comm]
        calc _ ≤ ∑ u ∈ X, ϑ * B.card / 2 := by
              refine sum_le_sum fun u hu => ?_
              refine le_trans ?_ (mem_filter.mp (hX hu)).2.le
              exact sum_le_sum_of_subset_of_nonneg sdiff_subset fun v _ _ => G0 u v
          _ = _ := by rw [sum_const, nsmul_eq_mul, cX]
      have gt := h X (hX.trans (filter_subset _ _)) Y (hY.trans sdiff_subset) cX cY
        (disjoint_of_subset_right hY disjoint_sdiff)
      rw [sum_comm] at gt
      have pos : (0:ℝ) < (B \ X).card := by linarith
      have h1 : ((B \ X).card : ℝ) * (ϑ * z ^ 2) < z * (z * (ϑ * B.card / 2)) :=
        lt_of_lt_of_le (mul_lt_mul_of_pos_left gt pos)
          (mY.trans (mul_le_mul_of_nonneg_left sm hz'.le))
      have h2 : 0 < ϑ * (z:ℝ) ^ 2 := by positivity
      have h3 : ((B \ X).card : ℝ) * (ϑ * z ^ 2) < (B.card / 2) * (ϑ * z ^ 2) := by linarith
      have := lt_of_mul_lt_mul_right h3 h2.le
      linarith
    refine le1.trans ?_
    calc _ ≤ (S.card : ℝ) * (2 * z) := mul_le_mul cA0 key B0 (Nat.cast_nonneg _)
      _ = _ := by ring

/-- The weight of a pair inside a leaf: a multiple of the wanted-edge indicator, larger when an
end is marked. -/
noncomputable def wt (G : V → V → ℝ) (C : Finset V) (q0 q1 : ℝ) (u v : V) : ℝ :=
  (if u ∈ C ∨ v ∈ C then q1 else q0) * G u v

/-- Rectangle loss of the weight, for measures supported off the first exceptional set. -/
lemma wt_loss {G : V → V → ℝ} (G0 : ∀ u v, 0 ≤ G u v) {S S' C : Finset V} (hS : S' ⊆ S)
    {z : ℕ} (hz : 0 < z) {ϑw ϑs Km A : ℝ} (hw : 0 < ϑw) (hs : 0 < ϑs) (hK : 0 < Km) (hA : 0 ≤ A)
    (h1 : ∀ X ⊆ S', ∀ Y ⊆ S', X.card = z → Y.card = z → Disjoint X Y →
      ϑs * z ^ 2 < ∑ u ∈ X, ∑ v ∈ Y, G u v)
    (h2 : ∀ X ⊆ S' \ C, ∀ Y ⊆ S' \ C, X.card = z → Y.card = z → Disjoint X Y →
      ϑw * z ^ 2 < ∑ u ∈ X, ∑ v ∈ Y, G u v)
    {μ ν : V → ℝ} (μ0 : ∀ v, 0 ≤ μ v) (ν0 : ∀ v, 0 ≤ ν v) (μ1 : ∀ v, μ v ≤ A) (ν1 : ∀ v, ν v ≤ A)
    (μs : ∀ v, v ∉ S' → μ v = 0) (νs : ∀ v, v ∉ S' → ν v = 0) :
    D (fun u v => (1 - wt G C (2 / ϑw) (2 / ϑs) u v) / Km) μ ν ≤ A * A * (8 * z * S.card / Km) := by
  refine D_le fun X Y => ?_
  have e : ∑ u ∈ X, ∑ v ∈ Y, (1 - wt G C (2 / ϑw) (2 / ϑs) u v) / Km * μ u * ν v
      = ∑ u ∈ X, ∑ v ∈ Y, (ind (u ∈ S' ∧ v ∈ S') * ((1 - wt G C (2 / ϑw) (2 / ϑs) u v) / Km))
        * μ u * ν v := by
    refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
    by_cases hu : u ∈ S'
    · by_cases hv : v ∈ S'
      · rw [ind_true ⟨hu, hv⟩]; ring
      · rw [νs v hv]; ring
    · rw [μs u hu]; ring
  rw [e]
  refine bilinear_le hA hA (fun X Y => ?_) μ0 μ1 ν0 ν1 X Y
  -- restrict to the support and split by marks
  have cutS : ∀ (f : V → V → ℝ), ∑ u ∈ X, ∑ v ∈ Y, ind (u ∈ S' ∧ v ∈ S') * f u v
      = ∑ u ∈ X ∩ S', ∑ v ∈ Y ∩ S', f u v := by
    intro f
    rw [← filter_mem_eq_inter, sum_filter]
    refine sum_congr rfl fun u _ => ?_
    split_ifs with hu
    · rw [← filter_mem_eq_inter, sum_filter]
      refine sum_congr rfl fun v _ => ?_
      split_ifs with hv
      · rw [ind_true ⟨hu, hv⟩, one_mul]
      · rw [ind_false fun h => hv h.2, zero_mul]
    · exact sum_eq_zero fun v _ => by rw [ind_false fun h => hu h.1, zero_mul]
  rw [cutS]
  simp only [← sum_div]
  refine div_le_div_of_nonneg_right ?_ hK.le
  set X' := X ∩ S'
  set Y' := Y ∩ S'
  have hX' : X' ⊆ S' := inter_subset_right
  have hY' : Y' ⊆ S' := inter_subset_right
  have sp : ∀ f : V → V → ℝ, ∑ u ∈ X', ∑ v ∈ Y', f u v
      = (∑ u ∈ X' ∩ C, ∑ v ∈ Y' ∩ C, f u v + ∑ u ∈ X' ∩ C, ∑ v ∈ Y' \ C, f u v)
        + (∑ u ∈ X' \ C, ∑ v ∈ Y' ∩ C, f u v + ∑ u ∈ X' \ C, ∑ v ∈ Y' \ C, f u v) := by
    intro f
    rw [← sum_inter_add_sum_sdiff X' C, ← sum_add_distrib, ← sum_add_distrib]
    congr 1 <;> exact sum_congr rfl fun u _ => (sum_inter_add_sum_sdiff Y' C _).symm
  rw [sp]
  have s1 : ∀ A ⊆ S', ∀ B ⊆ S', (∀ u ∈ A, ∀ v ∈ B, u ∈ C ∨ v ∈ C) →
      ∑ u ∈ A, ∑ v ∈ B, (1 - wt G C (2 / ϑw) (2 / ϑs) u v) ≤ 2 * z * S.card := by
    intro A hA B hB hm
    refine le_trans (le_of_eq ?_) (rows G0 (hA.trans hS) (hB.trans hS) hz hs
      fun X hX Y hY => h1 X (hX.trans hA) Y (hY.trans hB))
    exact sum_congr rfl fun u hu => sum_congr rfl fun v hv => by rw [wt, if_pos (hm u hu v hv)]
  have s2 : ∑ u ∈ X' \ C, ∑ v ∈ Y' \ C, (1 - wt G C (2 / ϑw) (2 / ϑs) u v) ≤ 2 * z * S.card := by
    refine le_trans (le_of_eq ?_) (rows G0 ((sdiff_subset.trans hX').trans hS)
      ((sdiff_subset.trans hY').trans hS) hz hw
      fun X hX Y hY => h2 X (hX.trans (sdiff_subset_sdiff hX' subset_rfl)) Y
        (hY.trans (sdiff_subset_sdiff hY' subset_rfl)))
    refine sum_congr rfl fun u hu => sum_congr rfl fun v hv => ?_
    rw [wt, if_neg]; push Not
    exact ⟨(mem_sdiff.mp hu).2, (mem_sdiff.mp hv).2⟩
  have a1 := s1 (X' ∩ C) (inter_subset_left.trans hX') (Y' ∩ C) (inter_subset_left.trans hY')
    fun u hu v _ => Or.inl (mem_inter.mp hu).2
  have a2 := s1 (X' ∩ C) (inter_subset_left.trans hX') (Y' \ C) (sdiff_subset.trans hY')
    fun u hu v _ => Or.inl (mem_inter.mp hu).2
  have a3 := s1 (X' \ C) (sdiff_subset.trans hX') (Y' ∩ C) (inter_subset_left.trans hY')
    fun u _ v hv => Or.inr (mem_inter.mp hv).2
  linarith

end FoxLi

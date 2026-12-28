import ExRoads
import Ordered

/-! Ordinary positions in a sparse profile. -/
namespace Traffic.ExRoads
noncomputable section
open Finset

variable {m K J l h : ℕ} {p : Profile m} {b c U : ℝ}

/-- The half-open interval of sites with natural endpoints. -/
def strip (m l h : ℕ) : Finset (Fin m) :=
  univ.filter fun i => l ≤ i.val ∧ i.val < h

@[simp] lemma mem_strip {i : Fin m} : i ∈ strip m l h ↔ l ≤ i.val ∧ i.val < h := by
  simp [strip]

/-- At most J slopes strictly above b on each interval of length at most K. -/
def Sparse (p : Profile m) (K J : ℕ) (b : ℝ) : Prop :=
  ∀ l h : ℕ, l ≤ h → h ≤ m → h - l ≤ K →
    ((strip m l h).filter fun i => b < p i).card ≤ J

lemma card_strip (hh : h ≤ m) : (strip m l h).card = h - l := by
  rw [← Nat.card_Ico]
  apply card_bij (fun i _ => i.val)
  · intro i hi
    exact mem_Ico.mpr (mem_strip.mp hi)
  · intro i _ j _ he
    exact Fin.ext he
  · intro n hn
    obtain ⟨hl, hu⟩ := mem_Ico.mp hn
    exact ⟨⟨n, hu.trans_le hh⟩, mem_strip.mpr ⟨hl, hu⟩, rfl⟩

lemma stamp_sub_eq_strip (p : Profile m) (hl : l ≤ h) :
    stamp p h - stamp p l = (∑ i ∈ strip m l h, p i) / (m : ℝ) := by
  unfold stamp strip
  rw [← sub_div, ← sum_sub_distrib, sum_filter]
  congr 1
  apply sum_congr rfl
  intro i _
  split_ifs <;> first | omega | simp

lemma strip_split (p : Profile m) {k : ℕ} (hl : l ≤ k) (hh : k ≤ h) :
    (∑ i ∈ strip m l h, p i) =
      (∑ i ∈ strip m l k, p i) + ∑ i ∈ strip m k h, p i := by
  unfold strip
  rw [sum_filter, sum_filter, sum_filter, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  split_ifs <;> first | omega | simp

lemma Sparse.short_sum (sp : Sparse p K J b) (hp : ∀ i, p i ≤ U)
    (hb : 0 ≤ b) (hU : 0 ≤ U) (hl : l ≤ h) (hh : h ≤ m) (hk : h - l ≤ K) :
    (∑ i ∈ strip m l h, p i) ≤ ((h : ℝ) - l) * b + J * U := by
  calc
    _ ≤ ∑ i ∈ strip m l h, (b + if b < p i then U else 0) := by
      apply sum_le_sum
      intro i _
      split
      · exact (hp i).trans (le_add_of_nonneg_left hb)
      · simpa using le_of_not_gt (by assumption : ¬ b < p i)
    _ ≤ _ := by
      rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
        nsmul_eq_mul, card_strip hh, Nat.cast_sub hl]
      exact add_le_add_right (mul_le_mul_of_nonneg_right
        (by exact_mod_cast sp l h hl hh hk) hU) _

/-- Remove a final full block. If the remainder is short, pay for both
blocks out of the slack of the full block. -/
theorem Sparse.long_sum (sp : Sparse p K J b) (hK : 0 < K) (hp : ∀ i, p i ≤ U)
    (hb : 0 ≤ b) (hbc : b ≤ c) (hU : 1 ≤ U)
    (slack : (K : ℝ) * (c - b) ≥ 2 * J * U)
    (hh : h ≤ m) (hk : K ≤ h - l) :
    (∑ i ∈ strip m l h, p i) ≤ ((h : ℝ) - l) * c := by
  induction h using Nat.strong_induction_on with
  | h h ih =>
    have hl : l ≤ h - K := by omega
    have he : h - K ≤ h := Nat.sub_le _ _
    have hU0 : 0 ≤ U := zero_le_one.trans hU
    have last := sp.short_sum hp hb hU0 he hh (by omega)
    have left := Nat.cast_le (α := ℝ) |>.mpr hl
    have full : (h : ℝ) - ↑(h - K) = K := by
      rw [Nat.cast_sub (show K ≤ h by omega)]
      exact sub_sub_cancel _ _
    rw [strip_split p hl he]
    rw [full] at last
    have cost : (K : ℝ) * b + 2 * J * U ≤ K * c := by
      rw [mul_sub] at slack
      linarith
    have total : ((h : ℝ) - l) * c = (↑(h - K) - (l : ℝ)) * c + K * c := by
      rw [← add_mul, ← full]
      ring
    rw [total]
    by_cases hrem : K ≤ h - K - l
    · have first := ih (h - K) (by omega) (he.trans hh) hrem
      exact add_le_add first (by linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) J) hU0])
    · have first := sp.short_sum hp hb hU0 hl (he.trans hh) (le_of_not_ge hrem)
      have rate := mul_le_mul_of_nonneg_left hbc (sub_nonneg.mpr left)
      linarith

theorem Sparse.long_stamp (sp : Sparse p K J b) (hK : 0 < K) (hp : ∀ i, p i ≤ U)
    (hb : 0 ≤ b) (hbc : b ≤ c) (hU : 1 ≤ U)
    (slack : (K : ℝ) * (c - b) ≥ 2 * J * U)
    (hh : h ≤ m) (hk : K ≤ h - l) :
    stamp p h - stamp p l ≤ ((h : ℝ) - l) * c / (m : ℝ) := by
  rw [stamp_sub_eq_strip p (by omega : l ≤ h)]
  exact div_le_div_of_nonneg_right (sp.long_sum hK hp hb hbc hU slack hh hk)
    (Nat.cast_nonneg _)

variable {g : Grid} {Φ : Prices g.m} {d : ℝ}

/-- At an ordinary site the current slope is small and every preceding
stretch has average at most one. -/
theorem Sparse.ordinary_price {p : Profile g.m} (sp : Sparse p K J b)
    (hK : 0 < K) (hp : ∀ i, p i ≤ U) (hb : 0 ≤ b) (hbc : b ≤ c)
    (hc : c ≤ 1) (hU : 1 ≤ U) (slack : (K : ℝ) * (c - b) ≥ 2 * J * U)
    (ht : Tests g Φ) (_hs : g.s ≤ 1/2) (hg : g.has p) (hbd : b ≤ d) (hd : d < 1)
    (i : Fin g.m) (ho : ¬ ∃ j : Fin g.m, j ≤ i ∧ i.val < j.val + K ∧ b < p j) :
    Φ.price p i ≤ Ordered.envelope g Φ d i := by
  have small (j : Fin g.m) (hj : j ≤ i) (hk : i.val < j.val + K) : p j ≤ b :=
    le_of_not_gt fun he => ho ⟨j, hj, hk, he⟩
  have hi := (small i le_rfl (by omega)).trans hbd
  refine le_trans (Ordered.price_le_turn ht hg i ?_)
    (Ordered.turn_le_envelope ht hd i (hg i) hi)
  intro k hk
  by_cases hlen : K ≤ i.val - k
  · refine (sp.long_stamp hK hp hb hbc hU slack i.isLt.le hlen).trans ?_
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    exact mul_le_of_le_one_right (sub_nonneg.mpr (by exact_mod_cast hk)) hc
  · have past : stamp p i.val - stamp p k ≤
        stamp (Ordered.turn g i 1) i.val - stamp (Ordered.turn g i 1) k := by
      apply Ordered.stretch_le hk i.isLt.le
      intro j hj hji
      have hji' : j < i := hji
      simpa [Ordered.turn, hji'] using
        (small j hji'.le (by omega)).trans (hbc.trans hc)
    rwa [Ordered.turn_prefix i 1 _ le_rfl, Ordered.turn_prefix i 1 _ hk, ← sub_div] at past

end
end Traffic.ExRoads

#print axioms Traffic.ExRoads.stamp_sub_eq_strip
#print axioms Traffic.ExRoads.Sparse.short_sum
#print axioms Traffic.ExRoads.Sparse.long_sum
#print axioms Traffic.ExRoads.Sparse.long_stamp
#print axioms Traffic.ExRoads.Sparse.ordinary_price

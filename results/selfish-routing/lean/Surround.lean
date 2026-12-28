import Strips

/-! Surround a selected position with a buffer and a recovery interval. -/
namespace Traffic.ExRoads
noncomputable section
open Finset

variable {m L K J : ℕ} {g : Grid} {Φ : Prices g.m}
variable {u b c a d U : ℝ} {p : Profile g.m} {j i : Fin g.m}

def surroundCuts (j : Fin m) (L K : ℕ) : Cuts m where
  start := j.val - (L + 2*K)
  mid := j.val - 2*K
  stop := min m (j.val + 1 + K)
  sm := by omega
  me := by omega
  bound := by omega

theorem surround_mem (j : Fin m) (L K : ℕ) : j ∈ (surroundCuts j L K).R := by
  simp only [Cuts.mem_R, surroundCuts]
  omega

theorem surround_card_I {j : Fin m} (hj : L + 2*K ≤ j.val) :
    (surroundCuts j L K).I.card = L := by
  change (strip m (j.val - (L + 2*K)) (j.val - 2*K)).card = L
  rw [card_strip (by omega)]
  omega

theorem surround_card_R (j : Fin m) (L K : ℕ) :
    (surroundCuts j L K).R.card ≤ 3*K + 1 := by
  change (strip m (j.val - 2*K) (min m (j.val + 1 + K))).card ≤ 3*K + 1
  rw [card_strip (by omega)]
  omega

/-- Copy every exceptional entry in the second block, even when it is below c.
The selected entry itself is always copied. -/
def surroundX (g : Grid) (p : Profile g.m) (j : Fin g.m) (L K : ℕ)
    (u b c a : ℝ) : Profile g.m := fun i =>
  if i.val < (surroundCuts j L K).start then 1
  else if i.val < (surroundCuts j L K).mid then a
  else if i.val < j.val - K then c
  else if i.val < j.val then (if b < p i then p i else c)
  else if i = j then p i
  else if i.val < (surroundCuts j L K).stop then u
  else g.s

theorem surround_first (hm : (surroundCuts j L K).mid ≤ i.val)
    (hk : i.val < j.val - K) : surroundX g p j L K u b c a i = c := by
  have hs := (surroundCuts j L K).sm.trans hm
  rw [surroundX, ite_eq_right (not_lt.mpr hs), ite_eq_right (not_lt.mpr hm), ite_eq_left hk]

theorem surround_second (hk : j.val - K ≤ i.val) (hij : i.val < j.val) :
    surroundX g p j L K u b c a i = if b < p i then p i else c := by
  have hm : (surroundCuts j L K).mid ≤ i.val := by
    change j.val - 2*K ≤ i.val
    omega
  have hs := (surroundCuts j L K).sm.trans hm
  rw [surroundX, ite_eq_right (not_lt.mpr hs), ite_eq_right (not_lt.mpr hm),
    ite_eq_right (not_lt.mpr hk), ite_eq_left hij]

theorem surround_from (hji : j.val ≤ i.val) :
    surroundX g p j L K u b c a i =
      if i = j then p i else if i.val < (surroundCuts j L K).stop then u else g.s := by
  have hm := ((Cuts.mem_R _ _).mp (surround_mem j L K)).1.trans hji
  have hs := (surroundCuts j L K).sm.trans hm
  have hk := (Nat.sub_le j.val K).trans hji
  rw [surroundX, ite_eq_right (not_lt.mpr hs), ite_eq_right (not_lt.mpr hm),
    ite_eq_right (not_lt.mpr hk), ite_eq_right (not_lt.mpr hji)]

@[simp] theorem surround_self :
    surroundX g p j L K u b c a j = p j := by
  rw [surround_from le_rfl, ite_eq_left rfl]

theorem surround_shape (hj : L + 2*K ≤ j.val) (hg : g.has p)
    (lo : ∀ i, u ≤ p i) (hi : ∀ i, p i ≤ U)
    (hsu : g.s ≤ u) (hub : u ≤ b) (hbc : b ≤ c) (hca : c ≤ a)
    (had : a ≤ d) (hd : d < 1) (hU : 1 ≤ U)
    (gu : u ∈ g.S) (gc : c ∈ g.S) (ga : a ∈ g.S) (gd : d ∈ g.S)
    (gap : (3 * (K : ℝ) + 1) * U ≤ L * (d-a)) (small : 2*g.s*U ≤ u*d) :
    Shape g (surroundCuts j L K) (surroundX g p j L K u b c a) a d u U := by
  have huc := hub.trans hbc
  have hcU := hca.trans (had.trans (hd.le.trans hU))
  refine ⟨?_, ?_, ?_, ?_, ?_, hsu, huc.trans hca, had, hd, hU, gd, ?_, small⟩
  · intro i
    unfold surroundX
    split_ifs <;> first | exact g.topMem | exact ga | exact gc | exact hg i | exact gu | exact g.botMem
  · intro i hi'
    exact ite_eq_left hi'
  · intro i hi'
    obtain ⟨hl, hr⟩ := (Cuts.mem_I _ _).mp hi'
    simp only [surroundX, ite_eq_right (not_lt.mpr hl), ite_eq_left hr]
  · intro i hi'
    obtain ⟨hl, hr⟩ := (Cuts.mem_R _ _).mp hi'
    have hstart := (surroundCuts j L K).sm.trans hl
    simp only [surroundX, ite_eq_right (not_lt.mpr hstart), ite_eq_right (not_lt.mpr hl), ite_eq_left hr]
    split_ifs <;> first | exact ⟨huc, hcU⟩ | exact ⟨lo i, hi i⟩ | exact ⟨le_rfl, huc.trans hcU⟩
  · intro i hi'
    have hstop := (Cuts.mem_T _ _).mp hi'
    have hji := ((Cuts.mem_R _ _).mp (surround_mem j L K)).2.trans_le hstop
    have hne : i ≠ j := Fin.ne_of_val_ne hji.ne'
    rw [surround_from hji.le, ite_eq_right hne, ite_eq_right (not_lt.mpr hstop)]
  · rw [surround_card_I hj]
    exact le_trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast surround_card_R j L K :
        ((surroundCuts j L K).R.card : ℝ) ≤ 3 * (K : ℝ) + 1)
      (zero_le_one.trans hU)) gap

/-- Charge exceptional entries at U. This preserves sparsity and pays for
the deficit of any copied value below c in the comparison of long stretches. -/
private def charged (p : Profile m) (b U : ℝ) : Profile m :=
  fun i => if b < p i then U else p i

private lemma charged_sparse (sp : Sparse p K J b) (U : ℝ) :
    Sparse (charged p b U) K J b := by
  intro l h hl hh hk
  refine le_trans (card_le_card ?_) (sp l h hl hh hk)
  intro i hi
  obtain ⟨hi, he⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hi, ?_⟩
  by_contra hn
  simp only [charged, ite_eq_right hn] at he
  exact hn he

private lemma surround_charge_le (hi : ∀ i, p i ≤ U) (hca : c ≤ a)
    (ha : a ≤ 1) (hU : 1 ≤ U) (hij : i.val < j.val) :
    p i + c ≤ surroundX g p j L K u b c a i + charged p b U i := by
  have hcU := hca.trans (ha.trans hU)
  simp only [surroundX, ite_eq_left hij, charged]
  split_ifs <;> linarith only [hi i, hca, ha, hcU]

private lemma surround_short_le (hbc : b ≤ c)
    (hk : j.val - K ≤ i.val) (hij : i.val < j.val) :
    p i ≤ surroundX g p j L K u b c a i := by
  rw [surround_second hk hij]
  split
  · exact le_rfl
  · rename_i h
    exact (le_of_not_gt h).trans hbc

private lemma surround_future_le (lo : ∀ i, u ≤ p i) (hsu : g.s ≤ u)
    (hji : j.val ≤ i.val) : surroundX g p j L K u b c a i ≤ p i := by
  rw [surround_from hji]
  split_ifs <;> first | exact le_rfl | exact lo i | exact hsu.trans (lo i)

theorem surround_past (sp : Sparse p K J b) (hK : 0 < K)
    (hi : ∀ i, p i ≤ U) (hb : 0 ≤ b) (hbc : b ≤ c) (hca : c ≤ a)
    (ha : a ≤ 1) (hU : 1 ≤ U) (slack : (K : ℝ) * (c-b) ≥ 2*J*U)
    (k : ℕ) (hk : k ≤ j.val) :
    stamp p j.val - stamp p k ≤ stamp (surroundX g p j L K u b c a) j.val -
      stamp (surroundX g p j L K u b c a) k := by
  by_cases hlen : K ≤ j.val - k
  · have top : ∀ i, charged p b U i ≤ U := by
      intro i
      unfold charged
      split <;> first | exact le_rfl | exact hi i
    have avg := (charged_sparse sp U).long_stamp hK top hb hbc hU slack j.isLt.le hlen
    let X := surroundX g p j L K u b c a
    have cost : (∑ i ∈ strip g.m k j.val, (p i + c)) ≤
        ∑ i ∈ strip g.m k j.val, (X i + charged p b U i) := by
      apply sum_le_sum
      intro i h
      exact surround_charge_le hi hca ha hU (mem_strip.mp h).2
    rw [sum_add_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, card_strip j.isLt.le,
      Nat.cast_sub hk] at cost
    have cost' := div_le_div_of_nonneg_right cost (Nat.cast_nonneg (α := ℝ) g.m)
    rw [add_div, add_div] at cost'
    rw [stamp_sub_eq_strip _ hk] at avg
    rw [stamp_sub_eq_strip _ hk, stamp_sub_eq_strip _ hk]
    exact le_of_add_le_add_right (cost'.trans (add_le_add_right avg _))
  · apply Ordered.stretch_le hk j.isLt.le
    intro i hki hij
    exact surround_short_le hbc (by omega) hij

theorem surround_price (ht : Tests g Φ) (hg : g.has p)
    (hx : g.has (surroundX g p j L K u b c a))
    (lo : ∀ i, u ≤ p i) (hi : ∀ i, p i ≤ U)
    (hsu : g.s ≤ u) (hub : u ≤ b) (hbc : b ≤ c) (hca : c ≤ a)
    (ha : a ≤ 1) (hU : 1 ≤ U) (sp : Sparse p K J b) (hK : 0 < K)
    (slack : (K : ℝ) * (c-b) ≥ 2*J*U) :
    Φ.price p j ≤ Φ.price (surroundX g p j L K u b c a) j := by
  have hb := g.pos.le.trans (hsu.trans hub)
  apply Ordered.single_tie ht hg hx j surround_self.symm
  · exact surround_past sp hK hi hb hbc hca ha hU slack
  · intro k hjk hk
    apply Ordered.stretch_le hjk hk
    intro i hji _
    exact surround_future_le lo hsu hji

/-- The selected position belongs to the short region and its price does
not decrease under the explicit surrounding construction. -/
theorem surround (hj : L + 2*K ≤ j.val) (hg : g.has p)
    (lo : ∀ i, u ≤ p i) (hi : ∀ i, p i ≤ U)
    (hsu : g.s ≤ u) (hub : u ≤ b) (hbc : b ≤ c) (hca : c ≤ a)
    (had : a ≤ d) (hd : d < 1) (hU : 1 ≤ U)
    (gu : u ∈ g.S) (gc : c ∈ g.S) (ga : a ∈ g.S) (gd : d ∈ g.S)
    (sp : Sparse p K J b) (hK : 0 < K)
    (slack : (K : ℝ) * (c-b) ≥ 2*J*U)
    (gap : (3 * (K : ℝ) + 1) * U ≤ L * (d-a))
    (small : 2*g.s*U ≤ u*d) (ht : Tests g Φ) :
    Shape g (surroundCuts j L K) (surroundX g p j L K u b c a) a d u U ∧
    j ∈ (surroundCuts j L K).R ∧
    Φ.price p j ≤ Φ.price (surroundX g p j L K u b c a) j := by
  have shape := surround_shape hj hg lo hi hsu hub hbc hca had hd hU gu gc ga gd gap small
  exact ⟨shape, surround_mem j L K, surround_price ht hg shape.has lo hi hsu hub hbc hca
    (had.trans hd.le) hU sp hK slack⟩

end
end Traffic.ExRoads

#print axioms Traffic.ExRoads.surround_mem
#print axioms Traffic.ExRoads.surround_card_I
#print axioms Traffic.ExRoads.surround_card_R
#print axioms Traffic.ExRoads.surround_first
#print axioms Traffic.ExRoads.surround_second
#print axioms Traffic.ExRoads.surround_from
#print axioms Traffic.ExRoads.surround_self
#print axioms Traffic.ExRoads.surround_shape
#print axioms Traffic.ExRoads.surround_past
#print axioms Traffic.ExRoads.surround_price
#print axioms Traffic.ExRoads.surround

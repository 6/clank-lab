import NBody.Conserved

/-!
# Kinetic energy before a stopping event: small pairs form a matching

Adapted from Tanaka, `TruthMines/FiveBody` (MIT licence, see `LICENSE-truth-mines`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable [Setting]

variable {ι : Type*} {m : ι → ℝ} (hm : ∀ i, 0 < m i)

def massesAt (i j : ι) : PairMass := ⟨m i,m j,hm i,hm j⟩

def binding (q u : Config ι) (i j : ι) :=
  (massesAt hm i j).energy (q j - q i) (u j - u i)

def diameter (q : Config ι) (i j k : ι) :=
  max (max ‖q j-q i‖ ‖q k-q i‖) ‖q k-q j‖

variable [Fintype ι]

structure Guard (d B : ℝ) (q u : Config ι) : Prop where
  positive : 0 < d
  nonneg : 0 ≤ B
  mass : ∀ i j, m i*m j*d ^ (-α) ≤ B
  free : Function.Injective q
  upper : totalEnergy m q u ≤ B
  lower : ∀ i j, i ≠ j → -B ≤ binding hm q u i j
  spread : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 100*d ≤ diameter q i j k

def allowance (ι : Type*) [Fintype ι] (B : ℝ) : ℝ := (2+(Fintype.card ι : ℝ)^2)*B

namespace Guard
variable {hm} {d B : ℝ} {q u : Config ι} {i j k : ι}

lemma unique (h : Guard hm d B q u) (hij : i ≠ j) (hik : i ≠ k)
    (hj : ‖q j-q i‖ ≤ 42*d) (hk : ‖q k-q i‖ ≤ 42*d) : j = k := by
  by_contra hn
  have he := h.spread i j k hij hik hn
  have hd := h.positive
  have hkj := norm_sub_le_norm_sub_add_norm_sub (q k) (q i) (q j)
  rw [norm_sub_rev (q i) (q j)] at hkj
  simp only [diameter,le_max_iff] at he
  rcases he with (he|he)|he <;> linarith

def near (q : Config ι) (r : ℝ) (i j : ι) : Prop := i ≠ j ∧ ‖q j-q i‖ < r

omit [Fintype ι] in
lemma near_swap (q : Config ι) (r : ℝ) (i j : ι) : near q r i j ↔ near q r j i := by
  unfold near
  rw [ne_comm,norm_sub_rev]

open Classical in
def credit (m : ι → ℝ) (q u : Config ι) (r : ℝ) (i j : ι) :=
  if near q r i j then (m i/2)*‖u i‖^2 else 0

def single (m : ι → ℝ) (q u : Config ι) (r : ℝ) (i : ι) :=
  (m i/2)*‖u i‖^2 - ∑ j, credit m q u r i j

def share (m : ι → ℝ) (q u : Config ι) (r : ℝ) (i j : ι) :=
  credit m q u r i j + credit m q u r j i + m i*m j*newton (q j-q i)

variable {r : ℝ}

lemma singleton (hi : ∀ j, i ≠ j → r ≤ ‖q j-q i‖) :
    single m q u r i = (m i/2)*‖u i‖^2 := by
  have h : ∀ j, ¬near q r i j := fun j hj => (hi j hj.1).not_gt hj.2
  simp [single,credit,h]

lemma single_nonneg (h : Guard hm d B q u) (hr : r ≤ 42*d) (i : ι) :
    0 ≤ single m q u r i := by
  by_cases hs : ∀ j, i ≠ j → r ≤ ‖q j-q i‖
  · rw [singleton hs]
    exact mul_nonneg (half_pos (hm i)).le (sq_nonneg _)
  push Not at hs
  obtain ⟨j,hij,hj⟩ := hs
  have hn : near q r i j := ⟨hij,hj⟩
  unfold single
  rw [Finset.sum_eq_single j]
  · simp [credit,hn]
  · intro k _ hkj
    have hk : ¬near q r i k :=
      fun hk => hkj (h.unique hk.1 hij (hk.2.le.trans hr) (hj.le.trans hr))
    simp [credit,hk]
  · simp

omit [Fintype ι] in
lemma share_eq (hn : near q r i j) :
    share m q u r i j = (massesAt hm i j).total/2 *
      ‖(massesAt hm i j).center (u i) (u j)‖^2 + binding hm q u i j := by
  have hn' := (near_swap q r i j).mp hn
  have he := (massesAt hm i j).jacobi_norm (u i) (u j)
  simp only [credit,share,ite_eq_left hn,ite_eq_left hn',binding,PairMass.energy]
  simp only [massesAt] at he ⊢
  linarith only [he]

lemma share_lower (h : Guard hm d B q u) (hr : d ≤ r) (i j : ι) :
    -B ≤ share m q u r i j := by
  by_cases hn : near q r i j
  · rw [share_eq (hm := hm) hn]
    exact (h.lower i j hn.1).trans (le_add_of_nonneg_left
      (mul_nonneg (half_pos (massesAt hm i j).total_pos).le (sq_nonneg _)))
  have hn' := mt (near_swap q r j i).mp hn
  simp only [share,credit,ite_eq_right hn,ite_eq_right hn',zero_add,newton]
  by_cases hij : i = j
  · subst j
    simpa [Real.zero_rpow (neg_ne_zero.mpr α_pos.ne')] using h.nonneg
  have he : d ≤ ‖q j-q i‖ := hr.trans (le_of_not_gt fun h' => hn ⟨hij,h'⟩)
  rw [mul_neg,neg_le_neg_iff]
  have hα := α_pos
  have hmm := mul_pos (hm i) (hm j)
  exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos h.positive he
    (neg_nonpos.mpr hα.le)) hmm.le).trans (h.mass i j)
end Guard

section

namespace Guard

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {d B : ℝ} {q u : Config ι} {i j : ι}

lemma account (m : ι → ℝ) (q u : Config ι) (r B : ℝ) :
    2*(∑ i, single m q u r i) + (∑ i, ∑ j, (share m q u r i j + B)) =
      2*totalEnergy m q u + (Fintype.card ι : ℝ)^2*B := by
  have he : (∑ i, ∑ j, credit m q u r j i) = ∑ j, ∑ i, credit m q u r j i := Finset.sum_comm
  simp only [single,share,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,totalEnergy,kinetic,potential,he]
  ring

lemma budget (h : Guard hm d B q u) (r : ℝ) :
    2*(∑ i, single m q u r i) + (∑ i, ∑ j, (share m q u r i j + B)) ≤ allowance ι B := by
  rw [account,allowance]
  linarith only [h.upper]

lemma free_speed (h : Guard hm d B q u) (hi : ∀ j, i ≠ j → d ≤ ‖q j-q i‖) :
    m i * ‖u i‖^2 ≤ allowance ι B := by
  have hu : 0 ≤ ∑ a, ∑ b, (share m q u d a b + B) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
      neg_le_iff_add_nonneg.mp (h.share_lower le_rfl a b)
  have he := Finset.single_le_sum
    (fun a _ => h.single_nonneg (by linarith [h.positive] : d ≤ 42*d) a) (Finset.mem_univ i)
  rw [singleton hi] at he
  linarith only [hu,he,h.budget d]

lemma tight (h : Guard hm d B q u) (hij : i ≠ j) (hne : ‖q j-q i‖ < 42*d) :
    (massesAt hm i j).total/2 * ‖(massesAt hm i j).center (u i) (u j)‖^2 +
      (binding hm q u i j + B) ≤ allowance ι B := by
  have h₀ : d ≤ 42*d := by linarith [h.positive]
  have hu := Finset.sum_nonneg (s := Finset.univ) (fun a _ => h.single_nonneg le_rfl a)
  have hn : ∀ a b, 0 ≤ share m q u (42*d) a b + B := fun a b =>
    neg_le_iff_add_nonneg.mp (h.share_lower h₀ a b)
  have h₁ := Finset.single_le_sum (fun a _ => Finset.sum_nonneg (s := Finset.univ) fun b _ => hn a b)
    (Finset.mem_univ i)
  have h₂ := Finset.single_le_sum (fun b _ => hn i b) (Finset.mem_univ j)
  rw [← add_assoc,← share_eq (r := 42*d) ⟨hij,hne⟩]
  linarith only [h₁,h₂,hu,h.budget (42*d)]

lemma pair_speed (h : Guard hm d B q u) (hij : i ≠ j) (hne : ‖q j-q i‖ < 42*d) :
    (massesAt hm i j).total/2 * ‖(massesAt hm i j).center (u i) (u j)‖^2 ≤ allowance ι B :=
  (le_add_of_nonneg_right (neg_le_iff_add_nonneg.mp (h.lower i j hij))).trans (h.tight hij hne)

lemma pair_energy (h : Guard hm d B q u) (hij : i ≠ j) (hne : ‖q j-q i‖ < 42*d) :
    |binding hm q u i j| ≤ allowance ι B := by
  have hn : B ≤ allowance ι B := by
    unfold allowance
    exact le_mul_of_one_le_left h.nonneg (by linarith [sq_nonneg (Fintype.card ι : ℝ)])
  have he := mul_nonneg (half_pos (massesAt hm i j).total_pos).le
    (sq_nonneg ‖(massesAt hm i j).center (u i) (u j)‖)
  exact abs_le.mpr ⟨(neg_le_neg hn).trans (h.lower i j hij),
    by linarith only [he,h.tight hij hne,h.nonneg]⟩

lemma relative (h : Guard hm d B q u) (hij : i ≠ j) (hne : ‖q j-q i‖ < 42*d) :
    (massesAt hm i j).μ/2 * ‖u j-u i‖^2 ≤
      allowance ι B + m i*m j*‖q j-q i‖ ^ (-α) := by
  have he := (abs_le.mp (h.pair_energy hij hne)).2
  rw [binding,PairMass.energy,newton,mul_neg] at he
  exact sub_le_iff_le_add.mp he

end Guard
end

end NBody

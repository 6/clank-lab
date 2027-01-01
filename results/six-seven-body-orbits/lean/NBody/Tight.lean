import NBody.Region
import NBody.Payment

/-!
# The matching of close pairs, and the energy left for the other coordinates
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable [Setting]

variable {ι : Type} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i} {A Q M L v : ℝ} {q u : Config ι}

/-- A pair closer than `A ℓ(v)`. -/
def Tight (A v : ℝ) (q : Config ι) (a b : ι) : Prop := a ≠ b ∧ ‖q b - q a‖ < A * len v

lemma Tight.symm {a b : ι} (h : Tight A v q a b) : Tight A v q b a :=
  ⟨h.1.symm, by rw [norm_sub_rev]; exact h.2⟩

lemma Tight.unique {a b c : ι} (hs : Safe hm A v q u) (h : Tight A v q a b) (h' : Tight A v q a c) :
    b = c := by
  by_contra hbc
  have hd := hs.spread h.1 h'.1 hbc
  have h₁ := h.2
  have h₂ := h'.2
  have h₃ := norm_sub_le_norm_sub_add_norm_sub (q c) (q a) (q b)
  rw [norm_sub_rev (q a) (q b)] at h₃
  have h₄ : 0 ≤ A * len v := (norm_nonneg _).trans h₁.le
  simp only [diameter, le_max_iff] at hd
  rcases hd with (hd | hd) | hd <;> linarith

/-- The matching formed by a given pair, a third body and the close pairs away from that pair. -/
def tightMatching (hs : Safe hm A v q u) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    Matching ι := by
  classical
  exact
  { i := i, j := j, k := k, hij := hij, hik := hik, hjk := hjk
    F := Finset.univ.filter fun p : ι × ι => Tight A v q p.1 p.2 ∧
      Fintype.equivFin ι p.1 < Fintype.equivFin ι p.2 ∧ (p.1 ≠ i ∧ p.1 ≠ j) ∧ (p.2 ≠ i ∧ p.2 ≠ j)
    ne := fun f hf => (Finset.mem_filter.mp hf).2.1.1
    away := fun f hf => (Finset.mem_filter.mp hf).2.2.2
    disj := by
      intro f hf g hg hfg
      obtain ⟨-,h₁,h₂,-⟩ := Finset.mem_filter.mp hf
      obtain ⟨-,h₃,h₄,-⟩ := Finset.mem_filter.mp hg
      refine ⟨⟨fun e => ?_, fun e => ?_⟩, fun e => ?_, fun e => ?_⟩
      · rw [← e] at h₃
        exact hfg (Prod.ext e (h₁.unique hs h₃))
      · have h := h₃.symm
        rw [← e] at h
        have h' := h₁.unique hs h
        rw [e, h'] at h₂
        exact h₂.not_gt h₄
      · rw [← e] at h₃
        have h' := h₁.symm.unique hs h₃
        rw [e, h'] at h₂
        exact h₂.not_gt h₄
      · have h := h₃.symm
        rw [← e] at h
        exact hfg (Prod.ext (h₁.symm.unique hs h) e) }

lemma mem_tightMatching (hs : Safe hm A v q u) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (p : ι × ι) : p ∈ (tightMatching hs hij hik hjk).F ↔ Tight A v q p.1 p.2 ∧
      Fintype.equivFin ι p.1 < Fintype.equivFin ι p.2 ∧ (p.1 ≠ i ∧ p.1 ≠ j) ∧ (p.2 ≠ i ∧ p.2 ≠ j) := by
  simp [tightMatching]

/-- A matching is full when every close pair occurs in it. -/
def Matching.Covers (μ : Matching ι) (A v : ℝ) (q : Config ι) : Prop :=
  (∀ f ∈ μ.F, Tight A v q f.1 f.2) ∧
  ∀ a b, Tight A v q a b → (a,b) ∈ μ.F ∨ (b,a) ∈ μ.F ∨ (a = μ.i ∧ b = μ.j) ∨ (a = μ.j ∧ b = μ.i)

lemma tightMatching_covers (hs : Safe hm A v q u) {i j k : ι} (hij : i ≠ j) (hik : i ≠ k)
    (hjk : j ≠ k) (hi : ∀ b, Tight A v q i b → b = j) (hj : ∀ b, Tight A v q j b → b = i) :
    (tightMatching hs hij hik hjk).Covers A v q := by
  refine ⟨fun f hf => ((mem_tightMatching hs hij hik hjk f).mp hf).1, fun a b h => ?_⟩
  simp only [mem_tightMatching]
  have e₁ : (tightMatching hs hij hik hjk).i = i := rfl
  have e₂ : (tightMatching hs hij hik hjk).j = j := rfl
  rw [e₁, e₂]
  by_cases ai : a = i
  · subst ai; exact Or.inr (Or.inr (Or.inl ⟨rfl, hi b h⟩))
  by_cases aj : a = j
  · subst aj; exact Or.inr (Or.inr (Or.inr ⟨rfl, hj b h⟩))
  by_cases bi : b = i
  · subst bi; exact absurd (hi a h.symm) aj
  by_cases bj : b = j
  · subst bj; exact absurd (hj a h.symm) ai
  rcases lt_or_gt_of_ne ((Fintype.equivFin ι).injective.ne h.1) with h' | h'
  · exact Or.inl ⟨h,h',⟨ai,aj⟩,bi,bj⟩
  · exact Or.inr (Or.inl ⟨h.symm,h',⟨bi,bj⟩,ai,aj⟩)

lemma newton_nonpos (y : Space) : newton y ≤ 0 :=
  neg_nonpos.mpr (Real.rpow_nonneg (norm_nonneg _) _)

lemma newton_neg (y : Space) : newton (-y) = newton y := by simp [newton]

/-- The potential is carried by the pairs of the matching, up to `O(v²)`. -/
lemma Matching.Covers.potential {μ : Matching ι} (h : μ.Covers A v q) (hm : ∀ i, 0 < m i)
    (hA : 1 ≤ A) (hv : 0 < v) (hQ : ∀ a b, m a * m b ≤ Q) (hQ0 : 0 ≤ Q) :
    (m μ.i * m μ.j * newton (q μ.j - q μ.i) + ∑ f ∈ μ.F, m f.1 * m f.2 * newton (q f.2 - q f.1))
      - (Fintype.card ι : ℝ)^2 * (Q * v^2) / 2 ≤ NBody.potential m q := by
  classical
  let w (p : ι × ι) : ℝ := m p.1 * m p.2 * newton (q p.2 - q p.1)
  have hws (p : ι × ι) : w p.swap = w p := by
    simp only [w, Prod.fst_swap, Prod.snd_swap]
    rw [← neg_sub, newton_neg, mul_comm (m p.2)]
  let S := insert (μ.i,μ.j) μ.F
  have hni : (μ.i,μ.j) ∉ μ.F := fun hf => (μ.away _ hf).1.1 rfl
  have hd : Disjoint S (S.image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro f hf hf'
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf'
    rcases Finset.mem_insert.mp hf with h₁ | h₁ <;> rcases Finset.mem_insert.mp hg with h₂ | h₂
    · rw [h₂] at h₁
      exact μ.hij (congrArg Prod.snd h₁)
    · exact (μ.away _ h₂).2.1 (congrArg Prod.fst h₁)
    · rw [h₂] at h₁
      exact (μ.away _ h₁).1.2 rfl
    · by_cases he : g.swap = g
      · exact μ.ne g h₂ (congrArg Prod.snd he)
      · exact (μ.disj _ h₁ _ h₂ he).1.2 rfl
  have hsum : ∑ p ∈ S ∪ S.image Prod.swap, w p = 2 * ∑ p ∈ S, w p := by
    rw [Finset.sum_union hd, Finset.sum_image Prod.swap_injective.injOn]
    simp only [hws]
    ring
  have hrest : -((Fintype.card ι : ℝ)^2 * (Q * v^2)) ≤ ∑ p ∈ (S ∪ S.image Prod.swap)ᶜ, w p := by
    have h₁ : ∀ p ∈ (S ∪ S.image Prod.swap)ᶜ, -(Q * v^2) ≤ w p := by
      intro p hp
      have hp' : p ∉ S ∧ p ∉ S.image Prod.swap := by
        simpa only [Finset.mem_compl, Finset.mem_union, not_or] using hp
      by_cases he : p.1 = p.2
      · have : w p = 0 := by simp [w, he, newton, Real.zero_rpow (neg_ne_zero.mpr α_pos.ne')]
        rw [this]
        have := mul_nonneg hQ0 (sq_nonneg v)
        linarith
      have ht : ¬Tight A v q p.1 p.2 := by
        intro ht
        rcases h.2 _ _ ht with h₁ | h₁ | h₁ | h₁
        · exact hp'.1 (Finset.mem_insert_of_mem h₁)
        · exact hp'.2 (Finset.mem_image.mpr ⟨_, Finset.mem_insert_of_mem h₁, rfl⟩)
        · exact hp'.1 (Finset.mem_insert.mpr (Or.inl (Prod.ext h₁.1 h₁.2)))
        · exact hp'.2 (Finset.mem_image.mpr ⟨_, Finset.mem_insert_self _ _, Prod.ext h₁.1.symm h₁.2.symm⟩)
      have hr : len v ≤ ‖q p.2 - q p.1‖ :=
        (le_mul_of_one_le_left (len_pos hv).le hA).trans (not_lt.mp fun h => ht ⟨he,h⟩)
      have hn := Real.rpow_le_rpow_of_nonpos (len_pos hv) hr (neg_nonpos.mpr α_pos.le)
      rw [len_rpow hv] at hn
      simp only [w, newton, mul_neg, neg_le_neg_iff]
      have h₀ := mul_pos (hm p.1) (hm p.2)
      exact mul_le_mul (hQ _ _) hn (Real.rpow_nonneg (norm_nonneg _) _) hQ0
    have h₂ := Finset.card_nsmul_le_sum _ _ _ h₁
    refine le_trans ?_ h₂
    rw [nsmul_eq_mul, mul_neg, neg_le_neg_iff]
    have hc : ((S ∪ S.image Prod.swap)ᶜ.card : ℝ) ≤ (Fintype.card ι : ℝ)^2 := by
      have := Finset.card_le_univ (S ∪ S.image Prod.swap)ᶜ
      rw [Fintype.card_prod] at this
      have h' : ((S ∪ S.image Prod.swap)ᶜ.card : ℝ) ≤ ((Fintype.card ι * Fintype.card ι : ℕ) : ℝ) := by
        exact_mod_cast this
      refine h'.trans_eq ?_
      push_cast
      ring
    exact mul_le_mul_of_nonneg_right hc (mul_nonneg hQ0 (sq_nonneg v))
  have htot : ∑ a, ∑ b, m a * m b * newton (q b - q a) =
      ∑ p ∈ S ∪ S.image Prod.swap, w p + ∑ p ∈ (S ∪ S.image Prod.swap)ᶜ, w p := by
    rw [Finset.sum_add_sum_compl, Fintype.sum_prod_type]
  rw [NBody.potential, htot, hsum, Finset.sum_insert hni]
  simp only [w] at hrest ⊢
  linarith

end NBody

import Main.Increase

/-! Disjoint time budgets for a schedule. -/
noncomputable section
namespace SixSeven
open MeasureTheory Set NBody
open scoped ENNReal

variable {r n : ℕ} {V : Fin r → Visit n} {τ : ℝ}

theorem ordered_intervals (ho : ∀ i, left V i ≤ right V τ i)
    (hv : ∀ i, (V i).entry ≤ (V i).exit) :
    (∀ i, 0 ≤ (V i).entry ∧ (V i).exit ≤ τ) ∧
    (↑(Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
      fun i => Ioc (V i).entry (V i).exit := by
  have h₁ : ∀ i : Fin r, left V i.castSucc ≤ (V i).entry := by
    intro i
    simpa [right] using ho i.castSucc
  have h₂ : ∀ i : Fin r, left V i.succ = (V i).exit := by simp [left]
  have hm : Monotone (left V) := Fin.monotone_iff_le_succ.mpr fun i =>
    (h₁ i).trans ((hv i).trans (h₂ i).ge)
  have h₃ : left V (Fin.last r) ≤ τ := by simpa [right] using ho (Fin.last r)
  have h₄ (i j : Fin r) (h : i < j) :
      Disjoint (Ioc (V i).entry (V i).exit) (Ioc (V j).entry (V j).exit) := by
    have hij : i.succ ≤ j.castSucc := h
    exact Set.disjoint_left.mpr fun _ hi hj =>
      hj.1.not_ge (hi.2.trans ((h₂ i).ge.trans ((hm hij).trans (h₁ j))))
  constructor
  · intro i
    have h₀ : left V 0 = 0 := by simp [left]
    exact ⟨h₀.ge.trans ((hm (Fin.zero_le _)).trans (h₁ i)),
      (h₂ i).ge.trans ((hm (Fin.le_last _)).trans h₃)⟩
  · intro i _ j _ hij
    exact (lt_or_gt_of_ne hij).elim (h₄ i j) (fun h => (h₄ j i h).symm)

theorem budgets (ho : ∀ i, left V i ≤ right V τ i)
    (hv : ∀ i, (V i).entry ≤ (V i).exit) {δ : ℝ} {f : ℝ → ℝ≥0∞}
    (hf : (∫⁻ t in Icc 0 τ, f t) ≤ ENNReal.ofReal δ) :
    ∃ b : Fin r → ℝ, (∀ i, 0 ≤ b i) ∧ (∑ i, b i) ≤ max δ 0 ∧
      ∀ i, (∫⁻ t in Ioc (V i).entry (V i).exit, f t) ≤ ENNReal.ofReal (b i) := by
  obtain ⟨hr,hd⟩ := ordered_intervals ho hv
  let B := fun i => ∫⁻ t in Ioc (V i).entry (V i).exit, f t
  have hs : ∑ i, B i ≤ ENNReal.ofReal δ := by
    unfold B
    rw [← lintegral_biUnion_finset hd (fun _ _ => measurableSet_Ioc)]
    exact (lintegral_mono_set (iUnion₂_subset fun i _ =>
      Ioc_subset_Icc_self.trans (Icc_subset_Icc (hr i).1 (hr i).2))).trans hf
  have hfin (i) : B i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top
    ((Finset.single_le_sum (f := B) (fun _ _ => bot_le) (Finset.mem_univ i)).trans hs)
  refine ⟨fun i => (B i).toReal,fun _ => ENNReal.toReal_nonneg,?_,fun i =>
    (ENNReal.ofReal_toReal (hfin i)).ge⟩
  rw [← ENNReal.toReal_sum (fun i _ => hfin i)]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hs).trans_eq (by
    rw [ENNReal.toReal_ofReal'])

end SixSeven

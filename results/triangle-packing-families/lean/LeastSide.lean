import TrianglePacking.Layer

/-! The paper's least side, attained by compactness. -/
namespace TrianglePacking
noncomputable section

def L (n : ℕ) : ℝ := sInf {s : ℝ | 0 ≤ s ∧ Fits n s}

theorem Fits.L_le {n : ℕ} {s : ℝ} (h : Fits n s) (hs : 0 ≤ s) : L n ≤ s :=
  csInf_le ⟨0, fun _ hx => hx.1⟩ ⟨hs, h⟩

private abbrev Config (n : ℕ) := ℝ × (Fin n → ℝ × ℝ)

private def closedBox (n : ℕ) : Set (Config n) :=
  {p | (0 ≤ p.1 ∧ p.1 ≤ n) ∧
    (∀ i, 0 ≤ (p.2 i).2 ∧ (p.2 i).2 ≤ √3 * (p.2 i).1 ∧
      (p.2 i).2 ≤ √3 * (p.1 - (p.2 i).1)) ∧
    ∀ i j, i ≠ j → 1 ≤ ((p.2 i).1 - (p.2 j).1)^2 + ((p.2 i).2 - (p.2 j).2)^2}

private theorem closed_all {α ι : Type} [TopologicalSpace α] {P : α → ι → Prop}
    (hc : ∀ i, IsClosed {x | P x i}) : IsClosed {x | ∀ i, P x i} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter hc

private theorem compact_box (n : ℕ) : IsCompact (closedBox n) := by
  apply (isCompact_Icc (a := (0 : Config n)) (b := ((n, fun _ => (n, 2*(n : ℝ))) : Config n))
    ).of_isClosed_subset
  · unfold closedBox
    simp only [Set.ofPred_and]
    refine IsClosed.inter (IsClosed.inter (isClosed_le continuous_const continuous_fst)
      (isClosed_le continuous_fst continuous_const)) (IsClosed.inter ?_ ?_)
    · apply closed_all
      intro i
      simp only [Set.ofPred_and]
      exact IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
        (IsClosed.inter (isClosed_le (by fun_prop) (by fun_prop))
          (isClosed_le (by fun_prop) (by fun_prop)))
    · apply closed_all
      intro i
      apply closed_all
      intro j
      by_cases h : i = j
      · simp [h]
      · simp only [h, ne_eq, not_false_eq_true, true_implies]
        exact isClosed_le (by fun_prop) (by fun_prop)
  · rintro p ⟨⟨hp, hp'⟩, hw, -⟩
    have hr : 0 < √3 := by positivity
    have hr' : √3 ≤ (2 : ℝ) := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
    constructor
    · refine ⟨hp, fun i => ⟨?_, (hw i).1⟩⟩
      exact nonneg_of_mul_nonneg_right ((hw i).1.trans (hw i).2.1) hr
    · refine ⟨hp', fun i => ?_⟩
      have hx := nonneg_of_mul_nonneg_right ((hw i).1.trans (hw i).2.2) hr
      have hi : (p.2 i).1 ≤ n := by linarith
      exact ⟨hi, (hw i).2.1.trans ((mul_le_mul_of_nonneg_left hi hr.le).trans
        (mul_le_mul_of_nonneg_right hr' (by positivity)))⟩

private theorem box_nonempty (n : ℕ) : (closedBox n).Nonempty := by
  refine ⟨(n, fun i => (i.val, 0)), ⟨by simp, le_rfl⟩, ?_, ?_⟩
  · intro i
    have hi : (i.val : ℝ) ≤ n := by exact_mod_cast i.isLt.le
    exact ⟨le_rfl, by dsimp; positivity, mul_nonneg (by positivity) (sub_nonneg.mpr hi)⟩
  · intro i j hij
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    rcases lt_or_gt_of_ne hij with h | h
    · have : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (show i.val + 1 ≤ j.val from h)
      nlinarith
    · have : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val + 1 ≤ i.val from h)
      nlinarith

theorem least_side (n : ℕ) : 0 ≤ L n ∧ Fits n (L n) := by
  classical
  obtain ⟨p, hp, hm⟩ := (compact_box n).exists_isMinOn (box_nonempty n) continuous_fst.continuousOn
  obtain ⟨⟨hp0, hpn⟩, hw, hd⟩ := hp
  have hfit : Fits n p.1 := by
    refine ⟨Finset.univ.image p.2, ?_, ?_, ?_⟩
    · have inj : Function.Injective p.2 := by
        intro i j he
        by_contra h
        have := hd i j h
        rw [he] at this
        norm_num at this
      rw [Finset.card_image_of_injective _ inj]
      simp
    · intro a ha
      obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp ha
      exact hw i
    · intro a ha b hb hab
      obtain ⟨i,-,rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j,-,rfl⟩ := Finset.mem_image.mp hb
      exact hd i j (fun h => hab (congrArg _ h))
  have hleast : IsLeast {s : ℝ | 0 ≤ s ∧ Fits n s} p.1 := by
    refine ⟨⟨hp0,hfit⟩, ?_⟩
    rintro s ⟨hs, P, hP, hw', hd'⟩
    rcases le_total (n : ℝ) s with h | h
    · exact hpn.trans h
    let e := (Finset.equivFinOfCardEq hP).symm
    apply hm (a := (s, fun i => (e i).val))
    exact ⟨⟨hs,h⟩, fun i => hw' _ (e i).property,
      fun i j hij => hd' _ (e i).property _ (e j).property
        (fun he => hij (e.injective (Subtype.ext he)))⟩
  rw [L, hleast.csInf_eq]
  exact hleast.1

end
end TrianglePacking

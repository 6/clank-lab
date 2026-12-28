import TrianglePacking.Main
/-! Propositions 8 and 9 of the paper as printed. Theorem 2 doesn't need them in this form. -/
namespace TrianglePacking

/-- Proposition 8, first half: the excess depends only on `p`. The second half is `Pattern.excess`. -/
theorem Pattern.excess_unique {p q q' : ℕ} {s t : ℝ} {u w e u' w' e' : ℕ → ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : Pattern p q s u w e) (h' : Pattern p q' t u' w' e') : s = t := by
  have a := h.closes hs
  have b := h'.closes ht
  rcases le_total s t with hh | hh
  · have := z_mono_excess hs hh p; linarith
  · have := z_mono_excess ht hh p; linarith

/-- Proposition 9, which the paper states for `k ≥ 3`: the pattern with the depressed cage has excess
greater than `2/√3 - 1`. -/
theorem CagePattern.excess {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 0 ≤ s)
    {A3 A5 A6 A7 A8 A10 : ℝ × ℝ} {a4 a9 a11 : ℝ} {u w e : ℕ → ℝ}
    (p : CagePattern k s A3 A5 A6 A7 A8 A10 a4 a9 a11 u w e) : 2 / √3 - 1 < s := by
  by_contra hh
  push Not at hh
  have h3 : √3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  have h3' : 0 < √3 := by positivity
  have h4 : (1 + s) * √3 ≤ 2 := by rw [← le_div_iff₀ h3']; linarith
  have hsq : ((1 + s) * √3) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
  rw [mul_pow, h3] at hsq
  have hY : Y s ≤ 1 := by unfold Y; linarith
  have need := p.need hk hs (by nlinarith)
  have h6 := z_le_fix hs hY (k - 2)
  have := Real.sqrt_nonneg (1 - Y s)
  linarith

/-- Proposition 8 in full: the excess is greater than `2/√3 - 1`, and it depends only on `p`. -/
theorem Pattern.prop {p q : ℕ} (hp : 1 ≤ p) {s : ℝ} {u w e : ℕ → ℝ} (hs : 0 ≤ s) (h : Pattern p q s u w e) :
    2 / √3 - 1 < s ∧ ∀ (q' : ℕ) (t : ℝ) (u' w' e' : ℕ → ℝ), 0 ≤ t → Pattern p q' t u' w' e' → t = s := by
  have _ := hp -- not needed: the paper states the proposition for `p ≥ 1` only
  exact ⟨h.excess hs, fun _ _ _ _ _ ht h' => h'.excess_unique ht hs h⟩

/-- Lemma 10 in full. That `z s 0, …, z s p` exist means `z s i ^ 2 + Y s ≤ 4` for `i < p`, since `Y s` is the `y²` of the paper. -/
theorem z_lemma {p : ℕ} {s : ℝ} (hs : 0 ≤ s) (hz : ∀ i < p, z s i ^ 2 + Y s ≤ 4) :
    (∀ i < p, z s i ≤ z s (i + 1)) ∧
      ∀ s' : ℝ, 0 ≤ s' → s' ≤ s → (∀ i < p, z s' i ^ 2 + Y s' ≤ 4) ∧ ∀ i ≤ p, z s' i ≤ z s i := by
  refine ⟨fun i hi => le_step (Y_pos hs) (z_nonneg hs i) (hz i hi), fun s' h0 h1 => ⟨fun i hi => ?_, fun i _ => z_mono_excess h0 h1 i⟩⟩
  have h2 := pow_le_pow_left₀ (z_nonneg h0 i) (z_mono_excess h0 h1 i) 2
  linarith [hz i hi, Y_mono h0 h1]

#print axioms fits_of_layer
#print axioms Pattern.prop
#print axioms z_lemma
#print axioms Pattern.excess_unique
#print axioms CagePattern.excess

end TrianglePacking

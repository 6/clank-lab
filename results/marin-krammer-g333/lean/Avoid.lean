import BMR
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Topology.MetricSpace.Thickening

/- Fill the missing coordinate hyperplanes on fundamental groups. -/
namespace Marin.Paths

open Polynomial
open scoped unitInterval Polynomial
noncomputable section

private lemma polynomial_close (f : C(I, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ p : ℝ[X], p.eval 0 = f 0 ∧ p.eval 1 = f 1 ∧
      ∀ t : I, |p.eval t.val - f t| < ε := by
  have hthird : 0 < ε / 3 := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap 0 1 f (ε / 3) hthird
  have hp' := (ContinuousMap.norm_lt_iff _ hthird).mp hp
  have close (t : I) : |p.eval t.val - f t| < ε / 3 := hp' t
  let a := f 0 - p.eval 0
  let b := f 1 - p.eval 1
  have ha : |a| < ε / 3 := by
    simpa only [a, abs_sub_comm] using close 0
  have hb : |b| < ε / 3 := by
    simpa only [b, abs_sub_comm] using close 1
  refine ⟨p + (1 - Polynomial.X) * Polynomial.C a + Polynomial.X * Polynomial.C b, ?_, ?_, ?_⟩
  · simp [a]
  · simp [b]
  · intro t
    have ht : 0 ≤ t.val ∧ t.val ≤ 1 := t.property
    simp only [eval_add, eval_mul, eval_sub, eval_one, eval_X, eval_C]
    have h₁ : |(1 - t.val) * a| ≤ |a| := by
      rw [abs_mul, abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t.val)]
      exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [ht.1])
    have h₂ : |t.val * b| ≤ |b| := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
    calc
      _ = |(p.eval t.val - f t) + (1 - t.val) * a + t.val * b| := by
        congr 1
        ring
      _ ≤ |p.eval t.val - f t| + |(1 - t.val) * a| + |t.val * b| :=
        (abs_add_le _ _).trans (add_le_add_right (abs_add_le _ _) _)
      _ < ε := by linarith [close t]

private def bump (x : ℝ) : ℝ := x * (1 - x)

private lemma bump_bound (t : I) : |bump t.val| ≤ 1 := by
  have ht : 0 ≤ t.val ∧ t.val ≤ 1 := t.property
  rw [bump, abs_mul, abs_of_nonneg ht.1, abs_of_nonneg (by linarith [ht.2] : 0 ≤ 1 - t.val)]
  exact (mul_le_of_le_one_left (by linarith [ht.2] : 0 ≤ 1 - t.val) ht.2).trans
    (by linarith [ht.1])

private lemma bump_ne_zero {t : I} (h₀ : t ≠ 0) (h₁ : t ≠ 1) : bump t.val ≠ 0 := by
  unfold bump
  exact mul_ne_zero (fun h => h₀ (Subtype.ext h))
    (fun h => h₁ (Subtype.ext (sub_eq_zero.mp h).symm))

/-- Approximate the two real coordinates by polynomials with their endpoint
values fixed. A small real perturbation makes the real polynomial nonzero.
A small imaginary perturbation then avoids its finitely many interior roots. -/
private lemma complex_close (f : C(I, ℂ)) {ε : ℝ} (hε : 0 < ε)
    (h₀ : f 0 ≠ 0) (h₁ : f 1 ≠ 0) :
    ∃ g : C(I, ℂ), g 0 = f 0 ∧ g 1 = f 1 ∧
      (∀ t, g t ≠ 0) ∧ ∀ t, dist (g t) (f t) < ε := by
  let δ := ε / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  let re : C(I, ℝ) := ⟨fun t => (f t).re, by fun_prop⟩
  let im : C(I, ℝ) := ⟨fun t => (f t).im, by fun_prop⟩
  obtain ⟨p, hp₀, hp₁, hp⟩ := polynomial_close re hδ
  obtain ⟨q, hq₀, hq₁, hq⟩ := polynomial_close im hδ
  have many : (Set.Ioo (-δ) δ).Infinite := Set.Ioo_infinite (by linarith)
  let m : ℝ := 1 / 2
  obtain ⟨a, ha, haf⟩ :=
    many.exists_not_mem_finite (Set.finite_singleton (-p.eval m / bump m))
  let P : ℝ[X] := p + Polynomial.C a * (Polynomial.X * (1 - Polynomial.X))
  have evalP (x : ℝ) : P.eval x = p.eval x + a * bump x := by simp [P, bump]
  have hP : P ≠ 0 := by
    intro e
    have h : P.eval m = 0 := by simp [e]
    rw [evalP] at h
    apply haf
    exact Set.mem_singleton_iff.mpr ((eq_div_iff (by norm_num [m, bump])).mpr (by linarith))
  let bad : Set ℝ := (fun x => -q.eval x / bump x) '' {x | P.IsRoot x}
  have hbfin : bad.Finite := (finite_setOf_isRoot hP).image _
  obtain ⟨b, hb, hbf⟩ := many.exists_not_mem_finite hbfin
  let g : C(I, ℂ) := ⟨fun t => ⟨P.eval t.val, q.eval t.val + b * bump t.val⟩, by
    change Continuous (Complex.equivRealProdCLM.symm ∘
      fun t : I => (P.eval t.val, q.eval t.val + b * bump t.val))
    apply Complex.equivRealProdCLM.symm.continuous.comp
    exact (P.continuous.comp continuous_subtype_val).prodMk (by unfold bump; fun_prop)⟩
  have g₀ : g 0 = f 0 := by
    apply Complex.ext <;> simp [g, evalP, bump, hp₀, hq₀, re, im]
  have g₁ : g 1 = f 1 := by
    apply Complex.ext <;> simp [g, evalP, bump, hp₁, hq₁, re, im]
  refine ⟨g, g₀, g₁, ?_, ?_⟩
  · intro t
    by_cases ht₀ : t = 0
    · simpa [ht₀, g₀] using h₀
    by_cases ht₁ : t = 1
    · simpa [ht₁, g₁] using h₁
    intro e
    apply hbf
    refine ⟨t.val, ?_, ?_⟩
    · exact congrArg Complex.re e
    · symm
      apply (eq_div_iff (bump_ne_zero ht₀ ht₁)).mpr
      have e' : q.eval t.val + b * bump t.val = 0 := congrArg Complex.im e
      linarith
  · intro t
    have hpert (c : ℝ) (hc : c ∈ Set.Ioo (-δ) δ) : |c * bump t.val| < δ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (bump_bound t)).trans_lt (abs_lt.mpr hc)
    have hre : |(g t - f t).re| < 2 * δ := by
      change |P.eval t.val - re t| < _
      rw [evalP, add_sub_right_comm]
      linarith [abs_add_le (p.eval t.val - re t) (a * bump t.val), hp t, hpert a ha]
    have him : |(g t - f t).im| < 2 * δ := by
      change |q.eval t.val + b * bump t.val - im t| < _
      rw [add_sub_right_comm]
      linarith [abs_add_le (q.eval t.val - im t) (b * bump t.val), hq t, hpert b hb]
    rw [dist_eq_norm]
    have hn := Complex.norm_le_abs_re_add_abs_im (g t - f t)
    simp only [Complex.sub_re, Complex.sub_im] at hn
    dsimp [δ] at hre him
    linarith

private lemma moved_nonzero (r : Root) (w : DeckWord) (x : X)
    (h : NonzeroCoords x.val) : NonzeroCoords (move r w x).val := by
  induction w with
  | nil => exact h
  | cons i w ih =>
    change NonzeroCoords (actV r i (move r w x).val)
    rcases ih with ⟨h₁, h₂, h₃⟩
    induction i using Fin.cases with
    | zero => exact ⟨h₁, h₃, h₂⟩
    | succ j =>
      exact ⟨mul_ne_zero (inv_ne_zero (phase_ne r j)) h₂, mul_ne_zero (phase_ne r j) h₁, h₃⟩

private lemma regular_open : IsOpen {x : V | Regular x} := by
  exact (isOpen_ne_fun (by fun_prop) (by fun_prop)).inter
    ((isOpen_ne_fun (by fun_prop) (by fun_prop)).inter
      (isOpen_ne_fun (by fun_prop) (by fun_prop)))

/-- A lift with nonzero endpoints can be moved into the sharp complement
by a homotopy in the filled complement that fixes both endpoints. -/
private lemma approximate_lift (p : C(I, X))
    (h₀ : NonzeroCoords (p 0).val) (h₁ : NonzeroCoords (p 1).val) :
    ∃ (q : C(I, Sharp)) (H : C(I × I, X)),
      (q 0).val = p 0 ∧ (q 1).val = p 1 ∧
      (∀ t, H (0, t) = (q t).val) ∧ (∀ t, H (1, t) = p t) ∧
      (∀ s, H (s, 0) = p 0) ∧ (∀ s, H (s, 1) = p 1) := by
  let f : C(I, V) := ⟨fun t => (p t).val, continuous_subtype_val.comp p.continuous⟩
  have hs : Set.range f ⊆ {x : V | Regular x} := by
    rintro _ ⟨t, rfl⟩
    exact (p t).property
  obtain ⟨ε, hε, hball⟩ := (isCompact_range f.continuous).exists_thickening_subset_open
    regular_open hs
  let f₁ : C(I, ℂ) := ⟨fun t => (f t).1, by fun_prop⟩
  let f₂ : C(I, ℂ) := ⟨fun t => (f t).2.1, by fun_prop⟩
  let f₃ : C(I, ℂ) := ⟨fun t => (f t).2.2, by fun_prop⟩
  obtain ⟨g₁, h₁₀, h₁₁, n₁, c₁⟩ := complex_close f₁ hε h₀.1 h₁.1
  obtain ⟨g₂, h₂₀, h₂₁, n₂, c₂⟩ := complex_close f₂ hε h₀.2.1 h₁.2.1
  obtain ⟨g₃, h₃₀, h₃₁, n₃, c₃⟩ := complex_close f₃ hε h₀.2.2 h₁.2.2
  let g : C(I, V) := ⟨fun t => (g₁ t, g₂ t, g₃ t), by fun_prop⟩
  have g₀ : g 0 = f 0 := Prod.ext h₁₀ (Prod.ext h₂₀ h₃₀)
  have g₁' : g 1 = f 1 := Prod.ext h₁₁ (Prod.ext h₂₁ h₃₁)
  have near (t : I) : dist (g t) (f t) < ε := by
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
    exact ⟨c₁ t, c₂ t, c₃ t⟩
  have reg (t : I) (v : V) (hv : dist v (f t) < ε) : Regular v :=
    hball (Metric.mem_thickening_iff.mpr ⟨f t, Set.mem_range_self t, hv⟩)
  let q : C(I, Sharp) := ⟨fun t => ⟨⟨g t, reg t _ (near t)⟩, n₁ t, n₂ t, n₃ t⟩,
    (g.continuous.subtype_mk _).subtype_mk _⟩
  let straight (u : I × I) : V := f u.2 + (1 - u.1.val) • (g u.2 - f u.2)
  have straight_near (u : I × I) : dist (straight u) (f u.2) < ε := by
    have h : 0 ≤ 1 - u.1.val := sub_nonneg.mpr u.1.property.2
    dsimp only [straight]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg h]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [u.1.property.1])).trans_lt
      (by simpa only [dist_eq_norm] using near u.2)
  let H : C(I × I, X) := ⟨fun u => ⟨straight u, reg u.2 _ (straight_near u)⟩,
    Continuous.subtype_mk (by unfold straight; fun_prop) _⟩
  refine ⟨q, H, Subtype.ext g₀, Subtype.ext g₁', ?_, ?_, ?_, ?_⟩
  · intro t
    apply Subtype.ext
    change straight (0, t) = g t
    simp [straight]
  · intro t
    apply Subtype.ext
    change straight (1, t) = f t
    simp [straight]
  · intro s
    apply Subtype.ext
    change straight (s, 0) = f 0
    simp [straight, g₀]
  · intro s
    apply Subtype.ext
    change straight (s, 1) = f 1
    simp [straight, g₁']

attribute [local instance] Path.Homotopic.setoid

/-- Every based loop in the filled quotient has a representative in the sharp quotient. -/
theorem fill_surjective : Function.Surjective (induced (fill cubic) sharpBase) := by
  intro a
  obtain ⟨γ, hγ⟩ := Quotient.exists_rep (show Path.Homotopic.Quotient _ _ from a.hom)
  let x := sharpAt 0
  obtain ⟨p, hp, hx⟩ :=
    (covering cubic).exists_path_lifts γ.toContinuousMap x.val γ.source
  have pproj (t : I) : proj cubic (p t) = γ t := congrFun hp t
  have p₁ : proj cubic (p 1) = proj cubic x.val := (pproj 1).trans γ.target
  have nz₀ : NonzeroCoords (p 0).val := by rw [hx]; exact x.property
  have nz₁ : NonzeroCoords (p 1).val := by
    obtain ⟨w, hw⟩ := (fiber cubic x.val (p 1)).mp p₁.symm
    rw [← hw]
    exact moved_nonzero cubic w x.val x.property
  obtain ⟨q, H, q₀, q₁, H₀, H₁, Hstart, Hend⟩ := approximate_lift p nz₀ nz₁
  let β : Path sharpBase sharpBase :=
    ⟨(project cubic).comp q, congrArg (project cubic) (Subtype.ext (q₀.trans hx)),
      Quotient.sound ((congrArg (proj cubic) q₁).trans p₁)⟩
  have hom : (β.map (fill cubic).continuous).Homotopic γ := by
    refine ⟨{ toContinuousMap := (proj cubic).comp H
              map_zero_left := fun t => congrArg (proj cubic) (H₀ t)
              map_one_left := fun t => (congrArg (proj cubic) (H₁ t)).trans (pproj t)
              prop' := ?_ }⟩
    intro s t ht
    change proj cubic (H (s, t)) = proj cubic ((q t).val)
    rcases ht with ht | ht
    · rw [show t = 0 from ht, Hstart, q₀]
    · rw [show t = 1 from ht, Hend, q₁]
  refine ⟨FundamentalGroup.fromPath (X := TopCat.of (Z cubic)) ⟦β⟧, ?_⟩
  apply CategoryTheory.Aut.ext
  exact (Quotient.sound hom).trans hγ

#print axioms fill_surjective

end
end Marin.Paths

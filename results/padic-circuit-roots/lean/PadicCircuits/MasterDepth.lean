import PadicCircuits.CenterProduct

/-! The occupied depths of the actual master equation on one marked trace. -/

noncomputable section
open scoped Classical

namespace LocalFewnomial

open Gauss Polynomial

variable {p m : ℕ} [Fact p.Prime]

def rationalCenters (A : Fin m → ℚ_[p]) : Finset (PadicAlgCl p) :=
  Finset.univ.image fun i => (A i : PadicAlgCl p)

def circuitMarks (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) : Finset (PadicAlgCl p) :=
  rationalCenters A ∪ (closureRoots (criticalNumerator A e)).toFinset

theorem mem_rationalCenters (A : Fin m → ℚ_[p]) (i : Fin m) : (A i : PadicAlgCl p) ∈ rationalCenters A :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

theorem padicClosure_dist (x y : ℚ_[p]) :
    dist (x : PadicAlgCl p) (y : PadicAlgCl p) = ‖x - y‖ := by
  rw [dist_eq_norm, ← map_sub, PadicAlgCl.norm_extends]

theorem criticalDenominator_roots_in_centers (A : Fin m → ℚ_[p]) :
    ∀ z ∈ closureRoots (criticalDenominator A), z ∈ rationalCenters A := by
  let f := algebraMap ℚ_[p] (PadicAlgCl p)
  intro z hz
  have he := (mem_roots ((Polynomial.map_ne_zero_iff f.injective).mpr (criticalDenominator_ne_zero A))).mp hz
  simp only [IsRoot, criticalDenominator, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
    eval_prod, eval_sub, eval_X, eval_C] at he
  obtain ⟨i, _, hi⟩ := Finset.prod_eq_zero_iff.mp he
  exact (sub_eq_zero.mp hi) ▸ mem_rationalCenters A i

theorem circuitMarks_card (A : Fin m → ℚ_[p]) (e : Fin m → ℤ) (hm : 0 < m) :
    (centerTraces (circuitMarks A e) (rationalCenters A)).card + 2 ≤ 3 * m ∧
      (closureRoots (criticalNumerator A e)).card + 1 ≤ m := by
  have hA : (rationalCenters A).Nonempty := ⟨_, mem_rationalCenters A ⟨0, hm⟩⟩
  have hc : (rationalCenters A).card ≤ m := by
    simpa [rationalCenters] using
      (Finset.card_image_le (s := (Finset.univ : Finset (Fin m))) (f := fun i => (A i : PadicAlgCl p)))
  have h := centerTraces_with_roots_card (rationalCenters A) hA (criticalNumerator A e)
  have hd := criticalNumerator_natDegree_le A e
  have hr := card_roots' ((criticalNumerator A e).map (algebraMap ℚ_[p] (PadicAlgCl p)))
  rw [natDegree_map_eq_of_injective (algebraMap ℚ_[p] (PadicAlgCl p)).injective] at hr
  change (closureRoots (criticalNumerator A e)).card ≤ _ at hr
  change (centerTraces (circuitMarks A e) (rationalCenters A)).card + 1 ≤ _ at h
  omega

/-- At most one exceptional center radius and the proved ordinary-depth bound occur on each
trace, for roots of the original signed master equation. -/
theorem master_depths_at_trace (hp : 2 < p) (A : Fin m → ℚ_[p]) (e : Fin m → ℤ)
    (hA : Function.Injective A) (hm : 0 < m) (he : ∀ i, e i ≠ 0) (a c : ℚ_[p])
    (T : Finset (PadicAlgCl p)) (D : Finset ℤ)
    (hroots : ∀ t ∈ D, ∃ w : ℚ_[p], w ≠ 0 ∧ w.valuation = t ∧
      ballTrace (circuitMarks A e) (a : PadicAlgCl p) ‖w‖ = T ∧ c * ∏ i, (a + w - A i) ^ e i = 1) :
    D.card ≤ 2 * (Nat.log p (2 * m) + 1) + 3 := by
  let U := circuitMarks A e
  let r (t : ℤ) := (p : ℝ) ^ (-t)
  let E (t : ℤ) := ∃ i, ‖A i - a‖ = r t
  let V := D.filter fun t => ¬E t
  have hv {w : ℚ_[p]} (hw : w ≠ 0) {t : ℤ} (ht : w.valuation = t) : ‖w‖ = r t := by
    rw [Padic.norm_eq_zpow_neg_valuation hw, ht]
  have hTr (t : ℤ) (ht : t ∈ D) : ballTrace U (a : PadicAlgCl p) (r t) = T := by
    obtain ⟨w, hw, hwt, hT, _⟩ := hroots t ht
    rwa [← hv hw hwt]
  have hinU : rationalCenters A ⊆ U := Finset.subset_union_left
  have hExc (t : ℤ) (ht : E t) : ∃ x ∈ rationalCenters A, dist x (a : PadicAlgCl p) = r t := by
    obtain ⟨i, hi⟩ := ht
    exact ⟨_, mem_rationalCenters A i, (padicClosure_dist (A i) a).trans hi⟩
  have hE : (D.filter E).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro t ht u hu
    obtain ⟨htD, hte⟩ := Finset.mem_filter.mp ht
    obtain ⟨huD, hue⟩ := Finset.mem_filter.mp hu
    have h := exceptional_radius_unique U (rationalCenters A) hinU (a : PadicAlgCl p) (r t) (r u)
      ((hTr t htD).trans (hTr u huD).symm) (hExc t hte) (hExc u hue)
    have hprime : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
    exact neg_inj.mp ((zpow_right_inj₀ (zero_lt_one.trans hprime) hprime.ne').mp h)
  have hV : V.card ≤ 2 * (Nat.log p (2 * m) + 1) + 2 := by
    by_cases hne : V.Nonempty
    swap
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
    obtain ⟨t₀, ht₀⟩ := hne
    let s := Finset.univ.filter (fun i => (A i : PadicAlgCl p) ∈ T)
    have hI (t : ℤ) (ht : t ∈ V) (i : Fin m) : i ∈ s ↔ ‖A i - a‖ ≤ r t := by
      have hi := hinU (mem_rationalCenters A i)
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and,
        ← hTr t (Finset.mem_filter.mp ht).1, mem_ballTrace, hi, padicClosure_dist]
    have hIO (t : ℤ) (ht : t ∈ V) :
        (∀ i ∈ s, ‖A i - a‖ < r t) ∧ (∀ i ∉ s, r t < ‖A i - a‖) := by
      refine ⟨fun i hi => lt_of_le_of_ne ((hI t ht i).mp hi) (fun h =>
        (Finset.mem_filter.mp ht).2 ⟨i, h⟩), fun i hi => lt_of_not_ge (fun h => hi ((hI t ht i).mpr h))⟩
    obtain ⟨w₀, hw₀, hv₀, hT₀, hr₀⟩ := hroots t₀ (Finset.mem_filter.mp ht₀).1
    have hi₀ := hIO t₀ ht₀
    rw [← hv hw₀ hv₀] at hi₀
    have hshift (i : Fin m) (hi : i ∉ s) : A i - a ≠ 0 :=
      norm_pos_iff.mp ((norm_nonneg _).trans_lt (hi₀.2 i hi))
    by_cases hflat : ∑ i ∈ s, e i = 0
    · let v := normalizedAnnularVariables A a s
      have hsome : ∃ i, e i ≠ 0 := ⟨⟨0, hm⟩, he _⟩
      have hshiftA : Function.Injective (fun i => A i - a) := fun _ _ h => hA (sub_left_inj.mp h)
      apply segment_depth_card_of_trace hp v (fun k => e k.2)
        (normalizedMoments_nonempty A e a s hA hm he hflat hshift)
        (c * outsideFactor A e a s) V (criticalNumerator A e) (criticalDenominator A) a
        (criticalNumerator_translate A e a ▸ criticalNumerator_ne_zero _ e hshiftA hsome)
        (criticalDenominator_translate A a ▸ criticalDenominator_ne_zero _)
        (by simpa only [mul_div_assoc] using annularLogDerivative_eq_translated_criticalNumerator_div A e a s hflat hshift)
        U (fun z hz => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hz))
        (fun z hz => hinU (criticalDenominator_roots_in_centers A z hz)) w₀ hw₀
      · intro w hw ht
        rw [hv hw rfl, hTr _ (Finset.mem_filter.mp ht).1, hT₀]
      · intro t ht
        obtain ⟨w, hw, hvw, _, hr⟩ := hroots t (Finset.mem_filter.mp ht).1
        have hi := hIO t ht
        rw [← hv hw hvw] at hi
        rw [center_product_factor A e a w c s hw hshift, hflat, zpow_zero, mul_one] at hr
        exact ⟨w, hw, hvw, normalizedIncrements_small _ _ _ _ hi.1 hi.2, hr⟩
    · have hcard : V.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro t ht u hu
        obtain ⟨w, hw, hvw, _, hrw⟩ := hroots t (Finset.mem_filter.mp ht).1
        obtain ⟨z, hz, hvz, _, hrz⟩ := hroots u (Finset.mem_filter.mp hu).1
        have hi := hIO t ht
        have hj := hIO u hu
        rw [← hv hw hvw] at hi
        rw [← hv hz hvz] at hj
        exact hvw.symm.trans ((ordinary_valuation_eq_of_nonflat A e a c s hflat w z hw hz
          hi.1 hi.2 hj.1 hj.2 hrw hrz).trans hvz)
      omega
  have htotal := Finset.card_filter_add_card_filter_not (s := D) (p := E)
  change (D.filter E).card + V.card = D.card at htotal
  omega

end LocalFewnomial

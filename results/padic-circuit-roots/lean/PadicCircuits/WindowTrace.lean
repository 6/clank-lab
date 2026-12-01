import PadicCircuits.WindowSegment
import PadicCircuits.MasterDepth

/-! The window count on one marked trace.

The ordinary depths of one trace class span an integral run `[lo, hi]` on which
the trace, the center split and the root flags are all constant, because the
trace of a closed disk is monotone in its radius. The run's interior roots then
fall under `derivative_run_depth_card`. -/

noncomputable section
open scoped Classical

namespace LocalFewnomial

open Gauss Polynomial

variable {p m : ℕ} [Fact p.Prime]

theorem ballTrace_mono {K : Type*} [MetricSpace K] (U : Finset K) (a : K) {r r' : ℝ}
    (h : r ≤ r') : ballTrace U a r ⊆ ballTrace U a r' := by
  intro x hx
  rw [mem_ballTrace] at hx ⊢
  exact ⟨hx.1, hx.2.trans h⟩

/-- A run of integral depths with constant root flags: interior root depths number at most
`2 * chainCount p (log_p (2m)) 1 + 2`. -/
theorem segment_run_card_of_root_flags (hp : 2 < p)
    (v : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ) (hne : (activeMoments v e).Nonempty)
    (C : ℚ_[p]) (lo hi : ℤ) (s : Finset ℤ) (P Q : ℚ_[p][X]) (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hD : annularLogDerivative v e =
      RatFunc.X * algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) P / algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) Q)
    (w₀ : ℚ_[p]) (hw₀ : w₀ ≠ 0)
    (hstable : ∀ w : ℚ_[p], w ≠ 0 → lo ≤ w.valuation → w.valuation ≤ hi →
      (∀ a ∈ closureRoots P, ‖a‖₊ ≤ ‖w‖₊ ↔ ‖a‖₊ ≤ ‖w₀‖₊) ∧
      (∀ a ∈ closureRoots Q, ‖a‖₊ ≤ ‖w‖₊ ↔ ‖a‖₊ ≤ ‖w₀‖₊))
    (hsmall : ∀ w : ℚ_[p], w ≠ 0 → lo ≤ w.valuation → w.valuation ≤ hi →
      ∀ i, ‖annularIncrements v w i‖ ≤ ‖(p : ℚ_[p])‖)
    (hs : ∀ t ∈ s, lo < t ∧ t < hi)
    (hroots : ∀ t ∈ s, ∃ w : ℚ_[p], w ≠ 0 ∧ w.valuation = t ∧
      C * (∏ i, (1 + annularIncrements v w i) ^ e i) = 1) :
    s.card ≤ 2 * Window.chainCount p (Nat.log p (2 * m)) 1 + 2 := by
  obtain ⟨q, c, h⟩ := ratVal_affine_on_piece P Q hP hQ w₀ hw₀
  apply derivative_run_depth_card hp v e hne C lo hi q c hsmall _ s hs hroots
  intro w hw hlo hhi
  obtain ⟨h₁, h₂⟩ := hstable w hw hlo hhi
  simpa only [hD] using h w hw h₁ h₂

/-- The same run count with the root flags read off one marked trace. -/
theorem segment_run_card_of_trace (hp : 2 < p)
    (v : Bool × Fin m → ℚ_[p]) (e : Bool × Fin m → ℤ) (hne : (activeMoments v e).Nonempty)
    (C₀ : ℚ_[p]) (lo hi : ℤ) (s : Finset ℤ) (P Q : ℚ_[p][X]) (a : ℚ_[p])
    (hP : P.comp (X + C a) ≠ 0) (hQ : Q.comp (X + C a) ≠ 0)
    (hD : annularLogDerivative v e =
      RatFunc.X * algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (P.comp (X + C a)) /
        algebraMap ℚ_[p][X] (RatFunc ℚ_[p]) (Q.comp (X + C a)))
    (U : Finset (PadicAlgCl p)) (hnum : ∀ z ∈ closureRoots P, z ∈ U)
    (hden : ∀ z ∈ closureRoots Q, z ∈ U) (w₀ : ℚ_[p]) (hw₀ : w₀ ≠ 0)
    (htrace : ∀ w : ℚ_[p], w ≠ 0 → lo ≤ w.valuation → w.valuation ≤ hi →
      ballTrace U (a : PadicAlgCl p) ‖w‖ = ballTrace U (a : PadicAlgCl p) ‖w₀‖)
    (hsmall : ∀ w : ℚ_[p], w ≠ 0 → lo ≤ w.valuation → w.valuation ≤ hi →
      ∀ i, ‖annularIncrements v w i‖ ≤ ‖(p : ℚ_[p])‖)
    (hs : ∀ t ∈ s, lo < t ∧ t < hi)
    (hroots : ∀ t ∈ s, ∃ w : ℚ_[p], w ≠ 0 ∧ w.valuation = t ∧
      C₀ * (∏ i, (1 + annularIncrements v w i) ^ e i) = 1) :
    s.card ≤ 2 * Window.chainCount p (Nat.log p (2 * m)) 1 + 2 := by
  apply segment_run_card_of_root_flags hp v e hne C₀ lo hi s _ _ hP hQ hD w₀ hw₀ _ hsmall hs hroots
  intro w hw hlo hhi
  exact ⟨root_flags_of_trace U P hnum a w w₀ (htrace w hw hlo hhi),
    root_flags_of_trace U Q hden a w w₀ (htrace w hw hlo hhi)⟩

/-- On each trace, at most one exceptional center radius and
`2 * chainCount p (log_p (2m)) 1 + 4` ordinary depths occur, for roots of the
original signed master equation. -/
theorem master_depths_at_trace_window (hp : 2 < p) (A : Fin m → ℚ_[p]) (e : Fin m → ℤ)
    (hA : Function.Injective A) (hm : 0 < m) (he : ∀ i, e i ≠ 0) (a c : ℚ_[p])
    (T : Finset (PadicAlgCl p)) (D : Finset ℤ)
    (hroots : ∀ t ∈ D, ∃ w : ℚ_[p], w ≠ 0 ∧ w.valuation = t ∧
      ballTrace (circuitMarks A e) (a : PadicAlgCl p) ‖w‖ = T ∧ c * ∏ i, (a + w - A i) ^ e i = 1) :
    D.card ≤ 2 * Window.chainCount p (Nat.log p (2 * m)) 1 + 5 := by
  let U := circuitMarks A e
  let r (t : ℤ) := (p : ℝ) ^ (-t)
  let E (t : ℤ) := ∃ i, ‖A i - a‖ = r t
  let V := D.filter fun t => ¬E t
  have hprime : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hr_anti {t u : ℤ} (h : t ≤ u) : r u ≤ r t :=
    zpow_le_zpow_right₀ hprime.le (neg_le_neg h)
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
    exact neg_inj.mp ((zpow_right_inj₀ (zero_lt_one.trans hprime) hprime.ne').mp h)
  have hV : V.card ≤ 2 * Window.chainCount p (Nat.log p (2 * m)) 1 + 4 := by
    by_cases hne : V.Nonempty
    swap
    · simp [Finset.not_nonempty_iff_eq_empty.mp hne]
    let lo := V.min' hne
    let hi := V.max' hne
    have hloV : lo ∈ V := V.min'_mem hne
    have hhiV : hi ∈ V := V.max'_mem hne
    have hloD := (Finset.mem_filter.mp hloV).1
    have hhiD := (Finset.mem_filter.mp hhiV).1
    -- the trace is constant on the whole run, by monotonicity in the radius
    have hTrun (t : ℤ) (h₁ : lo ≤ t) (h₂ : t ≤ hi) : ballTrace U (a : PadicAlgCl p) (r t) = T := by
      apply Finset.Subset.antisymm
      · exact (hTr lo hloD) ▸ ballTrace_mono U _ (hr_anti h₁)
      · exact (hTr hi hhiD) ▸ ballTrace_mono U _ (hr_anti h₂)
    let s := Finset.univ.filter (fun i => (A i : PadicAlgCl p) ∈ T)
    have hI (t : ℤ) (ht : t ∈ D) (i : Fin m) : i ∈ s ↔ ‖A i - a‖ ≤ r t := by
      have hi := hinU (mem_rationalCenters A i)
      simp only [s, Finset.mem_filter, Finset.mem_univ, true_and,
        ← hTr t ht, mem_ballTrace, hi, padicClosure_dist]
    have hIO (t : ℤ) (ht : t ∈ V) :
        (∀ i ∈ s, ‖A i - a‖ < r t) ∧ (∀ i ∉ s, r t < ‖A i - a‖) := by
      have htD := (Finset.mem_filter.mp ht).1
      refine ⟨fun i hi => lt_of_le_of_ne ((hI t htD i).mp hi) (fun h =>
        (Finset.mem_filter.mp ht).2 ⟨i, h⟩), fun i hi => lt_of_not_ge (fun h => hi ((hI t htD i).mpr h))⟩
    -- the center split is constant on the whole run: inside at `hi`, outside at `lo`
    have hIOrun (t : ℤ) (h₁ : lo ≤ t) (h₂ : t ≤ hi) :
        (∀ i ∈ s, ‖A i - a‖ < r t) ∧ (∀ i ∉ s, r t < ‖A i - a‖) :=
      ⟨fun i hi' => ((hIO hi hhiV).1 i hi').trans_le (hr_anti h₂),
        fun i hi' => (hr_anti h₁).trans_lt ((hIO lo hloV).2 i hi')⟩
    obtain ⟨w₀, hw₀, hv₀, hT₀, hr₀⟩ := hroots lo hloD
    have hi₀ := hIO lo hloV
    rw [← hv hw₀ hv₀] at hi₀
    have hshift (i : Fin m) (hi : i ∉ s) : A i - a ≠ 0 :=
      norm_pos_iff.mp ((norm_nonneg _).trans_lt (hi₀.2 i hi))
    by_cases hflat : ∑ i ∈ s, e i = 0
    · let v := normalizedAnnularVariables A a s
      let S' := V.filter fun t => lo < t ∧ t < hi
      have hends : V.card ≤ S'.card + 2 := by
        have hsub : V ⊆ insert lo (insert hi S') := by
          intro t ht
          have h₁ : lo ≤ t := V.min'_le t ht
          have h₂ : t ≤ hi := V.le_max' t ht
          rw [Finset.mem_insert, Finset.mem_insert]
          by_cases hl : t = lo
          · exact Or.inl hl
          by_cases hh : t = hi
          · exact Or.inr (Or.inl hh)
          exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨ht, lt_of_le_of_ne h₁ (Ne.symm hl),
            lt_of_le_of_ne h₂ hh⟩))
        have := Finset.card_le_card hsub
        have h1 := Finset.card_insert_le lo (insert hi S')
        have h2 := Finset.card_insert_le hi S'
        omega
      have hsome : ∃ i, e i ≠ 0 := ⟨⟨0, hm⟩, he _⟩
      have hshiftA : Function.Injective (fun i => A i - a) := fun _ _ h => hA (sub_left_inj.mp h)
      have hS' : S'.card ≤ 2 * Window.chainCount p (Nat.log p (2 * m)) 1 + 2 := by
        apply segment_run_card_of_trace hp v (fun k => e k.2)
          (normalizedMoments_nonempty A e a s hA hm he hflat hshift)
          (c * outsideFactor A e a s) lo hi S' (criticalNumerator A e) (criticalDenominator A) a
          (criticalNumerator_translate A e a ▸ criticalNumerator_ne_zero _ e hshiftA hsome)
          (criticalDenominator_translate A a ▸ criticalDenominator_ne_zero _)
          (by simpa only [mul_div_assoc] using
            annularLogDerivative_eq_translated_criticalNumerator_div A e a s hflat hshift)
          U (fun z hz => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr hz))
          (fun z hz => hinU (criticalDenominator_roots_in_centers A z hz)) w₀ hw₀
        · intro w hw h₁ h₂
          rw [hv hw rfl, hTrun _ h₁ h₂, hT₀]
        · intro w hw h₁ h₂
          have hi := hIOrun _ h₁ h₂
          rw [← hv hw rfl] at hi
          exact normalizedIncrements_small _ _ _ _ hi.1 hi.2
        · intro t ht
          exact (Finset.mem_filter.mp ht).2
        · intro t ht
          have htV := (Finset.mem_filter.mp ht).1
          obtain ⟨w, hw, hvw, _, hr⟩ := hroots t (Finset.mem_filter.mp htV).1
          have hi := hIO t htV
          rw [← hv hw hvw] at hi
          rw [center_product_factor A e a w c s hw hshift, hflat, zpow_zero, mul_one] at hr
          exact ⟨w, hw, hvw, hr⟩
      omega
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

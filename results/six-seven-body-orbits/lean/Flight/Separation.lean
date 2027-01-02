import Flight.Geometry

/-!
# Clipping the minimum outer distance at one

The clipping makes the acceleration cost uniform above unit separation.
Invalid edges in the finite minimum contribute one.
-/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory
open scoped ENNReal

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)

open Classical in
def testDistance (e : Fin n × Fin n) (x : Config (Fin n)) : ℝ :=
  if e.1 ≠ e.2 ∧ (d.Outside e.1 ∨ d.Outside e.2) then
    ‖d.collapse hm x e.2 - d.collapse hm x e.1‖ else 1

def separation : Config (Fin n) → ℝ :=
  Finset.univ.inf' ⟨(d.i,d.i), Finset.mem_univ _⟩ (testDistance d hm)

lemma continuous_separation : Continuous (separation d hm) := by
  apply Continuous.finset_inf'
  intro e _
  unfold testDistance
  split
  · have hc (i : Fin n) : Continuous (fun x => d.collapse hm x i) := by
      unfold Triple.collapse
      split
      · unfold Triple.cm Triple.g PairMass.center
        fun_prop
      exact continuous_apply i
    exact ((hc e.2).sub (hc e.1)).norm
  exact continuous_const

lemma le_separation {x : Config (Fin n)} {Q : ℝ} :
    Q ≤ separation d hm x ↔ Q ≤ 1 ∧ d.Qge hm x Q := by
  classical
  erw [separation, Finset.inf'_apply, Finset.le_inf'_iff]
  constructor
  · intro h
    have he (i j : Fin n) (hi : d.Outside i) (hne : i ≠ j) :
        Q ≤ ‖d.collapse hm x j - d.collapse hm x i‖ := by
      simpa [testDistance, hne, hi] using h (i,j) (Finset.mem_univ _)
    refine ⟨by simpa [testDistance] using h (d.i,d.i) (Finset.mem_univ _), ?_, ?_⟩
    · intro i hi
      have hh := he i d.i hi hi.1
      rw [collapse_inside d hm (show ¬d.Outside d.i from fun h => h.1 rfl),
        collapse_outside d hm hi, norm_sub_rev] at hh
      exact hh
    intro i j hi hj hne
    rw [← collapse_outside d hm hi x, ← collapse_outside d hm hj x]
    exact he j i hj hne.symm
  rintro ⟨hQ,hs⟩ e _
  unfold testDistance
  split
  · next he => exact collapse_dist d hm hs he.2 he.1
  exact hQ

lemma separation_spec (x : Config (Fin n)) :
    separation d hm x ≤ 1 ∧ d.Qge hm x (separation d hm x) :=
  (le_separation d hm).mp le_rfl

omit [Setting] in
lemma qScale_le_one (n : ℕ) {v : ℝ} (hv : 1 ≤ v) : qScale n v ≤ 1 := by
  apply Real.rpow_le_one_of_one_le_of_nonpos hv
  unfold gamma
  split <;> norm_num

variable {r : ℕ} {V : Fin r → Visit n} {v C T : ℝ} {q u : ℝ → Config (Fin n)}

theorem variation_by_separation (hα : α = 1) (hv : 1 ≤ v)
    (he : ∀ i, 2 * s n v ≤ Real.sqrt (m i) * (qScale n v / 2))
    (hr : Regular m q u (Icc 0 T))
    (hd : (univ : Set (Fin r)).PairwiseDisjoint fun i => Ioc (V i).entry (V i).exit)
    (hb : ∀ i, 0 ≤ (V i).entry ∧ (V i).exit ≤ T)
    (hV : ∀ i, VisitBounds hm v C q u (V i)) {G : ℝ → ℝ≥0∞}
    (hG : ∀ i, ∀ t ∈ Ioc (V i).entry (V i).exit,
      ENNReal.ofReal (variationCost m C v (separation (V i).triple hm (q t))) ≤ G t) :
    (∑ i, eVariationOn (fun τ => (V i).triple.Hstar hm (q τ) (u τ) / v^2)
      (Icc (V i).entry (V i).exit)) ≤ ∫⁻ t in Icc 0 T, G t := by
  have hv' : 0 < v := zero_lt_one.trans_le hv
  have hsub (i) := Icc_subset_Icc (hb i).1 (hb i).2
  have hsep (i) (t) (ht : t ∈ Icc (V i).entry (V i).exit) :=
    (le_separation (V i).triple hm).mpr ⟨qScale_le_one n hv, (hV i).separated t ht⟩
  apply visit_variation_le hm hd hb _ _ hG
  · intro i
    have hc : ContinuousOn q (Icc (V i).entry (V i).exit) :=
      fun t ht => (hr.position t (hsub i ht)).continuousAt.continuousWithinAt
    refine continuousOn_const.div (continuousOn_const.mul
      (((continuous_separation (V i).triple hm).comp_continuousOn hc).pow 2)) ?_
    intro t ht
    have hpos := lt_of_lt_of_le (Real.rpow_pos_of_pos hv' _) (hsep i t ht)
    exact (mul_pos hv' (pow_pos hpos 2)).ne'
  intro i t ht
  exact normalized_work _ hm hα hv' he hr (hsub i ht) ((hV i).inside t ht) (hsep i t ht)
    (separation_spec _ hm _).2 ((hV i).velocities t ht)

end SixSeven.Flight

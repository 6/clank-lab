import Baillon

/-!
# The theorem as stated in the paper

`Baillon.lean` contains the construction. Here its last assembly step is
repeated with the diameter of `K` and the bound on the two displacements in
the conclusion, and the answer to Kirk's Question 1 is derived from it.
-/

open Set
noncomputable section
namespace Baillon
open X Box

/-- Lemma 2 of the paper, with `u true` for `s` and `u false` for `t`. -/
theorem separation (n : ℕ) (x y : X) :
    (level n).d (u true x) (u false x) = 1 ∧
    (level (n+1)).d (u true x) (u true y) = (level n).d x y ∧
    (level (n+1)).d (u false x) (u false y) = (level n).d x y :=
  ⟨(good n).2 true x, (level n).copy true x (good n) y, (level n).copy false x (good n) y⟩

theorem dist_ev_le_one : ∀ a ∈ range ev, ∀ b ∈ range ev, dist a b ≤ 1 := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  exact (dist_ev x y).le.trans (limit.one x y)

theorem bounded_range : Bornology.IsBounded (range ev) :=
  Metric.isBounded_iff.mpr ⟨1, fun _ ha _ hb => dist_ev_le_one _ ha _ hb⟩

/-- The upper bound is the bound on coordinates, attained at `s o` and `t o`. -/
theorem diam_closure_range : Metric.diam (closure (range ev)) = 1 := by
  rw [Metric.diam_closure]
  apply le_antisymm (Metric.diam_le_of_forall_dist_le zero_le_one dist_ev_le_one)
  calc (1 : ℝ) = dist (ev (u true base)) (ev (u false base)) :=
        ((dist_ev _ _).trans (apart true base)).symm
    _ ≤ _ := Metric.dist_le_diam_of_mem bounded_range (mem_range_self _) (mem_range_self _)

/-- Theorem 1 of the paper. -/
theorem main :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (K : Set E), K.Nonempty ∧ Bornology.IsBounded K ∧ IsClosed K ∧ Convex ℝ K ∧
      Metric.diam K = 1 ∧
      ∃ S T : K → K, Isometry S ∧ Isometry T ∧ Function.Commute S T ∧
        (∀ x, dist (S x) (T x) = 1) ∧
        (∀ x, 1/2 ≤ max (dist x (S x)) (dist x (T x))) ∧
        ∀ ε < (1/2 : ℝ), ¬ ∃ x, dist x (S x) ≤ ε ∧ dist x (T x) ≤ ε := by
  let K := closure (range ev)
  let : CompleteSpace K := isClosed_closure.completeSpace_coe
  let e : X → K := fun x => ⟨ev x,subset_closure (mem_range_self _)⟩
  have hd : DenseRange e :=
    ((denseRange_inclusion_iff (subset_closure (s := range ev))).2 Subset.rfl).comp
      (rangeFactorization_surjective (f := ev)).denseRange (continuous_inclusion _)
  obtain ⟨S,hS,hs⟩ := extend_copy e hd true dist_ev
  obtain ⟨T,hT,ht⟩ := extend_copy e hd false dist_ev
  have gap : ∀ x, dist (S x) (T x) = 1 := by
    intro x
    refine hd.induction_on (p := fun z => dist (S z) (T z) = 1) x
      (isClosed_eq (hS.continuous.dist hT.continuous) continuous_const) ?_
    intro y
    rw [hs, ht]
    exact (dist_ev _ _).trans (apart true y)
  have half : ∀ x, 1/2 ≤ max (dist x (S x)) (dist x (T x)) := by
    intro x
    have h := dist_triangle_left (S x) (T x) x
    rw [gap] at h
    linarith [le_max_left (dist x (S x)) (dist x (T x)),
      le_max_right (dist x (S x)) (dist x (T x))]
  refine ⟨E, inferInstance, inferInstance, inferInstance, K, ⟨_, (e base).property⟩,
    bounded_range.closure, isClosed_closure, convex_range.closure, diam_closure_range,
    S, T, hS, hT, ?_, gap, half, ?_⟩
  · intro x
    refine hd.induction_on (p := fun z => S (T z) = T (S z)) x
      (isClosed_eq (hS.continuous.comp hT.continuous) (hT.continuous.comp hS.continuous)) ?_
    intro y
    rw [ht, hs, hs, ht]
    exact Subtype.ext (ev_comm y)
  · rintro ε hε ⟨x,hx,hy⟩
    exact absurd ((half x).trans (max_le hx hy)) (not_le.mpr hε)

/-- Kirk's Question 1 for real spaces has a negative answer. -/
theorem kirk_question_one :
    ¬ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (K : Set E),
      K.Nonempty → Bornology.IsBounded K → IsClosed K → Convex ℝ K →
      ∀ S T : K → K,
        (∀ x y, ‖(S x : E) - S y‖ ≤ ‖(x : E) - y‖) →
        (∀ x y, ‖(T x : E) - T y‖ ≤ ‖(x : E) - y‖) →
        (∀ x, S (T x) = T (S x)) →
        ∀ ε > (0 : ℝ), ∃ x : K, ‖(x : E) - S x‖ ≤ ε ∧ ‖(x : E) - T x‖ ≤ ε := by
  intro h
  obtain ⟨E,_,_,_,K,hn,hb,hc,hv,_,S,T,hS,hT,hST,_,_,no⟩ := main
  have contr {f : K → K} (hf : Isometry f) (x y : K) :
      ‖(f x : E) - f y‖ ≤ ‖(x : E) - y‖ := by
    simpa only [Subtype.dist_eq, dist_eq_norm] using (hf.dist_eq x y).le
  obtain ⟨x,hx,hy⟩ := h E K hn hb hc hv S T (contr hS) (contr hT) hST (1/3) (by norm_num)
  refine no (1/3) (by norm_num) ⟨x, ?_, ?_⟩ <;>
    simpa only [Subtype.dist_eq, dist_eq_norm]

end Baillon

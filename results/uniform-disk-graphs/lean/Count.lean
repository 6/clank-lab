/-
Copyright (c) 2026. Released under the Apache 2.0 license.

Counting the points where a path passes from one side of a curve to the other.
-/
import Sides

open Set Metric Topology

namespace DiskGraphs

variable {S M E : Type*} [TopologicalSpace S] [TopologicalSpace E] {p : E → M} {i : S → M}
  {K : Set S} {W : Set E} {h : E → Prop}

/-- The path `y` passes from one side of the curve `K` to the other at the time `t`. -/
def Pass (K : Set S) (y : ℝ → S) (t : ℝ) : Prop :=
  ∃ φ : OpenPartialHomeomorph S (ℝ × ℝ), y t ∈ φ.source ∧ φ (y t) = 0 ∧
    (∀ Q ∈ φ.source, Q ∈ K ↔ (φ Q).2 = 0) ∧
    ∃ ε > 0, ∀ s ∈ Ioo (t - ε) t, ∀ s' ∈ Ioo t (t + ε), (φ (y s)).2 * (φ (y s')).2 < 0

theorem Sides.pass (H : Sides p i K W h) {y : ℝ → S} {c : ℝ → E} (hy : Continuous y)
    (hc : Continuous c) (l : ∀ t, p (c t) = i (y t)) {t : ℝ} (hW : c t ∈ W) (hP : Pass K y t) :
    ∃ ε > 0, ∀ s ∈ Ioo (t - ε) t, ∀ s' ∈ Ioo t (t + ε), (h (c s) ↔ ¬ h (c s')) := by
  obtain ⟨φ, h1, h2, h3, ε, ε0, h4⟩ := hP
  obtain ⟨N, hN, O, hO, key⟩ := H.flip (y t) (c t) φ hW (l t) h1 h2 h3
  have nb : y ⁻¹' N ∩ c ⁻¹' O ∈ 𝓝 t :=
    Filter.inter_mem (hy.continuousAt.preimage_mem_nhds hN) (hc.continuousAt.preimage_mem_nhds hO)
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 nb
  refine ⟨min ε δ, lt_min ε0 δ0, fun s hs s' hs' => ?_⟩
  have a1 : min ε δ ≤ ε := min_le_left _ _
  have a2 : min ε δ ≤ δ := min_le_right _ _
  have m1 : s ∈ ball t δ := by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]
  have m2 : s' ∈ ball t δ := by
    rw [mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hs'.1, hs'.2]
  have sg := h4 s ⟨by linarith [hs.1], hs.2⟩ s' ⟨hs'.1, by linarith [hs'.2]⟩
  rcases mul_neg_iff.1 sg with ⟨x1, x2⟩ | ⟨x1, x2⟩
  · have := key _ (hδ m2).1 _ (hδ m1).1 _ (hδ m2).2 _ (hδ m1).2 (l _) (l _) x2 x1
    tauto
  · exact key _ (hδ m1).1 _ (hδ m2).1 _ (hδ m1).2 _ (hδ m2).2 (l _) (l _) x1 x2

/-- **Parity.** Along a path, the side changes exactly if the number of passages is odd. -/
theorem Sides.count (H : Sides p i K W h) {y : ℝ → S} {c : ℝ → E} (hy : Continuous y)
    (hc : Continuous c) (l : ∀ t, p (c t) = i (y t)) (a : ℝ) (F : Finset ℝ) :
    ∀ b, a ≤ b → (∀ t ∈ F, a < t ∧ t < b) → (∀ t ∈ Icc a b, c t ∈ W ↔ t ∈ F) →
      (∀ t ∈ F, Pass K y t) → ((h (c a) ↔ h (c b)) ↔ Even F.card) := by
  classical
  induction F using Finset.induction_on_max with
  | empty =>
    intro b ab _ hW _
    simp only [Finset.card_empty, Even.zero, iff_true]
    exact H.const c a b ab hc.continuousOn fun t ht =>
      ⟨⟨y t, (l t).symm⟩, fun w => by simpa using (hW t ht).1 w⟩
  | insert m F hm ih =>
    intro b ab hF hW hP
    have mF : m ∉ F := fun w => lt_irrefl _ (hm m w)
    obtain ⟨m1, m2⟩ := hF m (Finset.mem_insert_self _ _)
    obtain ⟨ε, ε0, hε⟩ := H.pass hy hc l ((hW m ⟨m1.le, m2.le⟩).2 (Finset.mem_insert_self _ _))
      (hP m (Finset.mem_insert_self _ _))
    -- a time before `m` and after all others
    obtain ⟨s, s1, s2, s3, s4⟩ : ∃ s, a ≤ s ∧ m - ε < s ∧ s < m ∧ ∀ t ∈ F, t < s := by
      have : ∃ r, r < m ∧ a ≤ r ∧ ∀ t ∈ F, t ≤ r := by
        by_cases e : F.Nonempty
        · refine ⟨max a (F.max' e), max_lt m1 (hm _ (F.max'_mem e)), le_max_left _ _,
            fun t ht => (F.le_max' t ht).trans (le_max_right _ _)⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at e
          exact ⟨a, m1, le_rfl, by simp [e]⟩
      obtain ⟨r, r1, r2, r3⟩ := this
      obtain ⟨s, hs1, hs2⟩ := exists_between (max_lt r1 (by linarith : m - ε < m))
      exact ⟨s, r2.trans ((le_max_left _ _).trans hs1.le), (le_max_right _ _).trans_lt hs1, hs2,
        fun t ht => (r3 t ht).trans_lt ((le_max_left _ _).trans_lt hs1)⟩
    obtain ⟨s', t1, t2⟩ := exists_between (lt_min m2 (by linarith : m < m + ε))
    have k1 := hε s ⟨s2, s3⟩ s' ⟨t1, t2.trans_le (min_le_right _ _)⟩
    have s'b : s' < b := t2.trans_le (min_le_left _ _)
    have k2 := ih s s1 (fun t ht => ⟨(hF t (Finset.mem_insert_of_mem ht)).1, s4 t ht⟩)
      (fun t ht => by
        rw [hW t ⟨ht.1, by linarith [ht.2]⟩, Finset.mem_insert]
        exact ⟨fun w => w.resolve_left (by linarith [ht.2]), Or.inr⟩)
      (fun t ht => hP t (Finset.mem_insert_of_mem ht))
    have k3 := H.const c s' b s'b.le hc.continuousOn fun t ht =>
      ⟨⟨y t, (l t).symm⟩, fun w => by
        rcases Finset.mem_insert.1 ((hW t ⟨by linarith [ht.1], ht.2⟩).1 w) with e | e
        · linarith [ht.1]
        · linarith [ht.1, hm t e]⟩
    rw [Finset.card_insert_of_notMem mF, Nat.even_add_one, ← k2]
    tauto

end DiskGraphs

/-
Copyright (c) 2026. Released under the Apache 2.0 license.

Increasing functions with prescribed values on disjoint intervals.
-/
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Fintype.Order
import Mathlib.Order.Monotone.Union
import Mathlib.Data.Fintype.Sort
import Mathlib.Tactic

open Set Topology

namespace DiskGraphs

/-- Two increasing functions that agree at a common end. -/
theorem glue_mono {f g : ℝ → ℝ} {a b c : ℝ} (ab : a ≤ b) (bc : b ≤ c)
    (hf : ContinuousOn f (Icc a b)) (mf : StrictMonoOn f (Icc a b))
    (hg : ContinuousOn g (Icc b c)) (mg : StrictMonoOn g (Icc b c)) (e : f b = g b) :
    ∃ R : ℝ → ℝ, ContinuousOn R (Icc a c) ∧ StrictMonoOn R (Icc a c) ∧
      EqOn R f (Icc a b) ∧ EqOn R g (Icc b c) := by
  let R : ℝ → ℝ := fun t => if t ≤ b then f t else g t
  have R1 : EqOn R f (Icc a b) := fun t ht => if_pos ht.2
  have R2 : EqOn R g (Icc b c) := fun t ht => by
    by_cases h : t ≤ b
    · have : t = b := le_antisymm h ht.1
      subst this; exact (if_pos h).trans e
    · exact if_neg h
  have u : Icc a b ∪ Icc b c = Icc a c := Icc_union_Icc_eq_Icc ab bc
  refine ⟨R, ?_, ?_, R1, R2⟩
  · rw [← u]
    exact (hf.congr R1).union_of_isClosed (hg.congr R2) isClosed_Icc isClosed_Icc
  · rw [← u]
    exact StrictMonoOn.union (StrictMonoOn.congr mf R1.symm) (StrictMonoOn.congr mg R2.symm)
      (isGreatest_Icc ab) (isLeast_Icc bc)

/-- An increasing function with prescribed values on finitely many intervals. -/
theorem interp {x₀ y₀ : ℝ} : ∀ (n : ℕ) (A B : Fin n → ℝ) (f : Fin n → ℝ → ℝ) (x₁ y₁ : ℝ),
    x₀ < x₁ → y₀ < y₁ → (∀ j, A j ≤ B j) → (∀ j, ContinuousOn (f j) (Icc (A j) (B j))) →
    (∀ j, StrictMonoOn (f j) (Icc (A j) (B j))) → (∀ j, x₀ < A j ∧ y₀ < f j (A j)) →
    (∀ j, B j < x₁ ∧ f j (B j) < y₁) →
    (∀ j j', j < j' → B j < A j' ∧ f j (B j) < f j' (A j')) →
    ∃ R : ℝ → ℝ, ContinuousOn R (Icc x₀ x₁) ∧ StrictMonoOn R (Icc x₀ x₁) ∧ R x₀ = y₀ ∧
      R x₁ = y₁ ∧ ∀ j, EqOn R (f j) (Icc (A j) (B j)) := by
  have line : ∀ {a b c e : ℝ}, a < b → c < e → ∃ l : ℝ → ℝ, Continuous l ∧ StrictMono l ∧
      l a = c ∧ l b = e := by
    intro a b c e ab ce
    refine ⟨fun t => c + (e - c) * ((t - a) / (b - a)), by fun_prop, fun t s h => ?_, by simp, ?_⟩
    · have : (t - a) / (b - a) < (s - a) / (b - a) := by
        have := sub_pos.2 ab; gcongr
      have := mul_lt_mul_of_pos_left this (sub_pos.2 ce)
      simp only; linarith
    · simp only; rw [div_self (sub_pos.2 ab).ne']; ring
  intro n
  induction n with
  | zero =>
    intro A B f x₁ y₁ hx hy _ _ _ _ _ _
    obtain ⟨l, h1, h2, h3, h4⟩ := line hx hy
    exact ⟨l, h1.continuousOn, h2.strictMonoOn _, h3, h4, fun j => j.elim0⟩
  | succ n ih =>
    intro A B f x₁ y₁ hx hy hAB hc hm h0 h1 hs
    let z := Fin.last n
    obtain ⟨R, r1, r2, r3, r4, r5⟩ := ih (fun j => A j.castSucc) (fun j => B j.castSucc)
      (fun j => f j.castSucc) (A z) (f z (A z)) (h0 z).1 (h0 z).2 (fun j => hAB _)
      (fun j => hc _) (fun j => hm _) (fun j => h0 _) (fun j => hs _ _ (Fin.castSucc_lt_last j))
      (fun j j' l => hs _ _ (Fin.castSucc_lt_castSucc_iff.2 l))
    obtain ⟨P, p1, p2, p3, p4⟩ := glue_mono (h0 z).1.le (hAB z) r1 r2 (hc z) (hm z) r4
    obtain ⟨l, l1, l2, l3, l4⟩ := line (h1 z).1 (h1 z).2
    have x0B : x₀ ≤ B z := (h0 z).1.le.trans (hAB z)
    obtain ⟨Q, q1, q2, q3, q4⟩ := glue_mono x0B (h1 z).1.le p1 p2 l1.continuousOn
      (l2.strictMonoOn _) ((p4 (right_mem_Icc.2 (hAB z))).trans l3.symm)
    refine ⟨Q, q1, q2, ?_, (q4 (right_mem_Icc.2 (h1 z).1.le)).trans l4, fun j => ?_⟩
    · rw [q3 (left_mem_Icc.2 x0B), p3 (left_mem_Icc.2 (h0 z).1.le), r3]
    · induction j using Fin.lastCases with
      | last =>
        intro t ht
        rw [q3 ⟨(h0 z).1.le.trans ht.1, ht.2⟩, p4 ht]
      | cast j =>
        intro t ht
        have a1 := (h0 j.castSucc).1.le.trans ht.1
        have a2 := ht.2.trans (hs _ _ (Fin.castSucc_lt_last j)).1.le
        rw [q3 ⟨a1, a2.trans (hAB z)⟩, p3 ⟨a1, a2⟩]
        exact r5 j ht

/-- Finitely many disjoint pieces of an interval of length one are put at given places. -/
theorem exists_places {K : Type*} [Finite K] (τ : K → ℝ → ℝ) (ρ : K → ℝ) (o : K → ℕ)
    (ρ0 : ∀ k, 0 ≤ ρ k) (ρ2 : ∀ k, ρ k ≤ 2) (o2 : ∀ k, o k ≤ 2)
    (hc : ∀ k, ContinuousOn (τ k) (Icc (-ρ k) (ρ k)))
    (hm : ∀ k, StrictMonoOn (τ k) (Icc (-ρ k) (ρ k))) {r₀ : ℝ}
    (hr : ∀ k, ∀ s ∈ Icc (-ρ k) (ρ k), τ k s ∈ Ioo r₀ (r₀ + 1))
    (dj : ∀ k k', k ≠ k' → ∀ s ∈ Icc (-ρ k) (ρ k), ∀ s' ∈ Icc (-ρ k') (ρ k'), τ k s ≠ τ k' s') :
    ∃ (n : ℕ) (idx : K → ℕ) (R : ℝ → ℝ), Function.Injective idx ∧ (∀ k, idx k < n) ∧
      ContinuousOn R (Icc 0 (8 * (n + 1))) ∧ StrictMonoOn R (Icc 0 (8 * (n + 1))) ∧ R 0 = r₀ ∧
      R (8 * (n + 1)) = r₀ + 1 ∧
      ∀ k, ∀ s ∈ Icc (-ρ k) (ρ k), R (8 * (idx k + 1) + o k + s) = τ k s := by
  classical
  cases nonempty_fintype K
  have z0 : ∀ k, (0 : ℝ) ∈ Icc (-ρ k) (ρ k) := fun k => ⟨by linarith [ρ0 k], ρ0 k⟩
  have inj : Function.Injective fun k => τ k 0 := fun k k' e => by
    by_contra n; exact dj k k' n 0 (z0 k) 0 (z0 k') e
  letI : LinearOrder K := LinearOrder.lift' (fun k => τ k 0) inj
  let e : Fin (Fintype.card K) ≃o K := Fintype.orderIsoFinOfCardEq K rfl
  let n := Fintype.card K
  let P : Fin n → ℝ := fun j => 8 * ((j : ℕ) + 1) + o (e j)
  have idx0 : ∀ j : Fin n, (0 : ℝ) ≤ (j : ℕ) := fun j => Nat.cast_nonneg _
  have o0 : ∀ k, (0 : ℝ) ≤ o k ∧ (o k : ℝ) ≤ 2 := fun k => ⟨Nat.cast_nonneg _, by exact_mod_cast o2 k⟩
  have ends : ∀ k, -ρ k ∈ Icc (-ρ k) (ρ k) ∧ ρ k ∈ Icc (-ρ k) (ρ k) := fun k =>
    ⟨⟨le_rfl, by linarith [ρ0 k]⟩, ⟨by linarith [ρ0 k], le_rfl⟩⟩
  have shift : ∀ j : Fin n, MapsTo (fun t => t - P j) (Icc (P j - ρ (e j)) (P j + ρ (e j)))
      (Icc (-ρ (e j)) (ρ (e j))) := fun j t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨R, r1, r2, r3, r4, r5⟩ := interp (x₀ := 0) (y₀ := r₀) n (fun j => P j - ρ (e j))
    (fun j => P j + ρ (e j)) (fun j t => τ (e j) (t - P j)) (8 * (n + 1)) (r₀ + 1) (by positivity)
    (by linarith) (fun j => by linarith [ρ0 (e j)])
    (fun j => (hc (e j)).comp (by fun_prop) (shift j))
    (fun j t ht s hs l => hm (e j) (shift j ht) (shift j hs) (by simp only; linarith))
    (fun j => ⟨by simp only [P]; linarith [ρ2 (e j), (o0 (e j)).1, idx0 j], by
      simp only [sub_sub_cancel_left]; exact (hr _ _ (ends _).1).1⟩)
    (fun j => ⟨by
      have : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.2
      simp only [P]; linarith [ρ2 (e j), (o0 (e j)).2], by
      simp only [add_sub_cancel_left]; exact (hr _ _ (ends _).2).2⟩)
    (fun j j' l => by
      have l1 : ((j : ℕ) : ℝ) + 1 ≤ (j' : ℕ) := by exact_mod_cast l
      refine ⟨by simp only [P]; linarith [ρ2 (e j), (o0 (e j)).2, ρ2 (e j'), (o0 (e j')).1], ?_⟩
      simp only [sub_sub_cancel_left, add_sub_cancel_left]
      have kk : τ (e j) 0 < τ (e j') 0 := e.strictMono l
      have ne : e j ≠ e j' := e.injective.ne l.ne
      by_contra w
      -- a common point of the two pieces
      have m1 : τ (e j) 0 ≤ τ (e j) (ρ (e j)) := (hm _).monotoneOn (z0 _) (ends _).2 (ρ0 _)
      have m2 : τ (e j') (-ρ (e j')) ≤ τ (e j') 0 :=
        (hm _).monotoneOn (ends _).1 (z0 _) (by linarith [ρ0 (e j')])
      obtain ⟨s, hs, es⟩ := intermediate_value_Icc (ρ0 (e j))
        ((hc (e j)).mono (Icc_subset_Icc (by linarith [ρ0 (e j)]) le_rfl))
        (show max (τ (e j') (-ρ (e j'))) (τ (e j) 0) ∈ _ from
          ⟨le_max_right _ _, max_le (not_lt.1 w) m1⟩)
      obtain ⟨s', hs', es'⟩ := intermediate_value_Icc (show -ρ (e j') ≤ 0 by linarith [ρ0 (e j')])
        ((hc (e j')).mono (Icc_subset_Icc le_rfl (ρ0 _)))
        (show max (τ (e j') (-ρ (e j'))) (τ (e j) 0) ∈ _ from
          ⟨le_max_left _ _, max_le m2 kk.le⟩)
      exact dj _ _ ne s ⟨by linarith [ρ0 (e j), hs.1], hs.2⟩ s' ⟨hs'.1, hs'.2.trans (ρ0 _)⟩
        (es.trans es'.symm))
  refine ⟨n, fun k => e.symm k, R, fun k k' h => e.symm.injective (Fin.ext h), fun k => (e.symm k).2,
    r1, r2, r3, r4, fun k s hs => ?_⟩
  obtain ⟨j, rfl⟩ := e.surjective k
  have := r5 j (x := P j + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  simp only [add_sub_cancel_left] at this
  beta_reduce
  rw [OrderIso.symm_apply_apply]
  exact this

end DiskGraphs

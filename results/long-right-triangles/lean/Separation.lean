import Patches
import Mathlib.MeasureTheory.Measure.Real

/-!
Fix the conditional law after making the finitely many half requirements.
The sites can be indexed by ℂ, with arbitrary events outside E. -/
open MeasureTheory
namespace Graham
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private lemma covered {A B C : Set Ω} (ha : μ.real A = 1/2)
    (ab : μ.real (A ∩ B) = 1/4) (ac : μ.real (A ∩ C) = 1/4)
    (ma : MeasurableSet A) (mb : MeasurableSet B) (mc : MeasurableSet C)
    (no : ∀ w, w ∈ A → w ∈ B → w ∉ C) :
    ∀ᵐ w ∂μ, w ∈ A → w ∈ B ∨ w ∈ C := by
  have hd : Disjoint (A ∩ B) (A ∩ C) :=
    Set.disjoint_left.mpr fun w h k => no w h.1 h.2 k.2
  have sub : A ∩ B ∪ A ∩ C ⊆ A := Set.union_subset Set.inter_subset_left Set.inter_subset_left
  have zero : μ.real (A \ (A ∩ B ∪ A ∩ C)) = 0 := by
    rw [measureReal_sdiff sub ((ma.inter mb).union (ma.inter mc)),
      measureReal_union hd (ma.inter mc),ha,ab,ac]
    norm_num
  filter_upwards [ae_iff.mpr (show μ {w | ¬ w ∉ A \ (A ∩ B ∪ A ∩ C)} = 0 by
    simpa only [not_not, Set.ofPred_mem_eq] using ((measureReal_eq_zero_iff (by finiteness)).mp zero))] with w hw h
  exact Or.imp And.right And.right (Classical.byContradiction fun hn => hw ⟨h,hn⟩)

open scoped Classical in
/-- The three joint masses and the distinguished pair
mass are supplied by independence of distinct sites. -/
theorem separate {X J : Type} (S : Finset J) (A : X → Set Ω)
    (meas : ∀ x, MeasurableSet (A x)) (u v : X)
    (hu : μ.real (A u) = 1/2) (uv : μ.real (A u ∩ A v) = 1/4)
    (x y z : J → X)
    (hyp : ∀ j ∈ S, μ.real (A (x j)) = 1/2 ∧ μ.real (A (y j)) = 1/2 ∧
      μ.real (A (z j)) = 1/2 ∧ μ.real (A (x j) ∩ A (y j)) = 1/4 ∧
      μ.real (A (x j) ∩ A (z j)) = 1/4 ∧ μ.real (A (y j) ∩ A (z j)) = 1/4 ∧
      ∀ w, w ∈ A (x j) → w ∈ A (y j) → w ∉ A (z j)) :
    ∃ b : X → ZMod 2, b u ≠ b v ∧ ∀ j ∈ S, b (x j) + b (y j) + b (z j) = 0 := by
  let b (w : Ω) (a : X) : ZMod 2 := if w ∈ A a then 1 else 0
  have all : ∀ᵐ w ∂μ, ∀ j ∈ S, b w (x j) + b w (y j) + b w (z j) = 0 := by
    apply (ae_ball_iff S.countable_toSet).mpr
    intro j hj
    obtain ⟨p,q,r,a,c,d,n⟩ := hyp j hj
    have k := covered p a c (meas _) (meas _) (meas _) n
    have l := covered q (by rw [Set.inter_comm]; exact a) d (meas _) (meas _) (meas _)
      (fun w h i => n w i h)
    have m := covered r (by rw [Set.inter_comm]; exact c) (by rw [Set.inter_comm]; exact d)
      (meas (z j)) (meas (x j)) (meas (y j)) (fun w h i t => n w i t h)
    filter_upwards [k,l,m] with w hw iw jw
    specialize n w
    unfold b
    split_ifs <;> first | decide | tauto
  by_contra! fail
  have same : A u =ᵐ[μ] A u ∩ A v := by
    filter_upwards [all] with w hw
    apply propext
    refine ⟨fun h => ⟨h,?_⟩,And.left⟩
    by_contra nv
    obtain ⟨j,hj,ne⟩ := fail (b w) (by simp [b,h,nv])
    exact ne (hw j hj)
  linarith [measureReal_congr same]

#print axioms separate
end Graham

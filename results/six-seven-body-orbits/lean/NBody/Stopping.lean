import NBody.Guard

/-!
# Stopping at a close triple or a binary energy threshold

Adapted from Tanaka, `TruthMines/FiveBody` (MIT licence, see `LICENSE-truth-mines`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable [Setting]

lemma first_contact {α : Type*} [Finite α] (f : α → ℝ → ℝ) {T : ℝ}
    (hc : ∀ i, ContinuousOn (f i) (Icc 0 T)) (h₀ : ∀ i, 0 < f i 0)
    (hh : ∃ t ∈ Icc 0 T, ∃ i, f i t ≤ 0) :
    ∃ b ∈ Ioc 0 T, (∀ t ∈ Icc 0 b, ∀ i, 0 ≤ f i t) ∧ ∃ i, f i b = 0 := by
  let K := ⋃ i, {t | t ∈ Icc 0 T ∧ f i t ≤ 0}
  have hm : ∀ t, t ∈ K ↔ t ∈ Icc 0 T ∧ ∃ i, f i t ≤ 0 := by
    intro t
    simp [K,exists_and_left]
  have hk : IsCompact K :=
    isCompact_Icc.of_isClosed_subset
      (isClosed_iUnion_of_finite fun i => isClosed_Icc.isClosed_le (hc i) continuousOn_const)
      fun t ht => ((hm t).mp ht).1
  obtain ⟨t,ht,he⟩ := hh
  obtain ⟨b,hb⟩ := hk.exists_isLeast ⟨t,(hm t).mpr ⟨ht,he⟩⟩
  obtain ⟨hbt,i,hi⟩ := (hm b).mp hb.1
  have hp := hbt.1.lt_of_ne (by rintro rfl; exact (h₀ i).not_ge hi)
  have hn : ∀ t ∈ Icc 0 b, ∀ j, 0 ≤ f j t := by
    intro s hs j
    have hz : Ico 0 b ⊆ {r | r ∈ Icc 0 T ∧ 0 ≤ f j r} := by
      intro r hr
      have hr' : r ∈ Icc 0 T := ⟨hr.1,hr.2.le.trans hbt.2⟩
      exact ⟨hr',le_of_not_gt fun h =>
        hr.2.not_ge (hb.2 ((hm r).mpr ⟨hr',j,h.le⟩))⟩
    have hcl := closure_minimal hz (isClosed_Icc.isClosed_le continuousOn_const (hc j))
    rw [closure_Ico hp.ne] at hcl
    exact (hcl hs).2
  exact ⟨b,⟨hp,hbt.2⟩,hn,i,hi.antisymm (hn b (right_mem_Icc.mpr hp.le) i)⟩

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {q u : ℝ → Config ι} {I : Set ℝ}

namespace Regular

lemma position_cont (h : Regular m q u I) (i : ι) : ContinuousOn (fun t => q t i) I :=
  fun t ht => (hasDerivAt_pi.mp (h.position t ht) i).continuousAt.continuousWithinAt

lemma velocity_cont (h : Regular m q u I) (i : ι) : ContinuousOn (fun t => u t i) I :=
  fun t ht => (hasDerivAt_pi.mp (h.velocity t ht) i).continuousAt.continuousWithinAt

lemma binding_cont (h : Regular m q u I) {i j : ι} (hij : i ≠ j) :
    ContinuousOn (fun t => binding hm (q t) (u t) i j) I := by
  have hn (t) (ht : t ∈ I) : ‖q t j-q t i‖ ≠ 0 :=
    norm_ne_zero_iff.mpr (sub_ne_zero.mpr ((h.free t ht).ne hij.symm))
  exact (continuousOn_const.mul (((h.velocity_cont j).sub (h.velocity_cont i)).norm.pow 2)).add
    (continuousOn_const.mul (((h.position_cont j).sub (h.position_cont i)).norm.rpow_const
      fun t ht => Or.inl (hn t ht)).neg)

lemma diameter_cont (h : Regular m q u I) (i j k : ι) :
    ContinuousOn (fun t => diameter (q t) i j k) I :=
  (((h.position_cont j).sub (h.position_cont i)).norm.sup
    ((h.position_cont k).sub (h.position_cont i)).norm).sup
      ((h.position_cont k).sub (h.position_cont j)).norm

end Regular

section

def Threshold (ι : Type*) :=
  {p : ι × ι // p.1 ≠ p.2} ⊕
  {p : ι × ι × ι // p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2}

instance {ι : Type*} [Finite ι] : Finite (Threshold ι) := by
  unfold Threshold
  infer_instance

def gap {ι : Type*} {m : ι → ℝ} (hm : ∀ i, 0 < m i) (A v : ℝ)
    (q u : Config ι) : Threshold ι → ℝ
  | .inl p => binding hm q u p.1.1 p.1.2 + v^2
  | .inr p => diameter q p.1.1 p.1.2.1 p.1.2.2 - 2*A*len v

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {q u : ℝ → Config ι} {T A v d B : ℝ}

def Safe (hm : ∀ i, 0 < m i) (A v : ℝ) (x y : Config ι) : Prop :=
  ∀ p, 0 ≤ gap hm A v x y p

namespace Safe

omit [Fintype ι] in
lemma lower {x y : Config ι} (h : Safe hm A v x y) {i j : ι} (hij : i ≠ j) :
    -(v^2) ≤ binding hm x y i j :=
  neg_le_iff_add_nonneg.mpr (h (.inl ⟨(i,j),hij⟩))

omit [Fintype ι] in
lemma spread {x y : Config ι} (h : Safe hm A v x y) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : 2*A*len v ≤ diameter x i j k :=
  sub_nonneg.mp (h (.inr ⟨(i,j,k),hij,hik,hjk⟩))

lemma guard {x y : Config ι} (h : Safe hm A v x y) (hd : 0 < d)
    (hs : 100*d ≤ 2*A*len v) (hb : v^2 ≤ B) (hmass : ∀ i j, m i*m j*d ^ (-α) ≤ B)
    (he : totalEnergy m x y ≤ B) : Function.Injective x → Guard hm d B x y :=
  fun hf => ⟨hd,(sq_nonneg _).trans hb,hmass,hf,he,
    fun _ _ hij => (neg_le_neg hb).trans (h.lower hij),
    fun _ _ _ hij hik hjk => hs.trans (h.spread hij hik hjk)⟩

end Safe

namespace Regular

lemma gap_cont (h : Regular m q u (Icc 0 T)) (p : Threshold ι) :
    ContinuousOn (fun t => gap hm A v (q t) (u t) p) (Icc 0 T) := by
  cases p with
  | inl p => exact (h.binding_cont p.2).add continuousOn_const
  | inr p => exact (h.diameter_cont _ _ _).sub continuousOn_const

theorem stopping (h : Regular m q u (Icc 0 T))
    (h₀ : ∀ p, 0 < gap hm A v (q 0) (u 0) p)
    (hh : ∃ t ∈ Icc 0 T, ∃ p, gap hm A v (q t) (u t) p ≤ 0) :
    ∃ b ∈ Ioc 0 T, (∀ t ∈ Icc 0 b, Safe hm A v (q t) (u t)) ∧
      ((∃ i j, i ≠ j ∧ binding hm (q b) (u b) i j = -(v^2)) ∨
       (∃ i j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ diameter (q b) i j k = 2*A*len v)) := by
  obtain ⟨b,hb,hs,p,he⟩ := first_contact
    (fun p t => gap hm A v (q t) (u t) p) (h.gap_cont) h₀ hh
  refine ⟨b,hb,hs,?_⟩
  cases p with
  | inl p => exact Or.inl ⟨_,_,p.2,eq_neg_of_add_eq_zero_left he⟩
  | inr p => exact Or.inr ⟨_,_,_,p.2.1,p.2.2.1,p.2.2.2,sub_eq_zero.mp he⟩

end Regular
end

lemma Regular.moves {ι : Type*} [Fintype ι] {m : ι → ℝ} {q u : ℝ → Config ι} {I : Set ℝ} {t : ℝ}
    (h : Regular m q u I) (ht : t ∈ I) (i : ι) : HasDerivAt (fun s => q s i) (u t i) t :=
  hasDerivAt_pi.mp (h.position t ht) i

end NBody

import Flight.Payments

/-! # Continuous caps on both sides of first contact

The speed of the third particle is tested separately. In particular,
nothing here assumes that a choice of closest pair varies continuously. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q u : ℝ → Config (Fin n)} {a b v R J : ℝ}

def capHit (v R J : ℝ) (q u : ℝ → Config (Fin n)) (t : ℝ) : Prop :=
  separation d hm (q t) ≤ qScale n v ∨
  (∃ i, R ≤ ‖d.collapse hm (u t) i‖) ∨
  ∃ i j, J ≤ |d.spin hm (q t) (u t) i j|

structure WithinCaps (v R J : ℝ) (q u : ℝ → Config (Fin n)) (I : Set ℝ) : Prop where
  radius : ∀ t ∈ I, d.S hm (q t) ≤ 2*s n v
  sep : ∀ t ∈ I, d.Qge hm (q t) (qScale n v)
  speed : ∀ t ∈ I, d.OuterBound hm (u t) R
  spin : ∀ t ∈ I, ∀ i j, |d.spin hm (q t) (u t) i j| ≤ J

lemma capHit_closed (hr : Regular m q u (Icc a b)) :
    IsClosed {t | t ∈ Icc a b ∧ capHit d hm v R J q u t} := by
  have hq : ContinuousOn q (Icc a b) :=
    fun t ht => (hr.position t ht).continuousAt.continuousWithinAt
  have hu (i) : ContinuousOn (fun t => d.collapse hm (u t) i) (Icc a b) :=
    fun t ht => (collapse_deriv d hm (u := fun t => force m (q t))
      (hr.velocity t ht) i).continuousAt.continuousWithinAt
  have hj (i j) : ContinuousOn (fun t => d.spin hm (q t) (u t) i j) (Icc a b) :=
    fun t ht => (spin_deriv i j d hm hr ht).continuousAt.continuousWithinAt
  simp only [capHit,and_or_left, ← exists_and_left, ofPred_or,ofPred_exists]
  exact (isClosed_Icc.isClosed_le ((continuous_separation d hm).comp_continuousOn hq)
    continuousOn_const).union ((isClosed_iUnion_of_finite fun i =>
      isClosed_Icc.isClosed_le continuousOn_const (hu i).norm).union
        (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun j =>
          isClosed_Icc.isClosed_le continuousOn_const (hj i j).abs))

lemma within_of_dense {I : Set ℝ} (hr : Regular m q u (Icc a b))
    (hs : I ⊆ Icc a b) (hc : closure I = Icc a b)
    (hd : ∀ t ∈ I, d.S hm (q t) ≤ 2*s n v)
    (hh : ∀ t ∈ I, ¬capHit d hm v R J q u t) : WithinCaps d hm v R J q u (Icc a b) := by
  have extend {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b))
      (h : ∀ t ∈ I, f t ≤ g t) (t) (ht : t ∈ Icc a b) : f t ≤ g t := by
    rw [← hc] at ht
    exact (closure_minimal (fun x hx => show x ∈ {y | y ∈ Icc a b ∧ f y ≤ g y} from ⟨hs hx,h x hx⟩)
      (isClosed_Icc.isClosed_le hf hg) ht).2
  have hq : ContinuousOn q (Icc a b) :=
    fun t ht => (hr.position t ht).continuousAt.continuousWithinAt
  refine ⟨extend (S_continuous hm hr d) continuousOn_const hd,?_,?_,?_⟩
  · intro t ht
    apply ((le_separation d hm).mp _).2
    exact extend continuousOn_const ((continuous_separation d hm).comp_continuousOn hq)
      (fun t ht => le_of_not_ge fun h => hh t ht (.inl h)) t ht
  · intro t ht
    rw [outer_iff]
    intro i
    have hu : ContinuousOn (fun t => d.collapse hm (u t) i) (Icc a b) :=
      fun t ht => (collapse_deriv d hm (u := fun t => force m (q t))
        (hr.velocity t ht) i).continuousAt.continuousWithinAt
    exact extend hu.norm continuousOn_const
      (fun t ht => le_of_not_ge fun h => hh t ht (.inr (.inl ⟨i,h⟩))) t ht
  intro t ht i j
  have hj : ContinuousOn (fun t => d.spin hm (q t) (u t) i j) (Icc a b) :=
    fun t ht => (spin_deriv i j d hm hr ht).continuousAt.continuousWithinAt
  exact extend hj.abs continuousOn_const
    (fun t ht => le_of_not_ge fun h => hh t ht (.inr (.inr ⟨i,j,h⟩))) t ht

lemma incoming_caps (hr : Regular m q u (Icc a b))
    (hd : ∀ t ∈ Icc a b, d.S hm (q t) ≤ 2*s n v)
    (hb : ¬capHit d hm v R J q u b)
    (hn : ∀ t ∈ Ico a b, WithinCaps d hm v R J q u (Icc t b) →
      ¬capHit d hm v R J q u t) : WithinCaps d hm v R J q u (Icc a b) := by
  have he : ∀ t ∈ Icc a b, ¬capHit d hm v R J q u t := by
    intro t ht hh
    obtain ⟨x,⟨hx,hx'⟩,hmx⟩ := (isCompact_Icc.of_isClosed_subset
      (capHit_closed d hm hr) (fun _ h => h.1)).exists_isGreatest ⟨t,ht,hh⟩
    have hxb := hx.2.lt_of_ne fun h => hb (h ▸ hx')
    have hi : Icc x b ⊆ Icc a b := Icc_subset_Icc_left hx.1
    apply hn x ⟨hx.1,hxb⟩ _ hx'
    exact within_of_dense d hm (hr.mono hi) Ioc_subset_Icc_self (closure_Ioc hxb.ne)
      (fun y hy => hd y (hi (Ioc_subset_Icc_self hy)))
      fun y hy h => hy.1.not_ge (hmx ⟨hi (Ioc_subset_Icc_self hy),h⟩)
  exact within_of_dense d hm hr Subset.rfl isClosed_Icc.closure_eq hd he

lemma outgoing_caps (hab : a < b) (hr : Regular m q u (Icc a b))
    (ha : ¬capHit d hm v R J q u a) (ha' : d.S hm (q a) < 2*s n v)
    (hb : capHit d hm v R J q u b ∨ 2*s n v ≤ d.S hm (q b))
    (hn : ∀ t ∈ Ioc a b, WithinCaps d hm v R J q u (Icc a t) →
      ¬capHit d hm v R J q u t) :
    ∃ t ∈ Ioc a b, WithinCaps d hm v R J q u (Icc a t) ∧ d.S hm (q t) = 2*s n v := by
  let K := {t | t ∈ Icc a b ∧ (capHit d hm v R J q u t ∨ 2*s n v ≤ d.S hm (q t))}
  have hc : IsClosed K := by
    simp only [K,and_or_left,ofPred_or]
    exact (capHit_closed d hm hr).union
      (isClosed_Icc.isClosed_le continuousOn_const (S_continuous hm hr d))
  obtain ⟨t,⟨ht,he⟩,hmin⟩ := (isCompact_Icc.of_isClosed_subset hc (fun _ h => h.1)).exists_isLeast
    ⟨b,right_mem_Icc.mpr hab.le,hb⟩
  have hat := ht.1.lt_of_ne fun e => (or_iff_not_imp_left.mp (e.symm ▸ he) ha).not_gt ha'
  have hi : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have h (x) (hx : x ∈ Ico a t) : ¬capHit d hm v R J q u x ∧ d.S hm (q x) < 2*s n v :=
    ⟨fun e => hx.2.not_ge (hmin ⟨hi (Ico_subset_Icc_self hx),.inl e⟩),
      lt_of_not_ge fun e => hx.2.not_ge (hmin ⟨hi (Ico_subset_Icc_self hx),.inr e⟩)⟩
  have hc' := within_of_dense d hm (hr.mono hi) Ico_subset_Icc_self (closure_Ico hat.ne)
    (fun x hx => (h x hx).2.le) (fun x hx => (h x hx).1)
  exact ⟨t,⟨hat,ht.2⟩,hc',le_antisymm (hc'.radius t (right_mem_Icc.mpr hat.le))
    (he.resolve_left (hn t ⟨hat,ht.2⟩ hc'))⟩

end SixSeven.Flight

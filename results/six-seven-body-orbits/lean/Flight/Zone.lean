import Flight.InnerVolume

/-! # Measurable visit tests in each closest labeling -/

noncomputable section
namespace SixSeven.Flight
open NBody Set MeasureTheory Filter
open scoped ENNReal
set_option synthInstance.maxSize 2048

variable [Setting] {n : ℕ} (d : Triple n) {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q u : Config (Fin n)} {H C v : ℝ}

def Zone (H C v : ℝ) (z : FullPhase (Fin n)) : Prop :=
  ConservedBounds m H z.1 z.2 ∧ Function.Injective z.1 ∧ d.Closest z.1 ∧
  d.S hm z.1 ≤ 2*s n v ∧ d.Qge hm z.1 (qScale n v) ∧
  d.OuterBound hm z.1 (C*v) ∧ d.OuterBound hm z.2 (C*v) ∧
  ∀ i j, |d.spin hm z.1 z.2 i j| ≤ C*lam n v

lemma zone_of_visit {w : Triple n} (h : VisitState hm H C v d q u)
    (he : d.Same w) (hc : w.Closest q) : Zone w hm H C v (q,u) := by
  refine ⟨h.conserved,h.free,hc,(he.S_eq hm q).symm.le.trans h.radius,he.separated hm h.sep,
    same_outer hm he h.position,same_outer hm he h.speed,fun i j => ?_⟩
  simpa only [same_spin i j d hm he] using h.spin i j

lemma same_separation {w : Triple n} (he : d.Same w) (q : Config (Fin n)) :
    separation d hm q = separation w hm q := by
  apply le_antisymm
  · obtain ⟨h,h'⟩ := separation_spec d hm q
    exact (le_separation w hm).mpr ⟨h,he.separated hm h'⟩
  obtain ⟨h,h'⟩ := separation_spec w hm q
  have he' : w.Same d := fun i => (he i).symm
  exact (le_separation d hm).mpr ⟨h,he'.separated hm h'⟩

lemma conserved_measurable (m : Fin n → ℝ) (H : ℝ) :
    MeasurableSet {z : FullPhase (Fin n) | ConservedBounds m H z.1 z.2} := by
  have hs : IsClosed {z : FullPhase (Fin n) | ∀ a b : Space, ‖a‖ = 1 → ‖b‖ = 1 →
      |totalSpin m z.1 z.2 a b| ≤ H} := by
    simp only [ofPred_forall]
    repeat' (apply isClosed_iInter; intro)
    apply isClosed_le _ continuous_const
    unfold totalSpin wedge
    fun_prop
  rw [show {z : FullPhase (Fin n) | ConservedBounds m H z.1 z.2} =
    {z : FullPhase (Fin n) | |totalEnergy m z.1 z.2| ≤ H ∧
      (∀ a b : Space, ‖a‖ = 1 → ‖b‖ = 1 → |totalSpin m z.1 z.2 a b| ≤ H) ∧
      ‖moment m z.1‖ ≤ H ∧ ‖moment m z.2‖ ≤ H ∧
      inertia m z.1 ≤ H * (1 + |2*mixed m z.1 z.2|)} by
        ext z; exact ⟨fun h => ⟨h.energy,h.spin,h.center,h.momentum,h.position⟩,
          fun ⟨a,b,c,e,f⟩ => ⟨a,b,c,e,f⟩⟩]
  rw [ofPred_and,ofPred_and (p := fun z : FullPhase (Fin n) => ∀ a b : Space, ‖a‖ = 1 → ‖b‖ = 1 → |totalSpin m z.1 z.2 a b| ≤ H)]
  refine (measurableSet_le (continuous_abs.measurable.comp
    (Matching.measurable_totalEnergy m)) measurable_const).inter (hs.measurableSet.inter ?_)
  simp only [ofPred_and, moment, inertia, mixed]
  repeat' first | apply MeasurableSet.inter | apply measurableSet_le
  all_goals fun_prop

lemma measurable_zone (H C v : ℝ) : MeasurableSet {z | Zone d hm H C v z} := by
  unfold Zone
  rw [ofPred_and]
  apply (conserved_measurable m H).inter
  have hi (q : Config (Fin n)) : Function.Injective q ↔ ∀ i j, i ≠ j → 0 < ‖q i-q j‖ :=
    ⟨fun h i j hij => norm_pos_iff.mpr (sub_ne_zero.mpr (h.ne hij)),
      fun h i j he => by_contra fun hn => (norm_pos_iff.mp (h i j hn)) (sub_eq_zero.mpr he)⟩
  simp only [hi, Triple.Closest,Triple.S,Triple.Ssq,Triple.Qge,Triple.OuterBound,
    Triple.spin,Triple.px,Triple.p,Triple.y,Triple.x,Triple.cm,Triple.g,PairMass.center,
    ofPred_and,ofPred_forall]
  repeat' first
    | apply MeasurableSet.inter
    | (apply MeasurableSet.iInter; intro)
    | apply measurableSet_lt | apply measurableSet_le
  all_goals fun_prop

end SixSeven.Flight

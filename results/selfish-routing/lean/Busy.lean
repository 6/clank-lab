import Reduction

/-! A single point queue, parametrized by rank on the closed unit interval.
The two clocks may disagree even on a piece with no mass. -/

namespace Traffic.PointQueue
open Set

/-- Adjacent closed pieces. The equality on a piece compares each rank
with its left endpoint, including the common endpoint of a join. -/
inductive Pieces (c d : ℝ) (U V X : ℝ → ℝ) : ℝ → ℝ → Prop
  | single {a b : ℝ} (hab : a ≤ b)
      (rule : (∀ z ∈ Icc a b, V z ≤ U z + d ∧ X z = X a) ∨
              (∀ z ∈ Icc a b, U z + d ≤ V z ∧ X z - c * V z = X a - c * V a)) :
      Pieces c d U V X a b
  | join {a b f : ℝ} : Pieces c d U V X a b → Pieces c d U V X b f →
      Pieces c d U V X a f

/-- The data of one arc. No differentiability or positivity of mass is required. -/
structure Arc (c d : ℝ) (U V X A B : ℝ → ℝ) : Prop where
  cap : 0 < c
  delay : 0 ≤ d
  strictU : StrictMonoOn U (Icc 0 1)
  contU : ContinuousOn U (Icc 0 1)
  strictV : StrictMonoOn V (Icc 0 1)
  contV : ContinuousOn V (Icc 0 1)
  u0 : 0 ≤ U 0
  v0 : 0 ≤ V 0
  cumA : Network.Cumulative A
  cumB : Network.Cumulative B
  startA : A (U 0) = 0
  startB : B (V 0) = 0
  endA : ∀ t, U 1 ≤ t → A t = A (U 1)
  endB : ∀ t, V 1 ≤ t → B t = B (V 1)
  rankA : ∀ z ∈ Icc 0 1, A (U z) = X z
  rankB : ∀ z ∈ Icc 0 1, B (V z) = X z
  pieces : Pieces c d U V X 0 1
  initial : V 0 ≤ U 0 + d

/-- The scalar expression used by `Traffic.Network.exitAt`. -/
noncomputable def exitAt (c d : ℝ) (A B : ℝ → ℝ) (t : ℝ) : ℝ :=
  t + d + (A t - B (t + d)) / c

variable {c d : ℝ} {U V X A B : ℝ → ℝ}

theorem Pieces.le {a b : ℝ} (p : Pieces c d U V X a b) : a ≤ b := by
  induction p with
  | single hab _ => exact hab
  | join _ _ h k => exact h.trans k

private theorem cum_mono {F : ℝ → ℝ} (h : Network.Cumulative F) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) : F s ≤ F t := by
  obtain ⟨_, _, _, hF⟩ := h
  exact sub_nonneg.mp (hF s t hs hst).1

private theorem cum_nn {F : ℝ → ℝ} (h : Network.Cumulative F) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ F t :=
  h.1 ▸ cum_mono h (le_refl 0) ht

private theorem zero_mem : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.mpr zero_le_one
private theorem one_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.mpr zero_le_one

/-- At the exit clock, control all earlier departures. On the busy side,
retain a starting time witnessing uninterrupted service up to this rank. -/
private structure AtRank (c d : ℝ) (U V X A B : ℝ → ℝ) (z : ℝ) : Prop where
  rate : ∀ s, 0 ≤ s → s ≤ V z → X z ≤ B s + c * (V z - s)
  past : ∀ t, 0 ≤ t → V z ≤ t + d → X z ≤ A t
  busy : U z + d ≤ V z → ∃ a, 0 ≤ a ∧ a ≤ U z ∧
    X z = A a + c * (V z - (a + d))

namespace Arc
variable (h : Arc c d U V X A B)

include h

private theorem un {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : 0 ≤ U z :=
  h.u0.trans (h.strictU.monotoneOn zero_mem hz hz.1)

private theorem vn {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : 0 ≤ V z :=
  h.v0.trans (h.strictV.monotoneOn zero_mem hz hz.1)

private theorem at_tie {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) (he : V z ≤ U z + d)
    (hg : U z + d ≤ V z) :
    ∃ a, 0 ≤ a ∧ a ≤ U z ∧ X z = A a + c * (V z - (a + d)) := by
  refine ⟨U z, h.un hz, le_rfl, ?_⟩
  rw [h.rankA z hz, le_antisymm he hg, sub_self, mul_zero, add_zero]

private theorem first : AtRank c d U V X A B 0 := by
  have hx := (h.rankA 0 zero_mem).symm.trans h.startA
  constructor
  · intro s hs hle
    rw [hx]
    exact add_nonneg (cum_nn h.cumB hs) (mul_nonneg h.cap.le (sub_nonneg.mpr hle))
  · intro t ht _
    rw [hx]
    exact cum_nn h.cumA ht
  · exact h.at_tie zero_mem h.initial


private theorem propagate {a b : ℝ} (p : Pieces c d U V X a b)
    (ha : 0 ≤ a) (hb : b ≤ 1) (base : AtRank c d U V X A B a) :
    ∀ z ∈ Icc a b, AtRank c d U V X A B z := by
  induction p with
  | @join a b f p q ih ik =>
    have left := ih ha (q.le.trans hb) base
    have right := ik (ha.trans p.le) hb (left b (right_mem_Icc.mpr p.le))
    intro z hz
    rcases le_total z b with hzb | hbz
    · exact left z ⟨hz.1, hzb⟩
    · exact right z ⟨hbz, hz.2⟩
  | @single a b hab rule =>
    intro z hz
    have az := hz.1
    have ma : a ∈ Icc (0 : ℝ) 1 := ⟨ha, hab.trans hb⟩
    have mz : z ∈ Icc (0 : ℝ) 1 := ⟨ha.trans az, hz.2.trans hb⟩
    have uv := h.strictU.monotoneOn ma mz az
    have vv := h.strictV.monotoneOn ma mz az
    rcases rule with idle | full
    · obtain ⟨early, const⟩ := idle z hz
      constructor
      · intro s hs hsz
        rw [const]
        rcases le_total s (V a) with hsa | has
        · exact (base.rate s hs hsa).trans
            (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub vv (le_refl s)) h.cap.le))
        · rw [← h.rankB a ma]
          exact (cum_mono h.cumB (h.vn ma) has).trans
            (le_add_of_nonneg_right (mul_nonneg h.cap.le (sub_nonneg.mpr hsz)))
      · intro t ht hv
        rw [const]
        exact base.past t ht (vv.trans hv)
      · exact h.at_tie mz early
    · obtain ⟨late, const⟩ := full z hz
      constructor
      · intro s hs hsz
        rcases le_total s (V a) with hsa | has
        · linarith only [base.rate s hs hsa, const]
        · have sub : Icc a z ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc ha mz.2
          obtain ⟨y, hy, rfl⟩ := intermediate_value_Icc az (h.contV.mono sub)
            (show s ∈ Icc (V a) (V z) from ⟨has, hsz⟩)
          rw [h.rankB y (sub hy)]
          have eq := (full y ⟨hy.1, hy.2.trans hz.2⟩).2
          linarith only [const, eq]
      · intro t _ hv
        rw [← h.rankA z mz]
        exact cum_mono h.cumA (h.un mz) (le_of_add_le_add_right (late.trans hv))
      · intro _
        obtain ⟨u, hu, hua, heq⟩ := base.busy (full a (left_mem_Icc.mpr hab)).1
        exact ⟨u, hu, hua.trans uv, by linarith only [const, heq]⟩

private theorem at_rank {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) : AtRank c d U V X A B z :=
  h.propagate h.pieces le_rfl le_rfl h.first z hz


/-- Outside the clock image, the outflow is fixed by the endpoint data. -/
private theorem locate {r : ℝ} (hr : 0 ≤ r) :
    (r ≤ V 0 ∧ B r = 0) ∨ (∃ z ∈ Icc (0 : ℝ) 1, V z = r) ∨
      (V 1 ≤ r ∧ B r = X 1) := by
  rcases le_total r (V 0) with hv | hv
  · exact Or.inl ⟨hv, le_antisymm ((cum_mono h.cumB hr hv).trans h.startB.le)
      (cum_nn h.cumB hr)⟩
  rcases le_total r (V 1) with hw | hw
  · exact Or.inr (Or.inl (intermediate_value_Icc zero_le_one h.contV ⟨hv, hw⟩))
  · exact Or.inr (Or.inr ⟨hw, (h.endB r hw).trans (h.rankB 1 one_mem)⟩)

theorem capacity {s r : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) :
    B r ≤ B s + c * (r - s) := by
  rcases h.locate (hs.trans hsr) with ⟨_, he⟩ | ⟨z, hz, rfl⟩ | ⟨hr, he⟩
  · rw [he]
    exact add_nonneg (cum_nn h.cumB hs) (mul_nonneg h.cap.le (sub_nonneg.mpr hsr))
  · rw [h.rankB z hz]
    exact (h.at_rank hz).rate s hs hsr
  · rcases le_total s (V 1) with hs1 | hs1
    · rw [he]
      exact ((h.at_rank one_mem).rate s hs hs1).trans
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub hr le_rfl) h.cap.le))
    · rw [h.endB r hr, h.endB s hs1]
      exact le_add_of_nonneg_right (mul_nonneg h.cap.le (sub_nonneg.mpr hsr))

theorem causal {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) (hle : r ≤ t + d) :
    B r ≤ A t := by
  rcases h.locate hr with ⟨_, he⟩ | ⟨z, hz, rfl⟩ | ⟨hv, he⟩
  · rw [he]
    exact cum_nn h.cumA ht
  · rw [h.rankB z hz]
    exact (h.at_rank hz).past t ht hle
  · rw [he]
    exact (h.at_rank one_mem).past t ht (hv.trans hle)

theorem upper {t a : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    B (t + d) ≤ A a + c * (t - a) := by
  have hd := add_nonneg ha h.delay
  have hu := h.capacity hd (add_le_add hat (le_refl d))
  rw [add_sub_add_right_eq_sub] at hu
  exact hu.trans (add_le_add (h.causal ha hd le_rfl) le_rfl)

private theorem attained {t : ℝ} (ht : 0 ≤ t) :
    ∃ a, 0 ≤ a ∧ a ≤ t ∧ B (t + d) = A a + c * (t - a) := by
  have hd := add_nonneg ht h.delay
  have now : A t ≤ B (t + d) →
      ∃ a, 0 ≤ a ∧ a ≤ t ∧ B (t + d) = A a + c * (t - a) := by
    intro ha
    refine ⟨t, ht, le_rfl, ?_⟩
    rw [sub_self, mul_zero, add_zero]
    exact le_antisymm (h.causal ht hd le_rfl) ha
  rcases h.locate hd with ⟨hv, he⟩ | ⟨z, hz, he⟩ | ⟨_, he⟩
  · apply now
    rw [he, ← h.startA]
    exact cum_mono h.cumA ht (le_of_add_le_add_right (hv.trans h.initial))
  · rcases le_total t (U z) with htu | hut
    · apply now
      rw [← he, h.rankB z hz, ← h.rankA z hz]
      exact cum_mono h.cumA ht htu
    · obtain ⟨a, ha, haz, eq⟩ := (h.at_rank hz).busy (by linarith only [hut, he])
      refine ⟨a, ha, haz.trans hut, ?_⟩
      rw [← he, h.rankB z hz, eq, he, add_sub_add_right_eq_sub]
  · apply now
    rw [he, ← h.rankA 1 one_mem]
    rcases le_total t (U 1) with htu | hut
    · exact cum_mono h.cumA ht htu
    · exact (h.endA t hut).le


/-- Exactly the clauses of `Traffic.Network.Service` at one arc. -/
theorem service :
    Network.Cumulative A ∧ Network.Cumulative B ∧
    (∀ t, 0 ≤ t → t ≤ d → B t = 0) ∧
    ∀ t, 0 ≤ t →
      (∀ a, 0 ≤ a → a ≤ t → B (t + d) ≤ A a + c * (t - a)) ∧
      ∃ a, 0 ≤ a ∧ a ≤ t ∧ B (t + d) = A a + c * (t - a) := by
  refine ⟨h.cumA, h.cumB, ?_, fun _ ht => ⟨fun _ ha hat => h.upper ha hat, h.attained ht⟩⟩
  intro t ht htd
  have hle := h.causal (le_refl 0) ht (by simpa using htd)
  exact le_antisymm (hle.trans h.cumA.1.le) (cum_nn h.cumB ht)

/-- FIFO holds for every pair of nonnegative physical entry times. -/
theorem monotoneOn_exitAt : MonotoneOn (exitAt c d A B) (Ici 0) := by
  intro s hs t _ hst
  have ha := cum_mono h.cumA (show 0 ≤ s from hs) hst
  have hb := h.capacity (add_nonneg hs h.delay) (add_le_add hst (le_refl d))
  unfold exitAt
  apply (mul_le_mul_iff_left₀ h.cap).mp
  rw [add_mul (s + d), add_mul (t + d), div_mul_cancel₀ _ h.cap.ne', div_mul_cancel₀ _ h.cap.ne']
  linarith only [ha, hb]

/-- On an idle piece there is no extra delay. On a busy piece the last
arrival sustaining full service fixes the amount still in the queue. -/
theorem exitAt_label {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 1) :
    exitAt c d A B (U z) = max (V z) (U z + d) := by
  have hu := h.un hz
  have hd := add_nonneg hu h.delay
  unfold exitAt
  rw [h.rankA z hz]
  rcases le_total (V z) (U z + d) with early | late
  · have hle := h.causal hu hd le_rfl
    rw [h.rankA z hz] at hle
    have hge := cum_mono h.cumB (h.vn hz) early
    rw [h.rankB z hz] at hge
    rw [le_antisymm hle hge, sub_self, zero_div, add_zero, max_eq_right early]
  · obtain ⟨a, ha, haz, eq⟩ := (h.at_rank hz).busy late
    have lower := h.capacity hd late
    rw [h.rankB z hz] at lower
    have upper := h.upper ha haz
    rw [max_eq_left late, ← eq_sub_iff_add_eq', div_eq_iff h.cap.ne']
    linarith only [lower, upper, eq]

end Arc
end Traffic.PointQueue

#print axioms Traffic.PointQueue.Arc.service
#print axioms Traffic.PointQueue.Arc.exitAt_label
#print axioms Traffic.PointQueue.Arc.monotoneOn_exitAt

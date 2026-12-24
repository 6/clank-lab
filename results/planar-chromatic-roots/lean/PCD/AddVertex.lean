import PCD.Planar

/-! # Adding a vertex next to an edge of a straight-line drawing -/

namespace PCD

open Set Filter Topology

variable {V : Type*}

/-- `G` with a new vertex `none` joined to `u` and `v`. -/
def addV (G : SimpleGraph V) (u v : V) : SimpleGraph (Option V) where
  Adj a b := match a, b with
    | some a, some b => G.Adj a b
    | none, some b => b = u ∨ b = v
    | some a, none => a = u ∨ a = v
    | none, none => False
  symm := ⟨by
    rintro (_ | a) (_ | b) h
    · exact h
    · exact h
    · exact h
    · exact SimpleGraph.Adj.symm (G := G) h⟩
  loopless := ⟨by
    rintro (_ | a) h
    · exact h
    · exact G.loopless.irrefl a h⟩

noncomputable def mid (a b : Plane) : Plane := (1 / 2 : ℝ) • (a + b)
def nrm (a b : Plane) : Plane := (-(b.2 - a.2), b.1 - a.1)

/-- The segment `a`–`m` moves little when `m` does. -/
lemma eventually_disjoint {a m n : Plane} {D : Set Plane} (hD : IsClosed D)
    (h : Disjoint (segment ℝ a m) D) :
    ∀ᶠ e : ℝ in 𝓝 0, Disjoint (segment ℝ a (m + e • n)) D := by
  have hc : IsCompact (segment ℝ a m) := by
    rw [segment_eq_image']
    exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ, hdis⟩ := h.exists_thickenings hc hD
  have h1 : ∀ᶠ e : ℝ in 𝓝 0, ‖e • n‖ < δ := by
    have : Tendsto (fun e : ℝ => ‖e • n‖) (𝓝 0) (𝓝 0) := by
      have h2 : Continuous fun e : ℝ => ‖e • n‖ := by fun_prop
      simpa using h2.tendsto 0
    exact this.eventually_lt_const hδ
  filter_upwards [h1] with e he
  rw [Set.disjoint_left]
  intro z hz hzD
  refine Set.disjoint_left.1 hdis ?_ (Metric.self_subset_thickening hδ D hzD)
  rw [segment_eq_image'] at hz
  obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hz
  rw [Metric.mem_thickening_iff]
  refine ⟨a + t • (m - a), by rw [segment_eq_image']; exact ⟨t, ⟨ht0, ht1⟩, rfl⟩, ?_⟩
  have : a + t • (m + e • n - a) - (a + t • (m - a)) = t • (e • n) := by module
  simp only
  rw [dist_eq_norm, this, norm_smul, Real.norm_of_nonneg ht0]
  calc t * ‖e • n‖ ≤ 1 * ‖e • n‖ := by gcongr
    _ < δ := by linarith

lemma mid_mem (a b : Plane) : mid a b ∈ segment ℝ a b :=
  ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by rw [mid, smul_add]⟩

lemma mid_comm (a b : Plane) : mid a b = mid b a := by rw [mid, mid, add_comm]

lemma seg_mid_subset (a b : Plane) : segment ℝ a (mid a b) ⊆ segment ℝ a b :=
  (convex_segment a b).segment_subset (left_mem_segment ℝ a b) (mid_mem a b)

lemma right_not_mem {a b : Plane} (h : a ≠ b) : b ∉ segment ℝ a (mid a b) := by
  intro hb
  rw [segment_eq_image'] at hb
  obtain ⟨t, ⟨ht0, ht1⟩, e⟩ := hb
  have h1 : a + t • (mid a b - a) - b = (t / 2 - 1) • (b - a) := by rw [mid]; module
  have h2 : (t / 2 - 1) • (b - a) = 0 := by rw [← h1]; exact sub_eq_zero.2 e
  rcases smul_eq_zero.1 h2 with h3 | h3
  · linarith
  · exact h (sub_eq_zero.1 h3).symm

/-- A point off the line `ab` is not on a segment inside that line. -/
lemma off_line {a b : Plane} (h : a ≠ b) {e : ℝ} (he : e ≠ 0) :
    mid a b + e • nrm a b ∉ segment ℝ a b := by
  intro hz
  rw [segment_eq_image'] at hz
  obtain ⟨t, -, hz⟩ := hz
  have h1 := congrArg Prod.fst hz
  have h2 := congrArg Prod.snd hz
  simp only [mid, nrm, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
    Prod.snd_sub, smul_eq_mul] at h1 h2
  have h3 : e * ((b.1 - a.1)^2 + (b.2 - a.2)^2) = 0 := by
    linear_combination (b.2 - a.2) * h1 - (b.1 - a.1) * h2
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact he h4
  · apply h
    have h5 : b.1 - a.1 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
    have h6 : b.2 - a.2 = 0 := by nlinarith [sq_nonneg (b.1 - a.1), sq_nonneg (b.2 - a.2)]
    exact Prod.ext (by linarith) (by linarith)

section
variable {G : SimpleGraph V} {p : V → Plane} (h : Straight G p)
include h

/-- Two edges from `u` meet only at `u`. -/
lemma Straight.common {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : v ≠ w) {z : Plane}
    (h1 : z ∈ segment ℝ (p u) (p v)) (h2 : z ∈ segment ℝ (p u) (p w)) : z = p u := by
  refine segment_common ?_ ?_ h1 h2
  · intro hh; rcases h.vertex u w v huw hh with e | e
    · exact huv.ne' e
    · exact hvw e
  · intro hh; rcases h.vertex u v w huv hh with e | e
    · exact huw.ne' e
    · exact hvw e.symm

/-- An edge avoiding `u` misses the half of the edge `uv` at `u`. -/
lemma Straight.half {u v a b : V} (huv : G.Adj u v) (hab : G.Adj a b) (ha : a ≠ u) (hb : b ≠ u) :
    Disjoint (segment ℝ (p u) (mid (p u) (p v))) (segment ℝ (p a) (p b)) := by
  have hne : p u ≠ p v := fun e => huv.ne (h.inj e)
  rw [Set.disjoint_left]
  intro z h1 h2
  have h1' := seg_mid_subset _ _ h1
  by_cases hav : a = v
  · subst hav
    rw [segment_symm] at h1'
    have := h.common huv.symm hab hb.symm h1' h2
    subst this; exact right_not_mem hne h1
  by_cases hbv : b = v
  · subst hbv
    rw [segment_symm] at h1' h2
    have := h.common huv.symm hab.symm ha.symm h1' h2
    subst this; exact right_not_mem hne h1
  exact Set.disjoint_left.1 (h.edge u v a b huv hab ha.symm hb.symm (Ne.symm hav) (Ne.symm hbv)) h1' h2

/-- **Adding a vertex next to an edge.** -/
theorem Straight.addVertex [Finite V] {u v : V} (huv : G.Adj u v) :
    ∃ z : Plane, Straight (addV G u v) (fun a => a.elim z p) := by
  have hne : p u ≠ p v := fun e => huv.ne (h.inj e)
  set n := nrm (p u) (p v)
  set m := mid (p u) (p v) with hm
  have hm' : mid (p v) (p u) = m := mid_comm _ _
  have hseg : ∀ a b : V, IsClosed (segment ℝ (p a) (p b)) := fun a b => by
    rw [segment_eq_image']; exact (isCompact_Icc.image (by fun_prop)).isClosed
  have hmu : m ∈ segment ℝ (p u) m := right_mem_segment ℝ _ _
  have hmv : m ∈ segment ℝ (p v) m := right_mem_segment ℝ _ _
  have E1 : ∀ᶠ e : ℝ in 𝓝 0, ∀ a, a ≠ u → Disjoint (segment ℝ (p u) (m + e • n)) {p a} := by
    refine eventually_all.2 fun a => ?_
    by_cases ha : a = u
    · exact Eventually.of_forall fun _ h' => absurd ha h'
    refine (eventually_disjoint isClosed_singleton ?_).mono fun _ h' _ => h'
    rw [Set.disjoint_singleton_right]
    intro hh
    rcases h.vertex u v a huv (seg_mid_subset _ _ hh) with e | e
    · exact ha e
    · subst e; exact right_not_mem hne hh
  have E2 : ∀ᶠ e : ℝ in 𝓝 0, ∀ a, a ≠ v → Disjoint (segment ℝ (p v) (m + e • n)) {p a} := by
    refine eventually_all.2 fun a => ?_
    by_cases ha : a = v
    · exact Eventually.of_forall fun _ h' => absurd ha h'
    refine (eventually_disjoint isClosed_singleton ?_).mono fun _ h' _ => h'
    rw [Set.disjoint_singleton_right, ← hm']
    intro hh
    rcases h.vertex v u a huv.symm (seg_mid_subset _ _ hh) with e | e
    · exact ha e
    · subst e; exact right_not_mem hne.symm hh
  have E3 : ∀ᶠ e : ℝ in 𝓝 0, ∀ a b, G.Adj a b → a ≠ u → b ≠ u →
      Disjoint (segment ℝ (p u) (m + e • n)) (segment ℝ (p a) (p b)) := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    by_cases hh : G.Adj a b ∧ a ≠ u ∧ b ≠ u
    · exact (eventually_disjoint (hseg a b) (h.half huv hh.1 hh.2.1 hh.2.2)).mono
        fun _ h' _ _ _ => h'
    · exact Eventually.of_forall fun _ h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hh
  have E4 : ∀ᶠ e : ℝ in 𝓝 0, ∀ a b, G.Adj a b → a ≠ v → b ≠ v →
      Disjoint (segment ℝ (p v) (m + e • n)) (segment ℝ (p a) (p b)) := by
    refine eventually_all.2 fun a => eventually_all.2 fun b => ?_
    by_cases hh : G.Adj a b ∧ a ≠ v ∧ b ≠ v
    · have := h.half huv.symm hh.1 hh.2.1 hh.2.2
      rw [hm'] at this
      exact (eventually_disjoint (hseg a b) this).mono fun _ h' _ _ _ => h'
    · exact Eventually.of_forall fun _ h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hh
  have hall : ∀ᶠ e : ℝ in 𝓝[≠] 0, e ≠ 0 := eventually_mem_nhdsWithin
  obtain ⟨e, ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩, he⟩ :=
    (((((E1.and E2).and E3).and E4).filter_mono nhdsWithin_le_nhds).and hall).exists
  set z := m + e • n with hz
  have hzu : z ∈ segment ℝ (p u) z := right_mem_segment ℝ _ _
  have hzv : z ∈ segment ℝ (p v) z := right_mem_segment ℝ _ _
  have hoff : z ∉ segment ℝ (p u) (p v) := off_line hne he
  have hz1 : ∀ a, z ≠ p a := by
    intro a ha
    by_cases hau : a = u
    · subst hau; exact hoff (by rw [ha]; exact left_mem_segment ℝ _ _)
    · exact Set.disjoint_left.1 (e1 a hau) hzu ha
  -- `z` is on no edge
  have hz2 : ∀ a b, G.Adj a b → z ∉ segment ℝ (p a) (p b) := by
    intro a b hab hh
    by_cases h1 : a ≠ u ∧ b ≠ u
    · exact Set.disjoint_left.1 (e3 a b hab h1.1 h1.2) hzu hh
    by_cases h2 : a ≠ v ∧ b ≠ v
    · exact Set.disjoint_left.1 (e4 a b hab h2.1 h2.2) hzv hh
    rw [not_and_or, not_not, not_not] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact huv.ne rfl
    · exact hoff hh
    · rw [segment_symm] at hh; exact hoff hh
    · exact huv.ne rfl
  have hvu : ∀ a, p a ∈ segment ℝ (p u) z → a = u := fun a ha => by
    by_contra hau; exact Set.disjoint_left.1 (e1 a hau) ha rfl
  have hvv : ∀ a, p a ∈ segment ℝ (p v) z → a = v := fun a ha => by
    by_contra hau; exact Set.disjoint_left.1 (e2 a hau) ha rfl
  refine ⟨z, ?_, ?_, ?_⟩
  · rintro (_ | a) (_ | b) hab
    · rfl
    · exact absurd hab (hz1 b)
    · exact absurd hab.symm (hz1 a)
    · exact congrArg some (h.inj hab)
  · rintro (_ | a) (_ | b) (_ | w) hab hw
    · exact hab.elim
    · exact hab.elim
    · exact Or.inl rfl
    · right
      change p w ∈ segment ℝ z (p b) at hw
      rw [segment_symm] at hw
      rcases hab with rfl | rfl
      · exact congrArg some (hvu w hw)
      · exact congrArg some (hvv w hw)
    · exact Or.inr rfl
    · left
      change p w ∈ segment ℝ (p a) z at hw
      rcases hab with rfl | rfl
      · exact congrArg some (hvu w hw)
      · exact congrArg some (hvv w hw)
    · exact absurd hw (hz2 a b hab)
    · rcases h.vertex a b w hab hw with e | e
      · exact Or.inl (congrArg some e)
      · exact Or.inr (congrArg some e)
  · have key : ∀ a b c, G.Adj a b → (c = u ∨ c = v) → a ≠ c → b ≠ c →
        Disjoint (segment ℝ (p c) z) (segment ℝ (p a) (p b)) := by
      rintro a b c hab (rfl | rfl) h1 h2
      · exact e3 a b hab h1 h2
      · exact e4 a b hab h1 h2
    rintro (_ | a) (_ | b) (_ | c) (_ | d) hab hcd h1 h2 h3 h4
    any_goals (first | exact False.elim hab | skip)
    any_goals (first | exact False.elim hcd | skip)
    any_goals exact absurd rfl h1
    any_goals exact absurd rfl h2
    any_goals exact absurd rfl h3
    any_goals exact absurd rfl h4
    · change Disjoint (segment ℝ z (p b)) (segment ℝ (p c) (p d))
      rw [segment_symm]
      exact key c d b hcd hab (fun e => h3 (congrArg some e.symm)) (fun e => h4 (congrArg some e.symm))
    · change Disjoint (segment ℝ (p a) z) (segment ℝ (p c) (p d))
      exact key c d a hcd hab (fun e => h1 (congrArg some e.symm)) (fun e => h2 (congrArg some e.symm))
    · change Disjoint (segment ℝ (p a) (p b)) (segment ℝ z (p d))
      rw [segment_symm ℝ z]
      exact (key a b d hab hcd (fun e => h2 (congrArg some e)) (fun e => h4 (congrArg some e))).symm
    · change Disjoint (segment ℝ (p a) (p b)) (segment ℝ (p c) z)
      exact (key a b c hab hcd (fun e => h1 (congrArg some e)) (fun e => h3 (congrArg some e))).symm
    · exact h.edge a b c d hab hcd (fun e => h1 (congrArg some e)) (fun e => h2 (congrArg some e))
        (fun e => h3 (congrArg some e)) (fun e => h4 (congrArg some e))

omit h in
/-- Deleting edges keeps a drawing. -/
lemma Straight.mono {G' : SimpleGraph V} (h : Straight G p) (hle : G' ≤ G) : Straight G' p :=
  ⟨h.inj, fun u v w huv => h.vertex u v w (hle huv),
    fun u v u' v' h1 h2 => h.edge u v u' v' (hle h1) (hle h2)⟩

end

end PCD

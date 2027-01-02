import Flight.Binding
import Common.Relabel

/-! Away from zero triple radius, at most one pair can be tight.
The exempt pair can change from one time to the next. -/

noncomputable section
namespace SixSeven.Flight
open NBody Set Filter
open scoped Topology

variable [Setting] {n : ℕ} {d w : Triple n} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {q u : Config (Fin n)} {D Q R : ℝ}

lemma OffPair.short (h : OffPair d q D) {i j : Fin n} (hij : i ≠ j)
    (hl : ‖q j-q i‖ < D) : (i = d.i ∧ j = d.j) ∨ (i = d.j ∧ j = d.i) := by
  by_contra! hx
  exact hl.not_ge (h i j hij (fun h => hx.1 h.1 h.2) (fun h => hx.2 h.1 h.2))

lemma OffPair.change (h : OffPair d q D) (hl : ‖w.x q‖ < D) : OffPair w q D := by
  intro i j hij h₁ h₂
  rcases h.short w.hij hl with ⟨ha,hb⟩|⟨ha,hb⟩ <;> rw [ha,hb] at h₁ h₂
  · exact h i j hij h₁ h₂
  exact h i j hij h₂ h₁

lemma OffPair.spread (h : OffPair d q D) (i j k : Fin n)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : D ≤ diameter q i j k := by
  by_contra! hh
  simp only [diameter,max_lt_iff] at hh
  rcases h.short hij hh.1.1 with ⟨a,b⟩|⟨a,b⟩ <;>
    rcases h.short hik hh.1.2 with ⟨c,e⟩|⟨c,e⟩ <;>
    first | exact hjk (b.trans e.symm) |
      exact hij (c.trans b.symm)

lemma OffPair.accel (hα : α = 1) (hD : 0 < D) (h : OffPair d q D) :
    ‖d.y hm (force m q)‖ ≤ 2 * (∑ j, m j) * (D^2)⁻¹ := by
  apply y_accel d hm hα hD
  · intro j hi hj
    exact ⟨h _ _ hi.symm (fun he => hj he.2) (fun he => d.hij he.1),
      h _ _ hj.symm (fun he => d.hij.symm he.1) (fun he => hi he.2)⟩
  exact fun j hj => h _ _ hj.symm (fun he => d.hik.symm he.1) (fun he => d.hjk.symm he.1)

lemma offpair_of_outer (hs : d.Qge hm q Q)
    (hx : ∀ i, ¬d.Outside i → ‖q i-d.cm hm q‖ ≤ Q/2)
    (hD : 0 < D) (hq : D ≤ Q/2) (h₃ : D ≤ ‖q d.k - q d.i‖)
    (h₄ : D ≤ ‖q d.k - q d.j‖) : OffPair d q D := by
  intro i j hij h₁ h₂
  by_cases hi : d.Outside i
  · by_cases hj : d.Outside j
    · exact le_trans (by linarith : D ≤ Q) (hs.2 j i hj hi hij.symm)
    rw [norm_sub_rev]
    exact hq.trans (outer_distance d hm hs (hx j hj) hi)
  by_cases hj : d.Outside j
  · exact hq.trans (outer_distance d hm hs (hx i hi) hj)
  simp only [Triple.Outside,not_and_or,not_not] at hi hj
  rcases hi with rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl <;>
    first | exact False.elim (hij rfl) | exact False.elim (h₁ ⟨rfl,rfl⟩) |
      exact False.elim (h₂ ⟨rfl,rfl⟩) | exact h₃ | exact h₄ |
      (rw [norm_sub_rev]; first | exact h₃ | exact h₄)

lemma closest_offpair (hc : d.Closest q) (hs : d.Qge hm q Q)
    (hx : ∀ i, ¬d.Outside i → ‖q i-d.cm hm q‖ ≤ Q/2)
    (hD : 0 < D) (hq : D ≤ Q/2) (hl : D ≤ d.S hm q/d.lower hm) : OffPair d q D :=
  offpair_of_outer hm hs hx hD hq (hl.trans (d.closest_separation hm hc).1)
    (hl.trans (d.closest_separation hm hc).2)

lemma same_outer (he : d.Same w) (h : d.OuterBound hm u R) : w.OuterBound hm u R := by
  rw [outer_iff] at h ⊢
  rwa [← he.collapse_eq hm]

lemma offpair_exists {σ : ℝ} (hσ : 0 < σ) (hQ : 0 < Q) :
    ∃ D : ℝ, 0 < D ∧ ∀ (d : Triple n) q, σ ≤ d.S hm q → d.Qge hm q Q →
      (∀ i, ¬d.Outside i → ‖q i-d.cm hm q‖ ≤ Q/2) →
      ∃ w, d.Same w ∧ OffPair w q D := by
  have ha : ∀ᶠ D : ℝ in 𝓝[>] (0 : ℝ), ∀ w : Triple n, D ≤ σ / w.lower hm :=
    eventually_all.mpr fun w => eventually_nhdsWithin_of_eventually_nhds
      ((gt_mem_nhds (div_pos hσ (w.lower_pos hm))).mono fun _ h => h.le)
  obtain ⟨D,hD,hq,hl⟩ := ((show ∀ᶠ D : ℝ in 𝓝[>] (0 : ℝ), 0 < D from self_mem_nhdsWithin).and
    ((eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos hQ))).and ha)).exists
  refine ⟨D,hD,fun d q hs hsep hx => ?_⟩
  obtain ⟨w,he,hc⟩ := d.closest_exists q
  refine ⟨w,he,closest_offpair hm hc (he.separated hm hsep) ?_ hD hq.le ?_⟩
  · intro i hi
    rw [← he.cm_eq hm]
    exact hx i fun hi' => hi ((he i).mp hi')
  rw [← he.S_eq hm]
  exact (hl w).trans (div_le_div_of_nonneg_right hs (w.lower_pos hm).le)

end SixSeven.Flight

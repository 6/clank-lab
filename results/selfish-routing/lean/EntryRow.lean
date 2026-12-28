import EntryAvg

/-! A synchronized row has the same local sparsity as a walk row.
At the entry clock its ordinary single sites also satisfy the sharper
bound by three times the bottom of the pin interval. -/
namespace Traffic.V2
open Finset Schedule Real
open scoped Classical
noncomputable section

theorem Schedule.common_bounds {g : Grid} {α : Type} {C : Config g α}
    (B : Stage) (x : Fin g.m → α) (t : ℝ) (r : Regular C) (i : Fin g.m) :
    start C B i ≤ common C B x t i ∧
      common C B x t i ≤ (path C B x).row (path C B x).count i := by
  have nd : (steps C B x).Nodup := Keys.nodup ..
  rw [path, Stairs.row_final _ _ _ _ _ nd, Stairs.hits, steps, Keys.listed, common]
  refine ⟨le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) r.ht.le), ?_⟩
  refine add_le_add_right (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
    (card_le_card ?_)) r.ht.le) _
  intro a ha
  obtain ⟨hm,he,_⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hm,he⟩

namespace Dyadic.Data
variable (d : Data) {K J : ℕ} {x : Fin d.g.m → ℕ} {w : DyadLaw.Sample} {r : ℝ}

theorem sample_prefix (hw : w ∈ d.Q.S) : (d.B w).z ∈ Set.Icc (1/4:ℝ) (1/2) :=
  d.T.prefix_range (DyadLaw.mem.mp hw).2.2.1 (DyadLaw.mem.mp hw).2.2.2.le

theorem below_final (hs : d.screens K J) (hx : d.good x) (hw : w ∈ d.Q.S)
    {p : Profile d.g.m} (hp : d.g.has p)
    (h : ∀ i, start d.C (d.B w) i ≤ p i ∧
      p i ≤ (path d.C (d.B w) x).row (path d.C (d.B w) x).count i) :
    d.Row K J (d.charged K x) p := by
  have hr := d.row hs hx (d.B w) (d.sample_prefix hw) (d.prefix_mem w hw) le_rfl
  refine ⟨hp, ?_, fun i => (h i).2.trans (hr.high i),
    fun i hi => (h i).2.trans (hr.first i hi), ?_, fun i => (h i).2.trans (hr.split i), ?_⟩
  · intro i
    refine le_trans ?_ (h i).1
    unfold start
    split
    · exact d.limits.2.1.trans (d.sample_prefix hw).1
    · exact le_rfl
  · intro l u hl hu hlen
    refine le_trans (card_le_card ?_) (hr.sparse l u hl hu hlen)
    intro i hi
    obtain ⟨hm,he⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hm,he.trans_le (h i).2⟩
  · rintro i hi ⟨j,hj,hij,hb⟩
    exact hr.clean i hi ⟨j,hj,hij,hb.trans_le (h j).2⟩

theorem entry_row (hs : d.screens K J) (hx : d.good x) (hw : w ∈ d.Q.S) (r : ℝ) :
    d.Row K J (d.charged K x) (d.entry w r x) :=
  d.below_final hs hx hw (common_has _ _ d.sizes.toRegular (d.prefix_mem w hw))
    (common_bounds _ _ _ d.sizes.toRegular)

theorem entry_small (hτ : d.C.τ ≤ r/6) (w : DyadLaw.Sample)
    (i : Fin d.g.m) (hi : d.C.D ≤ i.val) (hc : i ∉ d.charged K x) :
    d.entry w r x i ≤ 3*r := by
  have hr : 0 < r := by linarith [d.sizes.ht]
  have hb : 0 < d.b := by linarith [d.limits.1]
  have hX : ¬ d.hot (x i) := fun h => hc (d.marked K le_rfl (by omega) h)
  refine (common_le_max (d.B w) d.sizes.toRegular d.sizes.hν hi
    hr hb (not_lt.mp hX)).trans (max_le (by linarith) ?_)
  rw [h, exp_log (by linarith [d.sizes.hs] : 0 < 1-2*d.C.δ)]
  apply (div_le_iff₀ (by linarith [d.sizes.hs])).2
  nlinarith [d.limits.2.2, d.sizes.hs]

end Dyadic.Data
end
end Traffic.V2

#print axioms Traffic.V2.Schedule.common_bounds
#print axioms Traffic.V2.Dyadic.Data.below_final
#print axioms Traffic.V2.Dyadic.Data.entry_row
#print axioms Traffic.V2.Dyadic.Data.entry_small

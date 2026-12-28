import LevelRow
import SparseRows

/-! Edited level rows. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset ExRoads LevelWeights
open scoped Classical

variable (d : Data)

/-- Mark a position if a non-prefix level in its history could cross
the threshold after a rise of at most one tick. -/
def danger (s : LevelWeights.Params) (K : ℕ) (x : Fin d.g.m → ℕ) :=
  univ.filter fun i => ∃ j ∈ d.history K i, d.T.D ≤ j.val ∧ d.b < s.p (x j) + s.τ

variable {s : LevelWeights.Params} {K J k l : ℕ} {x y : Fin d.g.m → ℕ}

/-- A change of the prefix below the threshold costs nothing. Each
edited site can add at most one high position to any strip. -/
theorem sparse_edit {z z' : ℝ}
    (hx : Sparse (s.row d.T.D z x) K J d.b) (hz : z' ≤ d.b)
    (he : Params.Edits d.T.D k y x) :
    Sparse (s.row d.T.D z' y) K (J+k) d.b := by
  obtain ⟨F,hF,_,hxy⟩ := he
  intro a c hac hc hlen
  let H := (strip d.g.m a c).filter fun i => d.b < s.row d.T.D z x i
  refine le_trans (card_le_card (t := H ∪ F) ?_)
    ((card_union_le H F).trans (Nat.add_le_add (hx a c hac hc hlen) hF))
  intro i hi
  obtain ⟨hi,hb⟩ := mem_filter.mp hi
  by_cases hf : i ∈ F
  · exact mem_union.mpr (Or.inr hf)
  refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨hi,?_⟩))
  by_cases hp : i.val < d.T.D
  · rw [Params.row, ite_eq_left hp] at hb
    exact (not_lt_of_ge hz hb).elim
  · rw [Params.row, ite_eq_right hp, hxy i hf] at hb
    rw [Params.row, ite_eq_right hp]
    exact hb

theorem row_edit (ht : s.τ = d.T.τ) (hL : s.L = d.T.L)
    (hx : Sparse (s.row d.T.D (1/4) x) K J d.b) (hl : l ≤ d.T.Z)
    (hy : s.Ready d.T.D y) (he : Params.Edits d.T.D k y x) :
    d.Row K (J+k) univ (s.row d.T.D (WalkBudget.z d.g.s l) y) := by
  have hz := d.T.z_range hl
  have hb : WalkBudget.z d.g.s l ≤ d.b := hz.2.trans d.limits.1
  have levels : s.Levels d.g := by
    intro a ha hu
    rw [Params.p, ht]
    exact d.T.level _ a ha (hu.trans hL.le)
  have bounds (i : Fin d.g.m) :
      s.row d.T.D (WalkBudget.z d.g.s l) y i ∈ Set.Icc d.T.τ (d.T.U : ℝ) := by
    rw [Params.row]
    split
    · have hu : (1:ℝ) ≤ d.T.U := by exact_mod_cast d.T.unit
      exact ⟨d.limits.2.1.trans hz.1, hb.trans (d.limits.2.2.trans hu)⟩
    next hi =>
      obtain ⟨ha,hu⟩ := hy i (le_of_not_gt hi)
      rw [Params.p, ht]
      refine ⟨le_mul_of_one_le_left d.T.step_pos.le (by exact_mod_cast ha), ?_⟩
      exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hu.trans hL.le))
        d.T.step_pos.le).trans d.T.cap.le
  refine ⟨hy.grid levels (d.T.z_grid _ hl), fun i => (bounds i).1,
    fun i => (bounds i).2, ?_, d.sparse_edit hx hb he, ?_, ?_⟩
  · intro i hi
    rw [Params.row, ite_eq_left hi]
    exact hb
  · intro i
    rw [ite_eq_left (mem_univ i)]
    exact (bounds i).2
  · exact fun i hi => (hi (mem_univ i)).elim

/-- Reuse the row bounds. A high site marks every position whose
history contains it, including the site itself even when K = 0. -/
theorem row_edit_danger (ht : s.τ = d.T.τ) (hL : s.L = d.T.L)
    (hx : Sparse (s.row d.T.D (1/4) x) K J d.b) (hl : l ≤ d.T.Z)
    (hy : s.Ready d.T.D y) (he : Params.Edits d.T.D k y x)
    (hr : ∀ i : Fin d.g.m, d.T.D ≤ i.val → s.p (y i) ≤ s.p (x i) + s.τ) :
    d.Row K (J+k) (d.danger s K x) (s.row d.T.D (WalkBudget.z d.g.s l) y) := by
  have r := d.row_edit ht hL hx hl hy he
  have mark {i j : Fin d.g.m} (hj : j ∈ d.history K i)
      (hh : d.b < s.row d.T.D (WalkBudget.z d.g.s l) y j) :
      i ∈ d.danger s K x := by
    have hd : d.T.D ≤ j.val := le_of_not_gt fun h => not_lt_of_ge (r.first j h) hh
    rw [Params.row, ite_eq_right (not_lt_of_ge hd)] at hh
    exact mem_filter.mpr ⟨mem_univ _, j, hj, hd, hh.trans_le (hr j hd)⟩
  refine ⟨r.grid, r.low, r.high, r.first, r.sparse, ?_, ?_⟩
  · intro i
    split
    · exact r.high i
    next hi =>
      exact le_of_not_gt fun hh =>
        hi (mark ((d.mem_history K).mpr ⟨le_rfl, Nat.le_add_right _ _⟩) hh)
  · rintro i hi ⟨j,hji,hij,hh⟩
    exact hi (mark ((d.mem_history K).mpr ⟨hji,hij.le⟩) hh)

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.sparse_edit
#print axioms Traffic.V2.Dyadic.Data.row_edit
#print axioms Traffic.V2.Dyadic.Data.row_edit_danger

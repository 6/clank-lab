import Slopes
import Windows

/-! A single test on the offset vector controls every row, including
rows at intermediate speeds and rows at the ends of the path. -/
namespace Traffic.V2.Dyadic.Data
open Finset Schedule Law ExRoads
open scoped Classical
noncomputable section
variable (d : Data) {K J : ℕ}

/-- For sorting only the local count matters. The coverage and cut
estimates still use the full screen. -/
def good (x : Fin d.g.m → ℕ) :=
  ∀ s ∈ d.screen.short, hits s d.screen.high x ≤ d.screen.J

theorem good_of_ok {x : Fin d.g.m → ℕ} {r : ℕ} (h : d.screen.ok ∅ r x) :
    d.good x := by
  simpa only [good, sdiff_empty] using h.2.1

theorem good_update {x : Fin d.g.m → ℕ} {i : Fin d.g.m} {u : ℕ}
    (h : d.good x) (hi : d.screen.high u → d.screen.high (x i)) :
    d.good (Function.update x i u) := by
  intro s hs
  apply le_trans _ (h s hs)
  apply card_le_card
  intro l hl
  change Fin d.g.m at l
  obtain ⟨hl,hh⟩ := mem_filter.mp hl
  refine mem_filter.mpr ⟨hl,?_⟩
  by_cases he : l = i
  · subst l
    exact hi (by simpa using hh)
  · rw [Function.update_of_ne he] at hh
    exact hh

theorem good_raise {x : Fin d.g.m → ℕ} {i : Fin d.g.m} {u : ℕ}
    (h : d.good x) (hr : d.screen.high = d.hot) (hi : x i ≤ u) :
    d.good (Function.update x i u) := by
  apply d.good_update h
  rw [hr]
  intro hu
  refine lt_of_le_of_lt ?_ hu
  change ((x i : ℝ) - d.clip) * d.C.ν ≤ ((u : ℝ) - d.clip) * d.C.ν
  exact mul_le_mul_of_nonneg_right (by gcongr) d.sizes.hν.le

def screens (K J : ℕ) : Prop :=
  ∀ x, d.good x → ∀ l h, h - l ≤ K → hits (Windows.interval d.g.m l h) d.hot x ≤ J

theorem screens_of_windows {M : ℕ} {extreme anchor : ℕ → Prop}
    (hK : K ≤ d.g.m)
    (h : d.screen = Windows.screen d.g.m K M J extreme d.hot anchor) :
    d.screens K J := by
  intro x hx l u hl
  rw [good, h] at hx
  obtain ⟨s,hs,hsub⟩ := Windows.covered hl hK
  exact (card_le_card (filter_subset_filter _ hsub)).trans (hx s hs)

/-- Properties needed at an intermediate profile. The set S pays for
all positions near any high step, including the step itself. -/
structure Row (K J : ℕ) (S : Finset (Fin d.g.m)) (p : Profile d.g.m) : Prop where
  grid : d.g.has p
  low : ∀ i, d.T.τ ≤ p i
  high : ∀ i, p i ≤ d.T.U
  first : ∀ i : Fin d.g.m, i.val < d.T.D → p i ≤ d.b
  sparse : Sparse p K J d.b
  split : ∀ i, p i ≤ if i ∈ S then (d.T.U:ℝ) else d.b
  clean : ∀ i ∉ S, ¬ ∃ j : Fin d.g.m, j ≤ i ∧ i.val < j.val + K ∧ d.b < p j

variable {x : Fin d.g.m → ℕ}

theorem row (hs : d.screens K J) (hx : d.good x)
    (B : Stage) (hz : B.z ∈ Set.Icc (1/4:ℝ) (1/2)) (hg : B.z ∈ d.g.S)
    {j : ℕ} (hj : j ≤ (path d.C B x).count) :
    d.Row K J (d.charged K x) ((path d.C B x).row j) := by
  have hl := d.limits
  have cap := d.split_cap K x B hj hz.2
  have hu : (1:ℝ) ≤ d.T.U := by exact_mod_cast d.T.unit
  refine ⟨(Schedule.valid d.C B x d.sizes.toRegular hg).grid j hj, ?_, ?_, ?_, ?_, cap, ?_⟩
  · intro i
    refine le_trans ?_ (row_bounds d.C B x d.sizes.toRegular hj i).1
    unfold start
    split
    · exact hl.2.1.trans hz.1
    · exact le_rfl
  · intro i
    refine (cap i).trans ?_
    split
    · exact le_rfl
    · exact hl.2.2.trans hu
  · intro i hi
    rw [prefix_row d.C B x d.sizes.toRegular hj i hi]
    exact hz.2.trans hl.1
  · intro l u _ _ hlen
    refine le_trans (card_le_card ?_) (hs x hx l u hlen)
    intro i hi
    obtain ⟨hit, ht⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hit, d.high_event x B hj hz.2 i ht⟩
  · rintro i hi ⟨a, hai, hia, ha⟩
    exact hi (d.marked K hai hia.le (d.high_event x B hj hz.2 a ha))

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.good_of_ok
#print axioms Traffic.V2.Dyadic.Data.good_update
#print axioms Traffic.V2.Dyadic.Data.good_raise
#print axioms Traffic.V2.Dyadic.Data.screens_of_windows
#print axioms Traffic.V2.Dyadic.Data.row

import RowImage
import SparseRows

/-! Every actual row stays below the last allowed level at each site.
A single offset bound therefore controls both the cap test and the
number of unusually high sites in every local window. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Real LevelWeights Schedule ExRoads
open scoped Classical

variable {d : Data} (a : Scale d) (f : Maps d)

def Maps.bounded (f : Maps d) (a : Scale d) :=
  ∀ i, ∀ u ∈ d.P.S, a.params.p (f.level i u) ≤
    max d.T.τ (exp (Schedule.h d.C - d.C.X u))

def Scale.screen (a : Scale d) (K J : ℕ) (x : Fin d.g.m → ℕ) :=
  Sparse (a.params.row d.T.D (1/4) x) K J d.b

theorem Maps.offset_lt (h : f.bounded a) {v : ℝ} (hv : d.T.τ ≤ v)
    {i : Fin d.g.m} {u : ℕ} (hu : u ∈ d.P.S) (ht : v < a.params.p (f.level i u)) :
    d.C.X u < Schedule.h d.C - log v := by
  have he := (lt_max_iff.mp (ht.trans_le (h i u hu))).resolve_left hv.not_gt
  have hl := log_lt_log (d.T.step_pos.trans_le hv) he
  rw [log_exp] at hl
  linarith only [hl]

theorem Maps.tall_chance (h : f.bounded a) (hU : 16 ≤ a.params.U) (i : Fin d.g.m) :
    (f.law a i).chance (fun z => a.params.U / 2 < a.params.p z) ≤
      exp (-d.κ * log a.params.U * 3 / 4) := by
  unfold Law.chance
  rw [← f.avg a]
  refine le_trans ?_ (Offsets.chance_low (K := d.clip) d.hd d.hκ d.sizes.hν d.hs d.sizes.mesh hU)
  change d.P.chance (fun u => a.params.U / 2 < a.params.p (f.level i u)) ≤
    d.P.chance (fun u => d.C.X u < Schedule.h d.C - log (a.params.U / 2))
  exact d.P.sub fun _ hu ht => f.offset_lt a h (i := i) (by linarith [d.limits.2.1]) hu ht

theorem Maps.screen_of_good (h : f.bounded a) {K J : ℕ} (hs : d.screens K J)
    {x : Fin d.g.m → ℕ} (hx : ∀ i, x i ∈ d.P.S) (hg : d.good x) :
    a.screen K J (f.row x) := by
  intro l u _ _ hlen
  refine le_trans (card_le_card ?_) (hs x hg l u hlen)
  intro i hi
  obtain ⟨hit,ht⟩ := mem_filter.mp hi
  refine mem_filter.mpr ⟨hit,?_⟩
  unfold Params.row at ht
  split at ht
  · exact False.elim (by linarith only [ht, d.limits.1])
  · exact f.offset_lt a h (i := i) (d.limits.2.1.trans (by linarith only [d.limits.1])) (hx i) ht

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Maps.tall_chance
#print axioms Traffic.V2.Dyadic.Data.Maps.screen_of_good

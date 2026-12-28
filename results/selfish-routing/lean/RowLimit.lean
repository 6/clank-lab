import SortTotal

/-! Coarse absolute bound for use on collision events only.
It can depend on the level spacing, but not on the clock mesh. -/
namespace Traffic.V2.Dyadic.Data
open Finset Schedule Function ExRoads
noncomputable section
variable (d : Data) {K J L : ℕ} {t a c : ℝ} {Y : Prices d.g.m}
    {S : Finset (Fin d.g.m)} {p : Profile d.g.m}

theorem Row.pin (h : d.Row K J S p) {v : ℝ}
    (hv : v ∈ d.g.S) (hlo : d.T.τ ≤ v) (hhi : v ≤ d.b) (i : Fin d.g.m) :
    d.Row K J S (update p i v) := by
  have hu : (1:ℝ) ≤ d.T.U := by exact_mod_cast d.T.unit
  have cap := hhi.trans (d.limits.2.2.trans hu)
  have excess (j) (hj : d.b < update p i v j) : d.b < p j := by
    by_cases he : j = i
    · subst j
      rw [update_self] at hj
      exact (hj.not_ge hhi).elim
    rwa [update_of_ne he] at hj
  constructor
  · intro j
    by_cases he : j = i
    · simpa [he]
    rw [update_of_ne he]
    exact h.grid j
  · intro j
    by_cases he : j = i
    · simpa [he]
    rw [update_of_ne he]
    exact h.low j
  · intro j
    by_cases he : j = i
    · simpa [he]
    rw [update_of_ne he]
    exact h.high j
  · intro j hj
    by_cases he : j = i
    · simpa [he]
    rw [update_of_ne he]
    exact h.first _ hj
  · intro l u hl hu hlen
    refine le_trans (card_le_card ?_) (h.sparse l u hl hu hlen)
    intro j hj
    obtain ⟨hm,hp⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨hm,excess j hp⟩
  · intro j
    by_cases he : j = i
    · rw [he, update_self]
      split <;> assumption
    rw [update_of_ne he]
    exact h.split j
  · rintro j hj ⟨l,hl,hjl,hp⟩
    exact h.clean _ hj ⟨l,hl,hjl,excess l hp⟩

def priceLimit (K L : ℕ) (t : ℝ) :=
  2 * (d.b * base t + d.T.U * bufferBound K L (base t) t) / d.T.τ

theorem Row.price (h : d.Row K J S p) (ht : Tests d.g Y)
    (r : d.MarginsOK K J L c a t) (i : Fin d.g.m) :
    |Y.price p i| ≤ d.priceLimit K L t := by
  have H := d.prices_on_rows ht r
  have hb := d.T.step_pos.le.trans d.tick_bounds.2.1
  have hu : (1:ℝ) ≤ d.T.U := by exact_mod_cast d.T.unit
  have hw := PriceAbs.weighted ht h.grid S hb (d.limits.2.2.trans hu)
    H.small H.wide H.total
    (fun j hj => ⟨by simpa [hj] using h.split j, by simpa [hj] using H.cap S p h j⟩)
    (fun j hj => ⟨h.high j, by simpa [hj] using H.cap S p h j⟩)
  have hsum : ∑ j ∈ S, d.capPrice Y K L a t j ≤ bufferBound K L (base t) t :=
    (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun j _ _ => H.wide j)).trans
      (d.sum_capPrice ht r)
  apply (le_div_iff₀ d.T.step_pos).mpr
  rw [mul_comm]
  calc
    _ ≤ p i * |Y.price p i| := mul_le_mul_of_nonneg_right (h.low i) (abs_nonneg _)
    _ = |p i * Y.price p i| := by rw [abs_mul, abs_of_pos (d.T.step_pos.trans_le (h.low i))]
    _ ≤ ∑ j, |p j * Y.price p j| :=
      single_le_sum (f := fun j => |p j * Y.price p j|) (fun _ _ => abs_nonneg _) (mem_univ i)
    _ ≤ _ := hw.trans (by gcongr)

theorem Row.delta_le (h : d.Row K J S p) (ht : Tests d.g Y)
    (r : d.MarginsOK K J L c a t) (i j : Fin d.g.m)
    (h' : d.Row K J S (p + Curl.bump i d.C.τ)) :
    |Curl.delta i d.C.τ (fun q => Y.price q j) p| ≤ 2 * d.priceLimit K L t := by
  rw [two_mul]
  exact (abs_sub ..).trans (add_le_add (h'.price d ht r j) (h.price d ht r j))

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Row.pin
#print axioms Traffic.V2.Dyadic.Data.Row.price
#print axioms Traffic.V2.Dyadic.Data.Row.delta_le

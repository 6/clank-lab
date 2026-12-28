import KeptPin

/-! Pinning the previous site to the donor level only lowers its
coordinate. The ordinary and exceptional envelopes apply to this row. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Real Function Schedule DyadLaw ExRoads
open scoped Classical
variable (d : Data) (Y : Prices d.g.m) (K L : ℕ) (b t : ℝ) (x : Fin d.g.m → ℕ)
    (i : Fin d.g.m)

def upperAt :=
  Ordered.envelope d.g Y t i + if i ∈ d.charged K x then d.capPrice Y K L b t i else 0

def upperBudget := base t + d.risk K * bufferBound K L (base t) t

variable {Y K L b t x i} {J : ℕ} {c A : ℝ} {w : DyadLaw.Sample}
    {e : Keys.Label d.g.m}

theorem upper_nn (ht : Tests d.g Y) (m : d.MarginsOK K J L c b t)
    (x : Fin d.g.m → ℕ) (i : Fin d.g.m) : 0 ≤ d.upperAt Y K L b t x i := by
  have h := d.prices_on_rows ht m
  refine add_nonneg (h.small i) ?_
  split
  · exact h.wide i
  · exact le_rfl

theorem upper_price (ht : Tests d.g Y) (m : d.MarginsOK K J L c b t)
    {p} (hp : d.Row K J (d.charged K x) p) (i : Fin d.g.m) :
    max (Y.price p i) 0 ≤ d.upperAt Y K L b t x i := by
  have h := d.prices_on_rows ht m
  refine max_le ((h.cap _ _ hp i).trans ?_) (d.upper_nn ht m x i)
  unfold upperAt
  split
  · exact le_add_of_nonneg_left (h.small i)
  · exact le_add_of_nonneg_right le_rfl

theorem upper_total (ht : Tests d.g Y) (m : d.MarginsOK K J L c b t) :
    d.offsets.avg (fun x => ∑ i, d.upperAt Y K L b t x i) ≤ d.upperBudget K L t := by
  have h := d.prices_on_rows ht m
  have hrisk : 0 ≤ d.risk K := by unfold risk; positivity
  have hsum (x : Fin d.g.m → ℕ) : ∑ i, d.upperAt Y K L b t x i =
      ∑ i, Ordered.envelope d.g Y t i + ∑ i ∈ d.charged K x, d.capPrice Y K L b t i := by
    simp only [upperAt,sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter]
  simp_rw [hsum]
  rw [Law.add,Law.const]
  exact add_le_add h.total ((rare d.offsets _ (d.chance_charged K) h.wide).trans
    (mul_le_mul_of_nonneg_left (d.sum_capPrice ht m) hrisk))

theorem before_bounds (w : DyadLaw.Sample) (he : e ∈ E d.C x) (j : Fin d.g.m) :
    start d.C (d.B w) j ≤ beforeKey d.C (d.B w) x e j ∧
    beforeKey d.C (d.B w) x e j ≤ (path d.C (d.B w) x).row (path d.C (d.B w) x).count j := by
  obtain ⟨l,hl,rfl⟩ := d.pathLabel_all he w
  rw [pathLabel,Stairs.label_eq _ _ hl,← row_label _ _ _ hl]
  exact row_bounds _ _ _ d.sizes.toRegular hl.le j

variable {d} (a : Scale d)

include a in
theorem Scale.donor_row (hf : fineClock d.C) (hw : w ∈ d.Q.S) (hx : x ∈ d.offsets.S)
    (hχ : d.χ = fun u => Ramp.χ d.δ (d.C.X u))
    (hs : d.screens K J) (hg : d.good x) (he : e ∈ E d.C x)
    (hk : 0 < keep d.C (d.B w) x e) :
    d.Row K J (d.charged K x) (pinRow d.C (d.B w) x e (pred e.1,d.donor)) := by
  obtain ⟨hn,hy,_⟩ := kept_info hk
  let z := d.stamp (d.speedIndex w) x e
  have hrow : beforeKey d.C (d.B w) x e = a.baseRow w x e.1 z :=
    a.frozen_row hf he (d.stamp_running hw he hy) (d.B w).z (d.q w.1)
  have hz : d.siteWeight w e.1 x z ≠ 0 := by
    have h := keep_refresh (d := d) w x e.1 e.2 (x e.1)
    rw [update_eq_self,Prod.mk.eta] at h
    exact (mul_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_eq hk h))).2
  obtain ⟨hbase,hlo,_⟩ := a.parent_bounds hχ hx hz
  obtain ⟨_,hd,hL⟩ := d.donor_band
  have hm := d.sizes.grid d.donor (by omega) hL
  have hp : d.g.has (beforeKey d.C (d.B w) x e) := hrow.symm ▸ a.baseRow_has hw hx e.1 z
  refine d.below_final hs hg hw (fixed_has hp (pred e.1) hm) ?_
  intro j
  simp only [pinRow]
  by_cases hj : j = pred e.1
  · subst j
    rw [update_self,start,ite_eq_right (not_lt.mpr (pred_suffix hn))]
    refine ⟨le_mul_of_one_le_left d.sizes.ht.le (by exact_mod_cast (show 1 ≤ d.donor by omega)),
      le_trans ?_ (d.before_bounds w he _).2⟩
    rw [hrow,hbase]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hlo) d.sizes.ht.le
  rw [update_of_ne hj]
  exact d.before_bounds w he j

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.upper_price
#print axioms Traffic.V2.Dyadic.Data.upper_total
#print axioms Traffic.V2.Dyadic.Data.Scale.donor_row

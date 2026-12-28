import EndRefresh
import EndRow

/-! The entire endpoint cost per site is at most twice the sum of
two envelopes. Only positively weighted labels count toward the length. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Real Schedule DyadLaw
open scoped Classical
variable {d : Data} (a : Scale d) {Y : Prices d.g.m} {K J L : ℕ} {b t c A r : ℝ}
    {w : DyadLaw.Sample} {x : Fin d.g.m → ℕ} {i : Fin d.g.m} {p : ℕ}

theorem levels_total {τ B : ℝ} {L : ℕ} (ht : 0 < τ) (hb : 0 ≤ B) (f : ℕ → ℝ)
    (hf : ∀ l ∈ Icc 2 L, 0 < f l → l ≤ ⌊1/τ⌋₊ ∧ f l ≤ 2*τ*B) :
    ∑ l ∈ Icc 2 L, f l ≤ 2*B := by
  let s := (Icc 2 L).filter fun l => 0 < f l
  have hsub : s ⊆ Icc 1 ⌊1/τ⌋₊ := by
    intro l hl
    obtain ⟨hl,hp⟩ := mem_filter.mp hl
    exact mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (mem_Icc.mp hl).1,(hf l hl hp).1⟩
  have hlen : (s.card:ℝ) * τ ≤ 1 := by
    have h : s.card ≤ ⌊1/τ⌋₊ := by
      simpa using card_le_card hsub
    exact (le_div_iff₀ ht).mp ((Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity)))
  calc
    _ ≤ ∑ l ∈ s, f l := by
      unfold s
      rw [sum_filter]
      refine sum_le_sum fun l _ => ?_
      split
      · exact le_rfl
      · exact le_of_not_gt ‹_›
    _ ≤ ∑ _l ∈ s, 2*τ*B := sum_le_sum fun l h =>
      (hf l (mem_filter.mp h).1 (mem_filter.mp h).2).2
    _ = 2*((s.card:ℝ)*τ)*B := by rw [sum_const,nsmul_eq_mul]; ring
    _ ≤ 2*B := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) hlen) hb

include a in
theorem Scale.ends_site (ht : Tests d.g Y) (hf : fineClock d.C) (hs : d.screens K J)
    (m : d.MarginsOK K J L c b t) (ho : d.OffsetRange A) (hK : A+1 < d.clip*d.C.ν)
    (hχ : d.χ = fun u => Ramp.χ d.δ (d.C.X u))
    (hw : w ∈ d.Q.S) (hx : x ∈ d.offsets.S) (hi : i ∈ d.sites)
    (hτ : d.C.τ ≤ r/6) (hr : 8*r ≤ d.δ) (hp : p ∈ PinMass.levels r d.C.τ) :
    ∑ l ∈ Icc 2 d.C.L, endsAt (d := d) Y.price w x i p l ≤
      2*(d.upperAt Y K L b t x (pred i) + d.pinPeak Y w x (pred i) r p) := by
  have hnn := add_nonneg (d.upper_nn ht m x (pred i)) (d.pinPeak_nn Y w x (pred i) r p)
  refine levels_total d.sizes.ht hnn _ ?_
  intro l hl h
  let e : Keys.Label d.g.m := (i,l)
  have hk : 0 < keep d.C (d.B w) x e := by
    have hu := (bounded d.C (d.B w) x d.sizes.toRegular e).1
    refine lt_of_le_of_ne hu ?_
    intro he
    unfold endsAt at h
    rw [show keep d.C (d.B w) x (i,l) = 0 from he.symm,zero_mul] at h
    exact (lt_irrefl _ h)
  have he := kept_label (e := e) hi hl hk
  have htop := d.upper_price ht m (a.donor_row hf hw hx hχ hs (d.kept_safe ho hK hk).count he hk)
    (pred i)
  have hbot := d.pinPeak_bound ht hw hτ (by linarith [d.hs]) hp (kept_outside ho hK hk (pred i))
    ⟨e,rfl,hk⟩ he (kept_during hw hτ hr he hk)
  refine ⟨kept_level hχ he hk, le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add htop hbot) (mul_nonneg (by norm_num) d.sizes.ht.le)) hk.le) ?_⟩
  exact mul_le_of_le_one_left (mul_nonneg (mul_nonneg (by norm_num) d.sizes.ht.le) hnn)
    (bounded d.C (d.B w) x d.sizes.toRegular e).2

theorem sum_pred_le (d : Data) (f : Fin d.g.m → ℝ) (hn : ∀ i, 0 ≤ f i) :
    ∑ i ∈ d.sites, f (pred i) ≤ ∑ j, f j := by
  have hinj : Set.InjOn pred (d.sites : Set (Fin d.g.m)) := by
    intro i hi j hj h
    have h₁ := (mem_filter.mp hi).2
    have h₂ := (mem_filter.mp hj).2
    have hd : 0 < d.C.D := d.T.hD
    have he : i.val - 1 = j.val - 1 := congrArg Fin.val h
    apply Fin.ext
    omega
  rw [← sum_image hinj]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hn i

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.levels_total
#print axioms Traffic.V2.Dyadic.Data.Scale.ends_site
#print axioms Traffic.V2.Dyadic.Data.sum_pred_le

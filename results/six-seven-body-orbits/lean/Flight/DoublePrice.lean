import Flight.Prices

/-! # The two double-target prices -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Filter MeasureTheory Set
open scoped ENNReal
variable [Setting] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {i j s : ι} {m : ι → ℝ} {B θ φ : ℝ}
local notation "d" => Setting.d

theorem pay_both (hm : ∀ l, 0 < m l) (hl : Low n d) (hc : Fintype.card ι = n-2)
    (hij : i ≠ j) (his : i ≠ s) (hjs : j ≠ s) (hb : 0 < B) (ht : θ ≠ 0) :
    ∀ᶠ v in atTop, ∀ z, Bin n v z → ∀ U V R S : ℝ, 0 < U → U ≤ V → U ≤ 4*width v →
      0 < R → 0 < S → R*S ≤ v^(1.021:ℝ) → Fits v (cost n d z)
        (both m i j s B (width v) (radius v z) θ U V R S) := by
  rcases hl with ⟨rfl,hd⟩|⟨rfl,hd⟩
  · obtain ⟨C,hC,h⟩ := pair_three hm hc (by omega) hij his hjs hb ht
    filter_upwards [up_const C hC] with v hv z b U V R S hu hv' hw hr hs hp
    refine Fits.by_cost (h _ _ _ _ _ _ b.wp b.pp hu hv' hw hr hs)
      (b.upper (b.ud (b.um (b.um (b.um hv (b.un b.p d)) (b.un b.w 7))
        (b.un (show Up v (R*S) 1.021 from ⟨by positivity,hp⟩) 2)) (b.dn b.p' 3)) ?_)
    rcases hd with h|h <;> rw [h] <;> norm_num [cost,basePower] <;> linarith [b.hi]
  · obtain ⟨C,hC,h⟩ := pair_four hm hc (by omega) hij his hjs hb ht
    filter_upwards [up_const C hC] with v hv z b U V R S hu hv' hw hr hs hp
    refine Fits.by_cost (h _ _ _ _ _ _ b.wp b.pp hu hv' hw hr hs)
      (b.upper (b.ud (b.um (b.um (b.um hv (b.un b.p d)) (b.un b.w 14))
        (b.un (show Up v (R*S) 1.021 from ⟨by positivity,hp⟩) 3)) (b.dn b.p' 6)) ?_)
    rw [hd]; norm_num [cost,basePower]; linarith [b.lo]

theorem pay_double (hm : ∀ l, 0 < m l) (hl : Low n d) (hc : Fintype.card ι = n-2)
    (hij : i ≠ j) (hb : 0 < B) (ht : θ*φ < 0) :
    ∀ᶠ v in atTop, ∀ z, Bin n v z → ∀ U R S : ℝ, 1/2 ≤ U → 0 < R → R ≤ S →
      R*S ≤ v^(1.021:ℝ) → Fits v (cost n d z)
        (double m i j B (width v) (radius v z) θ φ U R S) := by
  rcases hl with ⟨rfl,hd⟩|⟨rfl,hd⟩
  · obtain ⟨C,hC,h⟩ := exterior_bound (k := 2) (t := 3) hm hc (by omega)
      (by omega) (by omega) hij hb ht
    filter_upwards [up_const C hC] with v hv z b U R S hu hr hrs hp
    have hs := hr.trans_le hrs
    have hh := h _ _ _ _ _ b.wp b.pp hu hr hrs
    rw [show ∀ a : ℝ, a*S^2*R^3 = a*(R*S)^2*R by intro; ring] at hh
    refine Fits.by_cost hh (b.upper (b.ud (b.um (b.um (b.um (b.um hv (b.un b.p d)) (b.un b.w 7))
      (b.un (show Up v (R*S) 1.021 from ⟨by positivity,hp⟩) 2)) (b.small_pay hr hrs hp))
      (b.dn b.p' 3)) ?_)
    rcases hd with h|h <;> rw [h] <;> norm_num [cost,basePower] <;> linarith [b.hi]
  · obtain ⟨C,hC,h⟩ := exterior_bound (k := 3) (t := 6) hm hc (by omega)
      (by omega) (by omega) hij hb ht
    filter_upwards [up_const C hC] with v hv z b U R S hu hr hrs hp
    have hs := hr.trans_le hrs
    have hh := h _ _ _ _ _ b.wp b.pp hu hr hrs
    rw [show ∀ a : ℝ, a*S^3*R^6 = a*(R*S)^3*R^3 by intro; ring] at hh
    refine Fits.by_cost hh (b.upper (b.ud (b.um (b.um (b.um (b.um hv (b.un b.p d)) (b.un b.w 13))
      (b.un (show Up v (R*S) 1.021 from ⟨by positivity,hp⟩) 3)) (b.un (b.small_pay hr hrs hp) 3))
      (b.dn b.p' 6)) ?_)
    rw [hd]; norm_num [cost,basePower]; linarith [b.lo]

end SixSeven.Flight.Twin

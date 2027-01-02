import Flight.Persistence
import Flight.Contact

/-! # The last lower radius and the sign of the outgoing radial product -/

noncomputable section
namespace SixSeven.Flight
open NBody Set
open scoped RealInnerProductSpace

lemma FastArc.outward [Setting] {K w a b : ℝ} {Y U A : ℝ → Space}
    (h : FastArc Y U A K w (Icc a b)) (hab : a ≤ b)
    (hy : 2*‖Y a‖ ≤ ‖Y b‖) : w * ‖Y b‖ / 2 ≤ ⟪Y b,U b⟫ := by
  have hpos := h.free b (right_mem_Icc.mpr hab)
  have hlt : a < b := hab.lt_of_ne (by rintro rfl; linarith)
  have hg := h.reverse.growth (neg_le_neg hab)
  simp only [neg_neg,neg_sub_neg,inner_neg_right] at hg
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
  nlinarith only [hg,sq_nonneg ((b-a)*w - ‖Y b‖),
    pow_le_pow_left₀ (by positivity) hy 2,sq_nonneg ‖Y b‖]

variable [Setting] {n : ℕ} {d : Triple n} {m : Fin n → ℝ} {hm : ∀ i, 0 < m i}
    {q u : ℝ → Config (Fin n)} {H R Q V B a b : ℝ} {I : Set ℝ}

structure Launch (d : Triple n) (hm : ∀ i, 0 < m i) (B V : ℝ)
    (q u : ℝ → Config (Fin n)) (a b : ℝ) : Prop where
  le : a ≤ b
  start : d.S hm (q a) = d.lower hm * (B/V^2)
  above : ∀ t ∈ Icc a b, d.lower hm * (B/V^2) ≤ d.S hm (q t)
  band : ∀ t ∈ Icc a b, FastBand d hm V (q t) (u t)

lemma Launch.truncate (h : Launch d hm B V q u a b) {t : ℝ} (ht : t ∈ Icc a b) :
    Launch d hm B V q u a t :=
  ⟨ht.1,h.start,fun _ hx => h.above _ (Icc_subset_Icc_right ht.2 hx),
    fun _ hx => h.band _ (Icc_subset_Icc_right ht.2 hx)⟩

theorem FastRegion.launch (h : FastRegion d hm B V Q R H q u (Icc a b))
    (hα : α = 1) (hab : a ≤ b) (ha : d.Closest (q a) → ‖d.p hm (u a)‖ < V/2)
    (hr : d.lower hm * (B/V^2) < d.S hm (q b))
    (hc : d.Closest (q b)) (hp : ‖d.p hm (u b)‖ ∈ Icc V (2*V)) :
    ∃ l ∈ Icc a b, Launch d hm B V q u l b := by
  obtain ⟨l,hl,he,hd⟩ := tight_entry hab (S_continuous hm h.regular d).neg (neg_lt_neg hr)
  have hh := fun t ht => neg_le_neg_iff.mp (hd t ht)
  have hb := (h.mono (Icc_subset_Icc_left hl.1)).persist hα hl.2 hh (.inr rfl) hc hp
  refine ⟨l,hl,hl.2,?_,hh,hb⟩
  rcases he with rfl | he
  · have h₀ := hb l (left_mem_Icc.mpr hab)
    exact False.elim ((ha h₀.closest).not_ge h₀.low)
  exact neg_inj.mp he

def pairCost (d : Triple n) (hm : ∀ i, 0 < m i) :=
  Real.sqrt (2 * (d.mx hm).μ * (m d.i * m d.j)^2 / hardCoeff d hm)

lemma FastRegion.pair (h : FastRegion d hm B V Q R H q u I) (hα : α = 1)
    {t : ℝ} (ht : t ∈ I) (hr : d.lower hm * (B/V^2) ≤ d.S hm (q t))
    (hb : FastBand d hm V (q t) (u t)) :
    ‖d.x (q t)‖ < B/V^2 ∧ ‖d.x (q t)‖*‖d.px hm (u t)‖ ≤ pairCost d hm/V := by
  have hp := hard_pos d hm
  have hV := h.positive
  have he := hard_pair d hm hα (h.regular.free t ht) hV hp (h.hard hα ht hr hb)
  refine ⟨he.1.trans_lt ?_,he.2⟩
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  exact (mul_lt_mul_of_pos_right h.threshold.binary (by positivity : 0 < V^2)).trans_eq (by ring)

lemma FastRegion.size (h : FastRegion d hm B V Q R H q u I) (hα : α = 1)
    {t : ℝ} (ht : t ∈ I) (hr : d.lower hm * (B/V^2) ≤ d.S hm (q t))
    (hb : FastBand d hm V (q t) (u t)) :
    d.S hm (q t) ≤ d.lower hm * ‖d.y hm (q t)‖ :=
  d.S_le hm ((h.pair hα ht hr hb).1.le.trans (h.unique hα ht hr hb).2)
    (by linarith [norm_nonneg (d.y hm (q t))])

def takeoff (d : Triple n) (hm : ∀ i, 0 < m i) (B : ℝ) :=
  d.lower hm * (2*d.upper hm*d.lower hm*B + 4*pairCost d hm + 1)

lemma FastRegion.leaving (h : FastRegion d hm B V Q R H q u (Icc a b))
    (hα : α = 1) (hl : Launch d hm B V q u a b)
    (hr : takeoff d hm B/V^2 ≤ d.S hm (q b)) :
    0 < ⟪d.y hm (q b),d.y hm (u b)⟫ ∧ 0 < radial d hm (q b) (u b) := by
  have hV := h.positive
  have hB := h.threshold.pos
  have hlp := d.lower_pos hm
  have hup : 0 < d.upper hm := by
    have := (d.mx hm).μ_pos
    have := (d.my hm).μ_pos
    unfold Triple.upper
    positivity
  have hpc : 0 ≤ pairCost d hm := Real.sqrt_nonneg _
  have hb := right_mem_Icc.mpr hl.le
  have hs := hr.trans (h.size hα hb (hl.above b hb) (hl.band b hb))
  rw [takeoff,mul_div_assoc] at hs
  have hy := le_of_mul_le_mul_left hs hlp
  have ha := d.xy_le hm (q a)
  rw [hl.start] at ha
  have hd : 2*‖d.y hm (q a)‖ ≤ ‖d.y hm (q b)‖ := by
    refine le_trans ?_ hy
    rw [add_div,add_div,show 2*d.upper hm*d.lower hm*B/V^2 =
      2*(d.upper hm*(d.lower hm*(B/V^2))) by ring]
    linarith [norm_nonneg (d.x (q a)),show 0 ≤ 4*pairCost d hm/V^2 by positivity,
      show 0 ≤ 1/V^2 by positivity]
  have ho := (h.arc hα hl.above hl.band).outward hl.le hd
  have hm' := (d.my hm).μ_pos
  have hp : pairCost d hm / V < ⟪d.y hm (q b),d.p hm (u b)⟫ := by
    rw [Triple.p,real_inner_smul_right]
    refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left ho hm'.le)
    field_simp
    have h₀ := (div_le_iff₀ (by positivity)).mp hy
    nlinarith only [h₀,show 0 < 2*d.upper hm*d.lower hm*B by positivity]
  constructor
  · rw [Triple.p,real_inner_smul_right] at hp
    exact pos_of_mul_pos_right ((show 0 ≤ pairCost d hm / V by positivity).trans_lt hp) hm'.le
  have hh := (abs_real_inner_le_norm (d.x (q b)) (d.px hm (u b))).trans
    (h.pair hα hb (hl.above b hb) (hl.band b hb)).2
  unfold radial
  linarith [(abs_le.mp hh).1]

end SixSeven.Flight

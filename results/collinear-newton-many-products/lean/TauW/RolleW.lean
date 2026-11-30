import TauW.ShiftW

/-! The exposed terms of the bracket, including the exceptional line. -/

namespace TauNewton.W

open AddMonoidAlgebra

variable {R : Type*} [CommRing R]

theorem mem_support_mul {f g : Poly R} {p : Point}
    (hp : p ∈ (f * g).coeff.support) :
    ∃ a ∈ f.coeff.support, ∃ b ∈ g.coeff.support, p = a + b := by
  classical
  by_contra h
  apply Finsupp.mem_support_iff.mp hp
  rw [coeff_mul_apply_left, Finsupp.sum]
  apply Finset.sum_eq_zero
  intro a ha
  have hb : -a + p ∉ g.coeff.support := by
    intro hb
    exact h ⟨a, ha, -a + p, hb, by abel⟩
  rw [Finsupp.notMem_support_iff.mp hb, mul_zero]

/-- The unique initial exponent at a single weight. -/
def Lowest (w : Point) (g : Poly R) (p : Point) : Prop :=
  p ∈ g.coeff.support ∧ Exposes g.coeff.support p w

theorem Lowest.le {w p q : Point} {g : Poly R} (hp : Lowest w g p)
    (hq : q ∈ g.coeff.support) : wt w p ≤ wt w q := by
  by_cases he : q = p
  · subst q
    exact le_rfl
  · exact (hp.2 q hq he).le

theorem Lowest.shift [IsDomain R] {w p : Point} {g : Poly R}
    (hp : Lowest w g p) (Q : Powers R) (d : Point) : Lowest w (shift Q d g) p := by
  simpa only [Lowest, support_shift] using hp

private theorem eq_of_wt_add_le {w a b p q : Point} {f g : Poly R}
    (hp : Lowest w f p) (hq : Lowest w g q)
    (ha : a ∈ f.coeff.support) (hb : b ∈ g.coeff.support)
    (hle : wt w (a + b) ≤ wt w (p + q)) : a = p ∧ b = q := by
  rw [wt_add_point, wt_add_point] at hle
  constructor
  · by_contra hne
    have := hp.2 a ha hne
    have := hq.le hb
    omega
  · by_contra hne
    have := hp.le ha
    have := hq.2 b hb hne
    omega

theorem Lowest.coeff_mul {w p q : Point} {f g : Poly R}
    (hp : Lowest w f p) (hq : Lowest w g q) :
    (f * g).coeff (p + q) = f.coeff p * g.coeff q := by
  apply coeff_mul_add_of_uniqueAdd
  intro a b ha hb he
  exact eq_of_wt_add_le hp hq ha hb (by rw [he])

private theorem eq_of_mem_support_mul_of_le {w p q x : Point} {f g : Poly R}
    (hp : Lowest w f p) (hq : Lowest w g q)
    (hx : x ∈ (f * g).coeff.support) (hle : wt w x ≤ wt w (p + q)) :
    x = p + q := by
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_support_mul hx
  obtain ⟨rfl, rfl⟩ := eq_of_wt_add_le hp hq ha hb hle
  rfl

theorem Lowest.for_bracket [IsDomain R] (Q : Powers R) {d w e v : Point} {P g : Poly R}
    (he : Lowest w P e) (hv : Lowest w g v) (hne : wt d v ≠ wt d e) :
    Lowest w (bracket Q d P g) (v + e) := by
  have hcoeff :
      (bracket Q d P g).coeff (v + e) =
        P.coeff e * g.coeff v * (Q.atInt (wt d v) - Q.atInt (wt d e)) := by
    rw [bracket_apply, coeff_sub, Finsupp.sub_apply, hv.coeff_mul (he.shift Q d),
      add_comm v e, he.coeff_mul (hv.shift Q d), coeff_shift, coeff_shift]
    ring
  refine ⟨Finsupp.mem_support_iff.mpr ?_, ?_⟩
  · rw [hcoeff]
    exact mul_ne_zero (mul_ne_zero (Finsupp.mem_support_iff.mp he.1)
      (Finsupp.mem_support_iff.mp hv.1))
      (sub_ne_zero.mpr (fun h => hne (Q.injective h)))
  · intro x hx hneq
    by_contra! hle
    apply hneq
    rw [bracket_apply, coeff_sub] at hx
    rcases Finset.mem_union.mp (Finsupp.support_sub hx) with hx | hx
    · rw [add_comm v e] at hle ⊢
      exact eq_of_mem_support_mul_of_le he (hv.shift Q d) hx hle
    · exact eq_of_mem_support_mul_of_le hv (he.shift Q d) hx hle

open Classical in
noncomputable def exposed (U : Set Point) (g : Poly R) : Finset Point :=
  g.coeff.support.filter fun p => ∃ w ∈ U, Exposes g.coeff.support p w

theorem mem_exposed {U : Set Point} {g : Poly R} {p : Point} :
    p ∈ exposed U g ↔ ∃ w ∈ U, Lowest w g p := by
  classical
  simp only [exposed, Finset.mem_filter, Lowest]
  aesop

@[simp] theorem exposed_zero (U : Set Point) : exposed U (0 : Poly R) = ∅ := by
  classical
  simp [exposed]

theorem exposed_mono {U V : Set Point} (h : U ⊆ V) (g : Poly R) :
    exposed U g ⊆ exposed V g := by
  intro p hp
  obtain ⟨w, hw, he⟩ := mem_exposed.mp hp
  exact mem_exposed.mpr ⟨w, h hw, he⟩

/-- On one side of the orthogonal line, at most one exposed point has a given level. -/
private theorem exceptional_unique {U : Set Point} {d z p q : Point} {g : Poly R}
    (hker : ∀ x, wt d x = 0 → Parallel z x)
    (hU : ∀ w ∈ U, 0 < wt w z)
    (hp : p ∈ exposed U g) (hq : q ∈ exposed U g) (hl : wt d p = wt d q) :
    p = q := by
  by_contra hne
  obtain ⟨w, hw, hp⟩ := mem_exposed.mp hp
  obtain ⟨u, hu, hq⟩ := mem_exposed.mp hq
  have hpar : Parallel z (q - p) := hker _ (by rw [wt_sub_point, hl, sub_self])
  have hpos : 0 < wt w (q - p) := by
    rw [wt_sub_point]
    exact sub_pos.mpr (hp.2 q hq.1 (Ne.symm hne))
  have hposu := (wt_pos_iff_parallel (hU u hu) hpar).mp
    ((wt_pos_iff_parallel (hU w hw) hpar).mpr hpos)
  rw [wt_sub_point] at hposu
  exact (not_lt_of_ge (hq.le hp.1)) (sub_pos.mp hposu)

theorem rolle [IsDomain R] (Q : Powers R) {d z e : Point} {U : Set Point} {P g : Poly R}
    (hker : ∀ x, wt d x = 0 → Parallel z x)
    (hU : ∀ w ∈ U, 0 < wt w z)
    (hP : ∀ w ∈ U, Lowest w P e) :
    (exposed U g).card ≤ (exposed U (bracket Q d P g)).card + 1 := by
  classical
  let E := exposed U g
  let kept := E.filter fun v => wt d v ≠ wt d e
  let exceptional := E.filter fun v => wt d v = wt d e
  have hkept : kept.card ≤ (exposed U (bracket Q d P g)).card := by
    have hsub : kept.image (fun v => v + e) ⊆ exposed U (bracket Q d P g) := by
      intro p hp
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hv, hne⟩ := Finset.mem_filter.mp hv
      obtain ⟨w, hw, hv⟩ := mem_exposed.mp hv
      exact mem_exposed.mpr ⟨w, hw, (hP w hw).for_bracket Q hv hne⟩
    rw [← Finset.card_image_of_injective kept (add_left_injective e)]
    exact Finset.card_le_card hsub
  have hexceptional : exceptional.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro p hp q hq
    obtain ⟨hp, hpe⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq, hqe⟩ := Finset.mem_filter.mp hq
    exact exceptional_unique hker hU hp hq (hpe.trans hqe.symm)
  have hpartition : kept.card + exceptional.card = E.card :=
    by simpa only [kept, exceptional, add_comm] using
      (Finset.card_filter_add_card_filter_not (s := E) (p := fun v => wt d v = wt d e))
  change E.card ≤ _
  omega

end TauNewton.W

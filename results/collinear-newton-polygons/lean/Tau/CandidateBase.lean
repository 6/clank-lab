import Tau.Reduction

namespace TauNewton

open AddMonoidAlgebra

variable {K : Type*} [Field K]

theorem wt_zero_point (w : Point) : wt w 0 = 0 := by simp [wt]

theorem wt_add_point (w p q : Point) : wt w (p + q) = wt w p + wt w q := by
  simp [wt, mul_add, add_assoc, add_left_comm]

theorem wt_neg_point (w p : Point) : wt w (-p) = -wt w p := by simp [wt, add_comm]

theorem wt_sub_point (w p q : Point) : wt w (p - q) = wt w p - wt w q := by
  simp only [sub_eq_add_neg, wt_add_point, wt_neg_point]

theorem wt_comm_point (w p : Point) : wt w p = wt p w := by
  unfold wt
  ring

theorem wt_add_weight (w v p : Point) : wt (w + v) p = wt w p + wt v p := by
  rw [wt_comm_point (w + v) p, wt_add_point, wt_comm_point p w, wt_comm_point p v]

theorem wt_neg_weight (w p : Point) : wt (-w) p = -wt w p := by
  rw [wt_comm_point (-w) p, wt_neg_point, wt_comm_point p w]

theorem wt_smul_weight (n : ℤ) (w p : Point) : wt (n • w) p = n * wt w p := by
  simp only [wt, Prod.smul_fst, Prod.smul_snd]
  simp only [zsmul_eq_mul, Int.cast_id]
  ring

theorem wt_oriented_pos {ι : Type*} {d : ι → Point} {w : Point}
    (hw : Admissible d w) (i : ι) : 0 < wt w (oriented d (signature d w) i) := by
  by_cases hp : 0 < wt w (d i)
  · simp [oriented, signature, hp]
  · have hn : wt w (d i) < 0 := lt_of_le_of_ne (le_of_not_gt hp) (hw i)
    simpa [oriented, signature, hp, wt_neg_point] using hn

/-- The equation of the line of direction `d` through the origin. -/
def Parallel (d p : Point) : Prop := d.1 * p.2 = d.2 * p.1

theorem parallel_zero (d : Point) : Parallel d 0 := by simp [Parallel]

theorem parallel_add {d p q : Point} (hp : Parallel d p) (hq : Parallel d q) :
    Parallel d (p + q) := by
  simp only [Parallel, Prod.fst_add, Prod.snd_add, mul_add] at *
  rw [hp, hq]

theorem parallel_sub {d p q : Point} (hp : Parallel d p) (hq : Parallel d q) :
    Parallel d (p - q) := by
  simp only [Parallel, Prod.fst_sub, Prod.snd_sub, mul_sub] at *
  rw [hp, hq]

theorem parallel_smul (d : Point) (n : ℤ) : Parallel d (n • d) := by
  simp only [Parallel, Prod.smul_fst, Prod.smul_snd]
  simp only [zsmul_eq_mul]
  ring

theorem parallel_neg_left {d p : Point} : Parallel (-d) p ↔ Parallel d p := by
  simp [Parallel]

theorem oriented_parallel {ι : Type*} (d : ι → Point) (σ : ι → Bool) (i : ι)
    (p : Point) : Parallel (oriented d σ i) p ↔ Parallel (d i) p := by
  unfold oriented
  split <;> simp [parallel_neg_left]

theorem parallel_iff_slope {d p : Point} (hd : d ≠ 0) (hp : p ≠ 0) :
    Parallel d p ↔ slope d = slope p := by
  have hz (v : Point) (hv : v ≠ 0) (hx : v.1 = 0) : v.2 ≠ 0 := by
    intro hy
    exact hv (Prod.ext hx hy)
  by_cases dx : d.1 = 0 <;> by_cases px : p.1 = 0
  · simp [slope, Parallel, dx, px]
  · simp [slope, Parallel, dx, px, hz d hd dx]
  · simp [slope, Parallel, dx, px, hz p hp px]
  · simp only [slope, dx, px, ite_false, Option.some.injEq, Parallel]
    have dxq : (d.1 : ℚ) ≠ 0 := by exact_mod_cast dx
    have pxq : (p.1 : ℚ) ≠ 0 := by exact_mod_cast px
    rw [div_eq_div_iff dxq pxq]
    rw [eq_comm, mul_comm (p.2 : ℚ) (d.1 : ℚ)]
    exact_mod_cast Iff.rfl

theorem parallel_transfer {d u p : Point} (hd : d ≠ 0) (hu : u ≠ 0)
    (hs : slope d = slope u) (hp : Parallel d p) : Parallel u p := by
  by_cases h : p = 0
  · simpa [h] using parallel_zero u
  · exact (parallel_iff_slope hu h).mpr (hs.symm.trans ((parallel_iff_slope hd h).mp hp))

theorem wt_self_pos {d : Point} (hd : d ≠ 0) : 0 < wt d d := by
  have hne : d.1 ≠ 0 ∨ d.2 ≠ 0 := by
    by_contra! h
    exact hd (Prod.ext h.1 h.2)
  have heq : wt d d = d.1 ^ 2 + d.2 ^ 2 := by unfold wt; ring
  rw [heq]
  rcases hne with hx | hy
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)

theorem wt_pos_iff_parallel {d w p : Point} (hd : 0 < wt w d) (hp : Parallel d p) :
    0 < wt d p ↔ 0 < wt w p := by
  have hnorm := wt_self_pos (show d ≠ 0 by
    rintro rfl
    simp [wt_zero_point] at hd)
  have heq : wt w d * wt d p = wt d d * wt w p := by
    unfold wt
    unfold Parallel at hp
    linear_combination (w.1 * d.2 - w.2 * d.1) * hp
  rw [← mul_pos_iff_of_pos_left hd, heq, mul_pos_iff_of_pos_left hnorm]

theorem wt_ne_zero_of_parallel {d w p : Point} (hd : wt w d ≠ 0)
    (hp : Parallel d p) (hne : p ≠ 0) : wt w p ≠ 0 := by
  intro hz
  have hx : p.1 * wt w d = d.1 * wt w p := by
    unfold wt
    unfold Parallel at hp
    linear_combination -w.2 * hp
  have hy : p.2 * wt w d = d.2 * wt w p := by
    unfold wt
    unfold Parallel at hp
    linear_combination w.1 * hp
  rw [hz, mul_zero, mul_eq_zero] at hx hy
  exact hne (Prod.ext (hx.resolve_right hd) (hy.resolve_right hd))

theorem along_parallel_sub {h : Laurent K} {d p q : Point} (hh : Along h d)
    (hp : p ∈ h.coeff.support) (hq : q ∈ h.coeff.support) : Parallel d (p - q) := by
  obtain ⟨a, ha⟩ := hh
  obtain ⟨k, rfl⟩ := ha p hp
  obtain ⟨l, rfl⟩ := ha q hq
  rw [add_sub_add_left_eq_sub, ← sub_smul]
  exact parallel_smul d (k - l)

theorem support_nonempty {h : Laurent K} (hn : h ≠ 0) : h.coeff.support.Nonempty := by
  by_contra he
  apply hn
  ext p
  exact Finsupp.notMem_support_iff.mp (fun hp => he ⟨p, hp⟩)

theorem minPoint_mem {h : Laurent K} (hn : h ≠ 0) (w : Point) :
    minPoint h w ∈ h.coeff.support := by
  rw [minPoint, dite_eq_left (support_nonempty hn)]
  exact (Finset.exists_min_image h.coeff.support (wt w) (support_nonempty hn)).choose_spec.1

theorem minPoint_le {h : Laurent K} (hn : h ≠ 0) (w : Point) {q : Point}
    (hq : q ∈ h.coeff.support) : wt w (minPoint h w) ≤ wt w q := by
  rw [minPoint, dite_eq_left (support_nonempty hn)]
  exact (Finset.exists_min_image h.coeff.support (wt w) (support_nonempty hn)).choose_spec.2 q hq

/-- A strict minimum of the weight on the support. -/
structure Initial (w : Point) (h : Laurent K) (p : Point) : Prop where
  mem : p ∈ h.coeff.support
  exposes : Exposes h.coeff.support p w

theorem Initial.unique {w : Point} {h : Laurent K} {p q : Point}
    (hp : Initial w h p) (hq : Initial w h q) : p = q := by
  by_contra hn
  exact (hp.exposes q hq.mem (Ne.symm hn)).not_gt (hq.exposes p hp.mem hn)

theorem initial_minPoint_of_diffs {h : Laurent K} {d w : Point} (hn : h ≠ 0)
    (hd : 0 < wt w d)
    (ha : ∀ p ∈ h.coeff.support, ∀ q ∈ h.coeff.support, Parallel d (p - q)) :
    Initial w h (minPoint h d) := by
  refine ⟨minPoint_mem hn d, ?_⟩
  intro q hq hne
  have hp := minPoint_mem hn d
  have hpar := ha q hq _ hp
  have hself := wt_self_pos (show d ≠ 0 by
    rintro rfl
    simp [wt_zero_point] at hd)
  have hpos : 0 < wt d (q - minPoint h d) := by
    exact lt_of_le_of_ne (by rw [wt_sub_point]; exact sub_nonneg.mpr (minPoint_le hn d hq))
      (wt_ne_zero_of_parallel hself.ne' hpar (sub_ne_zero.mpr hne)).symm
  have hpos' := (wt_pos_iff_parallel hd hpar).mp hpos
  rw [wt_sub_point] at hpos'
  exact sub_pos.mp hpos'

end TauNewton

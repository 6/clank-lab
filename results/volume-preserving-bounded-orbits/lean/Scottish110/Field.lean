import Scottish110.Frame
import Mathlib.Topology.LocallyFinite
import Mathlib.Algebra.BigOperators.Finprod

/-! The field on space, glued from one plug field `Y` in box coordinates `(x, s, t)`. -/

set_option linter.unusedSimpArgs false

open scoped ContDiff
open Set

namespace Scottish110

/-- Index of a box: the layer and the lattice point. -/
abbrev Idx := ℤ × (ℤ × ℤ)

/-- The plug field used in every box: height `1/100` over `Dom`, entry-exit relation `TR`. -/
abbrev IsPlug (Y : P → P) : Prop := Slab (1 / 100) Dom TR Y

lemma exists_plug : ∃ Y, IsPlug Y := by
  obtain ⟨H, Y, h⟩ := real_total
  have hl : 0 < 1 / 100 / H := div_pos (by norm_num) h.pos
  have := h.rescale hl
  rw [div_mul_cancel₀ _ h.pos.ne'] at this
  exact ⟨_, this⟩

/-- The closed box. -/
def Q : Set P := {w | -(1 / 100) ≤ w.1 ∧ w.1 ≤ 6 + 1 / 100 ∧ |w.2.1| ≤ 51 / 100 ∧
  0 ≤ w.2.2 ∧ w.2.2 ≤ 1 / 100}

/-- The open box. -/
def Qo : Set P := {w | -(1 / 100) < w.1 ∧ w.1 < 6 + 1 / 100 ∧ |w.2.1| < 51 / 100 ∧
  0 < w.2.2 ∧ w.2.2 < 1 / 100}

lemma Qo_subset : Qo ⊆ Q := fun _ h =>
  ⟨h.1.le, h.2.1.le, h.2.2.1.le, h.2.2.2.1.le, h.2.2.2.2.le⟩

lemma plug_out {Y : P → P} (hY : IsPlug Y) {w : P} (h : w ∉ Qo) : Y w = (0, 0, 1) := by
  apply hY.out
  by_contra hc; push Not at hc
  obtain ⟨⟨h1, h2, h3⟩, h4, h5⟩ := hc
  exact h ⟨h1, h2, by simp only [pl] at h3; linarith, h4, h5⟩

/-- Offsets of the layers along the base flow. -/
structure IsOffset (o : ℤ → ℝ) : Prop where
  bound : ∀ k, |o k| ≤ 2 / 100
  sep : ∀ k, 3 / 100 ≤ |o k - o (k + 1)|

/-- Box coordinates of a point of space. -/
noncomputable def chart (o : ℤ → ℝ) (i : Idx) (z : P) : P :=
  (z.1 - 6 * i.1, off z.1 (z.2.1 - i.2.1) (z.2.2 - i.2.2),
    prog z.1 (z.2.1 - i.2.1) (z.2.2 - i.2.2) - o i.1)

/-- The point of space with given box coordinates. -/
noncomputable def unchart (o : ℤ → ℝ) (i : Idx) (w : P) : P :=
  (w.1 + 6 * i.1,
    (w.2.2 + o i.1) * U1 (w.1 + 6 * i.1) - w.2.1 * V2 (w.1 + 6 * i.1) + i.2.1,
    (w.2.2 + o i.1) * U2 (w.1 + 6 * i.1) + w.2.1 * V1 (w.1 + 6 * i.1) + i.2.2)

/-- A plane vector from its offset and height. -/
lemma plane_eq (x a b : ℝ) : a = prog x a b * U1 x - off x a b * V2 x ∧
    b = prog x a b * U2 x + off x a b * V1 x := by
  have e := UV x
  rw [prog, off]
  constructor
  · linear_combination -a * e
  · linear_combination -b * e

lemma off_prog (x s T : ℝ) : off x (T * U1 x - s * V2 x) (T * U2 x + s * V1 x) = s ∧
    prog x (T * U1 x - s * V2 x) (T * U2 x + s * V1 x) = T := by
  have e := UV x
  rw [prog, off]
  constructor
  · linear_combination s * e
  · linear_combination T * e

lemma chart_unchart (o : ℤ → ℝ) (i : Idx) (w : P) : chart o i (unchart o i w) = w := by
  obtain ⟨h1, h2⟩ := off_prog (w.1 + 6 * i.1) w.2.1 (w.2.2 + o i.1)
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [chart, unchart, add_sub_cancel_right]
  · exact h1
  · rw [h2]; ring

lemma unchart_chart (o : ℤ → ℝ) (i : Idx) (z : P) : unchart o i (chart o i z) = z := by
  obtain ⟨h1, h2⟩ := plane_eq z.1 (z.2.1 - i.2.1) (z.2.2 - i.2.2)
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only [chart, unchart, sub_add_cancel]
  · linarith
  · linarith

lemma chart_inj {o : ℤ → ℝ} {i : Idx} {z z' : P} (h : chart o i z = chart o i z') : z = z' := by
  rw [← unchart_chart o i z, h, unchart_chart]

/-- The base field `(0, U x)`. -/
noncomputable def X₀ (z : P) : P := (0, U1 z.1, U2 z.1)

/-- Push-forward to space of a vector `v` at the box point with offset `s` and height `T`. -/
noncomputable def pushVec (x s T : ℝ) (v : P) : P :=
  (v.1, v.2.2 * U1 x - v.2.1 * V2 x + v.1 * (T * deriv U1 x - s * deriv V2 x),
    v.2.2 * U2 x + v.2.1 * V1 x + v.1 * (T * deriv U2 x + s * deriv V1 x))

/-- `Y` carried to the box `i`. -/
noncomputable def push (Y : P → P) (o : ℤ → ℝ) (i : Idx) (z : P) : P :=
  pushVec z.1 (chart o i z).2.1 ((chart o i z).2.2 + o i.1) (Y (chart o i z))

/-- The glued field. -/
noncomputable def X (Y : P → P) (o : ℤ → ℝ) (z : P) : P :=
  X₀ z + ∑ᶠ i, (push Y o i z - X₀ z)

/-- The box `i` in space. -/
def box (o : ℤ → ℝ) (i : Idx) : Set P := {z | chart o i z ∈ Q}

lemma push_eq_of_notMem {Y : P → P} (hY : IsPlug Y) {o : ℤ → ℝ} {i : Idx} {z : P}
    (h : chart o i z ∉ Qo) : push Y o i z = X₀ z := by
  simp [push, pushVec, X₀, plug_out hY h]

lemma dist_P_le {z z' : P} {r : ℝ} (h1 : |z.1 - z'.1| ≤ r) (h2 : |z.2.1 - z'.2.1| ≤ r)
    (h3 : |z.2.2 - z'.2.2| ≤ r) : dist z z' ≤ r := by
  rw [Prod.dist_eq, Prod.dist_eq, max_le_iff, max_le_iff]
  simpa [_root_.Real.dist_eq] using ⟨h1, h2, h3⟩

lemma mul_bd {p q c d : ℝ} (hp : |p| ≤ c) (hq : |q| ≤ d) : |p * q| ≤ c * d := by
  rw [abs_mul]; exact mul_le_mul hp hq (abs_nonneg _) ((abs_nonneg _).trans hp)

/-- Position in the plane relative to the lattice point, for a point of a box. -/
lemma box_plane {o : ℤ → ℝ} (ho : IsOffset o) {i : Idx} {z : P} (h : z ∈ box o i) :
    |z.2.1 - i.2.1| ≤ 2 ∧ |z.2.2 - i.2.2| ≤ 2 := by
  obtain ⟨-, -, h3, h4, h5⟩ := h
  simp only [chart] at h3 h4 h5
  obtain ⟨e1, e2⟩ := plane_eq z.1 (z.2.1 - i.2.1) (z.2.2 - i.2.2)
  obtain ⟨u1, u2, v1, v2⟩ := UV_bound z.1
  have hb := abs_le.1 (ho.bound i.1)
  have hT : |prog z.1 (z.2.1 - i.2.1) (z.2.2 - i.2.2)| ≤ 3 / 100 := by
    rw [abs_le]; constructor <;> linarith
  have m1 := abs_le.1 (mul_bd hT u1)
  have m2 := abs_le.1 (mul_bd hT u2)
  have m3 := abs_le.1 (mul_bd h3 v2)
  have m4 := abs_le.1 (mul_bd h3 v1)
  constructor
  · rw [abs_le]; constructor <;> linarith [e1]
  · rw [abs_le]; constructor <;> linarith [e2]

/-- The orbit of the base field through `z`. -/
noncomputable def line (z : P) (r : ℝ) : P := (z.1, z.2.1 + r * U1 z.1, z.2.2 + r * U2 z.1)

lemma line_zero (z : P) : line z 0 = z := by simp [line]

lemma line_line (z : P) (r r' : ℝ) : line (line z r) r' = line z (r + r') := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only [line] <;> ring

lemma chart_line (o : ℤ → ℝ) (i : Idx) (z : P) (r : ℝ) :
    chart o i (line z r) = ((chart o i z).1, (chart o i z).2.1, (chart o i z).2.2 + r) := by
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> simp only [chart, line, off, prog]
  · ring
  · linear_combination r * UV z.1

/-- Two boxes met by one line at nearby places are the same. -/
theorem line_sep {o : ℤ → ℝ} (ho : IsOffset o) {i j : Idx} {z : P} {r : ℝ} (hz : z ∈ box o i)
    (hz' : line z r ∈ box o j) (hr : |r| ≤ 1 / 200) : i = j := by
  have hz' : chart o j (line z r) ∈ Q := hz'
  rw [chart_line] at hz'
  obtain ⟨a1, a2, a3, a4, a5⟩ := hz
  obtain ⟨b1, b2, b3, b4, b5⟩ := hz'
  simp only [chart] at a1 a2 a3 a4 a5 b1 b2 b3 b4 b5
  rw [abs_le] at a3 b3 hr
  have o1 := abs_le.1 (ho.bound i.1)
  have o2 := abs_le.1 (ho.bound j.1)
  have e1 : loff z.1 (j.2 - i.2) = off z.1 (z.2.1 - i.2.1) (z.2.2 - i.2.2) -
      off z.1 (z.2.1 - j.2.1) (z.2.2 - j.2.2) := by
    simp only [loff, off, Prod.fst_sub, Prod.snd_sub]; push_cast; ring
  have e2 : lprog z.1 (j.2 - i.2) = prog z.1 (z.2.1 - i.2.1) (z.2.2 - i.2.2) -
      prog z.1 (z.2.1 - j.2.1) (z.2.2 - j.2.2) := by
    simp only [lprog, prog, Prod.fst_sub, Prod.snd_sub]; push_cast; ring
  have hq : i.2 = j.2 := by
    refine (sub_eq_zero.1 (gate_sep (x := z.1) (d := j.2 - i.2) ?_ ?_)).symm
    · rw [e1, abs_le]; constructor <;> linarith
    · rw [e2, abs_le]; constructor <;> linarith
  rw [hq] at a4 a5
  have hT : |o i.1 - o j.1| ≤ 2 / 100 := by rw [abs_le]; constructor <;> linarith
  have k1 : (i.1 : ℝ) < j.1 + 2 := by linarith
  have k2 : (j.1 : ℝ) < i.1 + 2 := by linarith
  have k1' : i.1 < j.1 + 2 := by exact_mod_cast k1
  have k2' : j.1 < i.1 + 2 := by exact_mod_cast k2
  have hk : i.1 = j.1 := by
    rcases (by omega : i.1 = j.1 ∨ j.1 = i.1 + 1 ∨ i.1 = j.1 + 1) with h | h | h
    · exact h
    · have := ho.sep i.1; rw [← h] at this; linarith
    · have := ho.sep j.1; rw [← h, abs_sub_comm] at this; linarith
  exact Prod.ext hk hq

lemma box_disj {o : ℤ → ℝ} (ho : IsOffset o) {i j : Idx} {z : P} (hz : z ∈ box o i)
    (hz' : z ∈ box o j) : i = j :=
  line_sep ho (r := 0) hz (by rwa [line_zero]) (by norm_num)

lemma chart_contDiff (o : ℤ → ℝ) (i : Idx) : ContDiff ℝ ∞ (chart o i) := by
  have := U1_smooth; have := U2_smooth; have := V1_smooth; have := V2_smooth
  unfold chart off prog; fun_prop

lemma isClosed_Q : IsClosed Q := by
  have e : Q = {w : P | -(1 / 100) ≤ w.1} ∩ ({w | w.1 ≤ 6 + 1 / 100} ∩
    ({w | |w.2.1| ≤ 51 / 100} ∩ ({w | 0 ≤ w.2.2} ∩ {w | w.2.2 ≤ 1 / 100}))) := rfl
  rw [e]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))) <;>
    exact isClosed_le (by fun_prop) (by fun_prop)

lemma isCompact_Q : IsCompact Q := by
  have : Q ⊆ Icc (-(1 / 100)) (6 + 1 / 100) ×ˢ (Icc (-(51 / 100)) (51 / 100) ×ˢ
      Icc 0 (1 / 100)) := fun w h => ⟨⟨h.1, h.2.1⟩, abs_le.1 h.2.2.1, h.2.2.2⟩
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).of_isClosed_subset isClosed_Q this

lemma box_closed (o : ℤ → ℝ) (i : Idx) : IsClosed (box o i) :=
  isClosed_Q.preimage (chart_contDiff o i).continuous

lemma int_near {a : ℝ} {n : ℤ} {c : ℝ} (h : |a - n| ≤ c) : n ∈ Icc ⌊a - c⌋ ⌈a + c⌉ := by
  rw [abs_le] at h
  constructor
  · exact Int.floor_le_iff.2 (by linarith)
  · exact Int.le_ceil_iff.2 (by linarith)

lemma box_locallyFinite {o : ℤ → ℝ} (ho : IsOffset o) : LocallyFinite (box o) := by
  intro z
  refine ⟨Metric.ball z 1, Metric.ball_mem_nhds z one_pos, ?_⟩
  refine Set.Finite.subset ((finite_Icc ⌊z.1 / 6 - 2⌋ ⌈z.1 / 6 + 2⌉ |>.prod
    ((finite_Icc ⌊z.2.1 - 8⌋ ⌈z.2.1 + 8⌉).prod (finite_Icc ⌊z.2.2 - 8⌋ ⌈z.2.2 + 8⌉)))) ?_
  rintro i ⟨w, hw, hd⟩
  rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff] at hd
  simp only [_root_.Real.dist_eq, abs_lt] at hd
  obtain ⟨d1, d2, d3⟩ := hd
  obtain ⟨p1, p2⟩ := box_plane ho hw
  rw [abs_le] at p1 p2
  have h1 := hw.1; have h2 := hw.2.1
  simp only [chart] at h1 h2
  refine ⟨?_, int_near ?_, int_near ?_⟩
  · -- the layer number, read off from six times it
    have := int_near (a := z.1 / 6) (n := i.1) (c := 2) (by rw [abs_le]; constructor <;> linarith)
    exact this
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-- Near any point at most one box is present. -/
lemma exists_local {o : ℤ → ℝ} (ho : IsOffset o) (z : P) :
    ∃ i : Idx, ∀ᶠ w in nhds z, ∀ j ≠ i, w ∉ box o j := by
  obtain ⟨i, hi⟩ : ∃ i, ∀ j ≠ i, z ∉ box o j := by
    by_cases h : ∃ i, z ∈ box o i
    · obtain ⟨i, hi⟩ := h
      exact ⟨i, fun j hj hj' => hj (box_disj ho hj' hi)⟩
    · push Not at h; exact ⟨0, fun j _ => h j⟩
  refine ⟨i, ?_⟩
  have hc : IsClosed (⋃ j : {j // j ≠ i}, box o j) :=
    ((box_locallyFinite ho).comp_injective Subtype.val_injective).isClosed_iUnion
      fun j => box_closed o j
  have hz : z ∈ (⋃ j : {j // j ≠ i}, box o j)ᶜ := by
    simp only [mem_compl_iff, mem_iUnion, not_exists]
    exact fun j => hi j j.2
  filter_upwards [hc.isOpen_compl.mem_nhds hz] with w hw j hj hj'
  exact hw (mem_iUnion.2 ⟨⟨j, hj⟩, hj'⟩)

lemma X_eq_push {Y : P → P} (hY : IsPlug Y) {o : ℤ → ℝ} {z : P} {i : Idx}
    (h : ∀ j ≠ i, z ∉ box o j) : X Y o z = push Y o i z := by
  rw [X, finsum_eq_single _ i]
  · abel
  · intro j hj
    rw [push_eq_of_notMem hY (fun h' => h j hj (Qo_subset h')), sub_self]

lemma X_eq_push_of_mem {Y : P → P} (hY : IsPlug Y) {o : ℤ → ℝ} (ho : IsOffset o) {z : P}
    {i : Idx} (h : z ∈ box o i) : X Y o z = push Y o i z :=
  X_eq_push hY fun _ hj hj' => hj (box_disj ho hj' h)

lemma X_eq_base {Y : P → P} (hY : IsPlug Y) {o : ℤ → ℝ} {z : P}
    (h : ∀ i, chart o i z ∉ Qo) : X Y o z = X₀ z := by
  rw [X, finsum_eq_zero_of_forall_eq_zero fun i => by rw [push_eq_of_notMem hY (h i), sub_self],
    add_zero]

lemma deriv_smooth {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (deriv f) :=
  (contDiff_infty_iff_deriv.1 h).2

lemma pushVec_contDiff : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × P => pushVec p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have := U1_smooth; have := U2_smooth; have := V1_smooth; have := V2_smooth
  have := deriv_smooth U1_smooth; have := deriv_smooth U2_smooth
  have := deriv_smooth V1_smooth; have := deriv_smooth V2_smooth
  unfold pushVec; fun_prop

lemma push_contDiff {Y : P → P} (hY : ContDiff ℝ ∞ Y) (o : ℤ → ℝ) (i : Idx) :
    ContDiff ℝ ∞ (push Y o i) := by
  have h1 := chart_contDiff o i
  have h2 : ContDiff ℝ ∞ fun z : P => ((z.1, (chart o i z).2.1, (chart o i z).2.2 + o i.1,
      Y (chart o i z)) : ℝ × ℝ × ℝ × P) := by
    have h3 : ContDiff ℝ ∞ fun z => Y (chart o i z) := hY.comp h1
    generalize chart o i = C at h1 h3
    fun_prop
  exact pushVec_contDiff.comp h2

theorem X_contDiff {Y : P → P} (hY : IsPlug Y) {o : ℤ → ℝ} (ho : IsOffset o) :
    ContDiff ℝ ∞ (X Y o) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  obtain ⟨i, hi⟩ := exists_local ho z
  refine (push_contDiff hY.smooth o i).contDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [hi] with w hw
  exact X_eq_push hY hw

lemma pushVec_ne_zero {x s T : ℝ} {v : P} (h : v ≠ 0) : pushVec x s T v ≠ 0 := by
  intro h0
  simp only [pushVec, Prod.mk_eq_zero] at h0
  obtain ⟨h1, h2, h3⟩ := h0
  rw [h1] at h2 h3
  apply h
  have e := UV x
  have a1 : v.2.1 = 0 := by linear_combination U1 x * h3 - U2 x * h2 - v.2.1 * e
  have a2 : v.2.2 = 0 := by linear_combination V1 x * h2 + V2 x * h3 - v.2.2 * e
  exact Prod.ext h1 (Prod.ext a1 a2)

theorem X_ne_zero {Y : P → P} (hY : IsPlug Y) {o : ℤ → ℝ}
    (ho : IsOffset o) (z : P) : X Y o z ≠ 0 := by
  obtain ⟨i, hi⟩ := exists_local ho z
  rw [X_eq_push hY hi.self_of_nhds]
  exact pushVec_ne_zero (hY.ne _)

lemma hasDeriv_of {f : ℝ → ℝ} (h : ContDiff ℝ ∞ f) (x : ℝ) : HasDerivAt f (deriv f x) x :=
  ((h.differentiable (by simp)) x).hasDerivAt

lemma UV_deriv (x : ℝ) : deriv U1 x * V1 x + U1 x * deriv V1 x +
    (deriv U2 x * V2 x + U2 x * deriv V2 x) = 0 := by
  have h := ((hasDeriv_of U1_smooth x).fun_mul (hasDeriv_of V1_smooth x)).fun_add
    ((hasDeriv_of U2_smooth x).fun_mul (hasDeriv_of V2_smooth x))
  simp only [UV] at h
  exact h.unique (hasDerivAt_const x (1 : ℝ))

/-- Orbits of `Y`, carried to space, follow the pushed field. -/
lemma unchart_hasDerivAt {Y : P → P} {o : ℤ → ℝ} {i : Idx} {ζ : ℝ → P} {t : ℝ}
    (h : HasDerivAt ζ (Y (ζ t)) t) :
    HasDerivAt (fun t => unchart o i (ζ t)) (push Y o i (unchart o i (ζ t))) t := by
  obtain ⟨h1, h2, h3⟩ := hasDerivAt_comps h
  rw [push, chart_unchart]
  have hx := h1.add_const (6 * (i.1 : ℝ))
  have c : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → HasDerivAt (fun t => f ((ζ t).1 + 6 * i.1))
      (deriv f ((ζ t).1 + 6 * i.1) * (Y (ζ t)).1) t := fun {f} hf =>
    (hasDeriv_of hf _).comp t hx
  have hT := h3.add_const (o i.1)
  have k2 := ((hT.fun_mul (c U1_smooth)).fun_sub (h2.fun_mul (c V2_smooth))).add_const (i.2.1 : ℝ)
  have k3 := ((hT.fun_mul (c U2_smooth)).fun_add (h2.fun_mul (c V1_smooth))).add_const (i.2.2 : ℝ)
  refine hasDerivAt_mk hx (k2.congr_deriv ?_) (k3.congr_deriv ?_) <;>
    simp only [pushVec, unchart] <;> ring

/-- The glued field is divergence free. -/
lemma push_div {Y : P → P} (hY : ContDiff ℝ ∞ Y) (o : ℤ → ℝ) (i : Idx) (z : P) :
    div (push Y o i) z = div Y (chart o i z) := by
  have hp : DifferentiableAt ℝ (push Y o i) z :=
    ((push_contDiff hY o i).differentiable (by simp)) z
  set w := chart o i z with hw
  set a := z.2.1 - i.2.1 with ha
  set b := z.2.2 - i.2.2 with hb
  set s := w.2.1 with hs
  set T := w.2.2 + o i.1 with hT
  have eT : T = prog z.1 a b := by rw [hT, hw, chart]; simp only; ring
  have es : s = off z.1 a b := rfl
  obtain ⟨ea, eb⟩ := plane_eq z.1 a b
  rw [← eT, ← es] at ea eb
  have e0 := UV z.1
  have e1 := UV_deriv z.1
  have id0 : ∀ x : ℝ, HasDerivAt (fun r : ℝ => x + r) 1 0 := fun x => by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add x
  have cs := fun {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) => shift_deriv (hasDeriv_of hf z.1)
  -- the chart along the three axes
  have x2 : HasDerivAt (fun r : ℝ => (chart o i (z.1 + r, z.2.1, z.2.2)).2.1)
      (deriv U1 z.1 * b - deriv U2 z.1 * a) 0 :=
    ((cs U1_smooth).mul_const b).fun_sub ((cs U2_smooth).mul_const a)
  have x3 : HasDerivAt (fun r : ℝ => (chart o i (z.1 + r, z.2.1, z.2.2)).2.2)
      (deriv V1 z.1 * a + deriv V2 z.1 * b) 0 :=
    (((cs V1_smooth).mul_const a).fun_add ((cs V2_smooth).mul_const b)).sub_const _
  have x1 : HasDerivAt (fun r : ℝ => (chart o i (z.1 + r, z.2.1, z.2.2)).1) 1 0 :=
    (id0 z.1).sub_const _
  have a2 : HasDerivAt (fun r : ℝ => (chart o i (z.1, z.2.1 + r, z.2.2)).2.1) (-U2 z.1) 0 :=
    ((((id0 z.2.1).sub_const (i.2.1 : ℝ)).const_mul (U2 z.1)).const_sub (U1 z.1 * b)).congr_deriv
      (by ring)
  have a3 : HasDerivAt (fun r : ℝ => (chart o i (z.1, z.2.1 + r, z.2.2)).2.2) (V1 z.1) 0 :=
    ((((id0 z.2.1).sub_const (i.2.1 : ℝ)).const_mul (V1 z.1)).add_const
      (V2 z.1 * b)).sub_const (o i.1) |>.congr_deriv (by ring)
  have b2 : HasDerivAt (fun r : ℝ => (chart o i (z.1, z.2.1, z.2.2 + r)).2.1) (U1 z.1) 0 :=
    ((((id0 z.2.2).sub_const (i.2.2 : ℝ)).const_mul (U1 z.1)).sub_const (U2 z.1 * a)).congr_deriv
      (by ring)
  have b3 : HasDerivAt (fun r : ℝ => (chart o i (z.1, z.2.1, z.2.2 + r)).2.2) (V2 z.1) 0 :=
    ((((id0 z.2.2).sub_const (i.2.2 : ℝ)).const_mul (V2 z.1)).const_add
      (V1 z.1 * a)).sub_const (o i.1) |>.congr_deriv (by ring)
  have A := along hY (c := fun r : ℝ => chart o i (z.1 + r, z.2.1, z.2.2)) (w := w)
    (c' := (1, deriv U1 z.1 * b - deriv U2 z.1 * a, deriv V1 z.1 * a + deriv V2 z.1 * b))
    (by simp [hw]) x1 x2 x3
  have B := along hY (c := fun r : ℝ => chart o i (z.1, z.2.1 + r, z.2.2)) (w := w)
    (c' := (0, -U2 z.1, V1 z.1)) (by simp [hw])
    (hasDerivAt_const (0 : ℝ) (z.1 - 6 * (i.1 : ℝ))) a2 a3
  have C := along hY (c := fun r : ℝ => chart o i (z.1, z.2.1, z.2.2 + r)) (w := w)
    (c' := (0, U1 z.1, V2 z.1)) (by simp [hw])
    (hasDerivAt_const (0 : ℝ) (z.1 - 6 * (i.1 : ℝ))) b2 b3
  obtain ⟨A1, -, -⟩ := hasDerivAt_comps A
  obtain ⟨B1, B2, B3⟩ := hasDerivAt_comps B
  obtain ⟨C1, C2, C3⟩ := hasDerivAt_comps C
  have D2 := ((B3.mul_const (U1 z.1)).fun_sub (B2.mul_const (V2 z.1))).fun_add
    (B1.fun_mul (((a3.add_const (o i.1)).mul_const (deriv U1 z.1)).fun_sub
      (a2.mul_const (deriv V2 z.1))))
  have D3 := ((C3.mul_const (U2 z.1)).fun_add (C2.mul_const (V1 z.1))).fun_add
    (C1.fun_mul (((b3.add_const (o i.1)).mul_const (deriv U2 z.1)).fun_add
      (b2.mul_const (deriv V1 z.1))))
  rw [div_eq hp A1 D2 D3, div]
  simp only [add_zero, ← hw, ← hs, ← hT, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  generalize fderiv ℝ Y w (1, 0, 0) = L1
  generalize fderiv ℝ Y w (0, 1, 0) = L2
  generalize fderiv ℝ Y w (0, 0, 1) = L3
  linear_combination (L3.2.2 + L2.2.1) * e0 + (Y w).1 * e1 +
    L2.1 * (deriv U1 z.1 * eb - deriv U2 z.1 * ea + s * e1) +
    L3.1 * (deriv V1 z.1 * ea + deriv V2 z.1 * eb + T * e1)

theorem X_div {Y : P → P} (hY : IsPlug Y) {o : ℤ → ℝ}
    (ho : IsOffset o) (z : P) : div (X Y o) z = 0 := by
  obtain ⟨i, hi⟩ := exists_local ho z
  have : X Y o =ᶠ[nhds z] push Y o i := by
    filter_upwards [hi] with w hw
    exact X_eq_push hY hw
  rw [div, this.fderiv_eq, ← div, push_div hY.smooth, hY.div]

lemma deriv_per {f : ℝ → ℝ} (h : ∀ x (j : ℤ), f (x - 6 * j) = f x) (x : ℝ) (j : ℤ) :
    deriv f (x - 6 * j) = deriv f x := by
  rw [← deriv_comp_sub_const]; congr 1; funext y; exact h y j

theorem X_bounded {Y : P → P} (hY : IsPlug Y) {o : ℤ → ℝ} (ho : IsOffset o) :
    ∃ M, ∀ z, ‖X Y o z‖ ≤ M := by
  have hc : Continuous fun p : P × ℝ => pushVec p.1.1 p.1.2.1 (p.1.2.2 + p.2) (Y p.1) := by
    have h1 := pushVec_contDiff.continuous
    have h2 := hY.smooth.continuous
    exact h1.comp (f := fun p : P × ℝ => ((p.1.1, p.1.2.1, p.1.2.2 + p.2, Y p.1) :
      ℝ × ℝ × ℝ × P)) (by fun_prop)
  obtain ⟨m, hm⟩ := (isCompact_Q.prod (isCompact_Icc (a := -(2 / 100 : ℝ)) (b := 2 / 100)))
    |>.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 2 m, fun z => ?_⟩
  by_cases h : ∃ i, z ∈ box o i
  · obtain ⟨i, hi⟩ := h
    refine le_trans ?_ (le_max_right _ _)
    have := hm (chart o i z, o i.1) ⟨hi, abs_le.1 (ho.bound i.1)⟩
    rw [X_eq_push_of_mem hY ho hi, push]
    have e : (chart o i z).1 = z.1 - 6 * i.1 := rfl
    simp only [pushVec, e, U1_per, U2_per, V1_per, V2_per, deriv_per U1_per, deriv_per U2_per,
      deriv_per V1_per, deriv_per V2_per] at this ⊢
    exact this
  · push Not at h
    rw [X_eq_base hY fun i hi => h i (Qo_subset hi)]
    refine le_trans ?_ (le_max_left _ _)
    obtain ⟨u1, u2, -, -⟩ := UV_bound z.1
    simp only [X₀, Prod.norm_mk, norm_zero, _root_.Real.norm_eq_abs]
    exact max_le zero_le_two (max_le u1 u2)

end Scottish110

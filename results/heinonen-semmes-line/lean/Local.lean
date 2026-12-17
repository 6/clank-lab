import Dimension
import Mathlib.MeasureTheory.Measure.Real

/- Local marked-pair construction for the linear-growth case.
   All separation hypotheses are on sets inside one region. -/
open MeasureTheory Metric
namespace LineCase
universe u

variable {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The narrow slab inside a single region. -/
def LocalSlab (f : X → ℝ) (U : Set X) (t w : ℝ) : Set X :=
  {x | x ∈ U ∧ t-w ≤ f x ∧ f x ≤ t+w}

/-- A narrow component can be supplied by its separation property. -/
def SlabPart (S C : Set X) (w : ℝ) : Prop :=
  C ⊆ S ∧ ∀ x ∈ C, ∀ y ∈ S, y ∉ C → w ≤ dist x y

/-- A local increment is zero or can be charged to a remote measurable set. -/
def LocalCharge (μ : Measure X) (f : X → ℝ) (U : Set X)
    (s K d : ℝ) (u v : X) (q : ℝ) : Prop :=
  q = 0 ∨ ∃ B : Set X, MeasurableSet B ∧ B ⊆ U ∧
    (∀ z ∈ B, d ≤ dist u z) ∧
    s * |q| ≤ K * μ.real (B ∩ {z | f z ∈ Set.uIcc (f u) (f v)})

/-- A transition in one projected interval, controlled on an evaluation set. -/
structure LocalTransition (μ : Measure X) (f : X → ℝ) (U E : Set X)
    (s K d l h : ℝ) where
  val : ℝ → ℝ
  bounds : ∀ a, 0 ≤ val a ∧ val a ≤ 1
  zero : ∀ a, a ≤ l → val a = 0
  one : ∀ a, h ≤ a → val a = 1
  charge : ∀ u ∈ E, ∀ v ∈ E, dist u v < d →
    LocalCharge μ f U s K d u v (val (f u) - val (f v))

/-- A profile for two distinguished separated parts. The central labels
    may be exchanged. The end labels are fixed throughout the space. -/
structure LocalProfileSpec (μ : Measure X) (f : X → ℝ) (U C D : Set X)
    (s K d t w e : ℝ) (p : X → ℝ) (J : ℝ) : Prop where
  jump : J = 0 ∨ J = 1
  bounds : ∀ x, 0 ≤ p x ∧ p x ≤ 1
  left : ∀ x, f x ≤ t-w → p x = 0
  right : ∀ x, t+w ≤ f x → p x = J
  central :
    ((∀ x ∈ C, |f x-t| ≤ e → p x = 0) ∧
     (∀ x ∈ D, |f x-t| ≤ e → p x = 1)) ∨
    ((∀ x ∈ C, |f x-t| ≤ e → p x = 1) ∧
     (∀ x ∈ D, |f x-t| ≤ e → p x = 0))
  control : ∀ u ∈ U, ∀ v ∈ U, dist u v < d →
    LocalCharge μ f U s K d u v (p u-p v)

variable {μ : Measure X} {f : X → ℝ} {U C D E : Set X}
variable {s K d t w e : ℝ}

omit [MeasurableSpace X] [BorelSpace X] in
private theorem proj_close (lip : ∀ x y, dist (f x) (f y) ≤ dist x y)
    {x y : X} {r : ℝ} (h : dist x y < r) :
    -r < f x-f y ∧ f x-f y < r := by
  apply abs_lt.mp
  rw [← Real.dist_eq]
  exact (lip x y).trans_lt h

omit [MetricSpace X] [BorelSpace X] in
private theorem raw_diff {B : Set X} (hB : μ B ≠ ⊤) (a b : ℝ) :
    |μ.real (B ∩ {z | f z ≤ a}) - μ.real (B ∩ {z | f z ≤ b})| ≤
      μ.real (B ∩ {z | f z ∈ Set.uIcc a b}) := by
  have ordered (a b : ℝ) (hab : a ≤ b) :
      μ.real (B ∩ {z | f z ≤ b}) - μ.real (B ∩ {z | f z ≤ a}) ≤
        μ.real (B ∩ {z | f z ∈ Set.Icc a b}) := by
    let S := B ∩ {z | f z ≤ a}
    let T := B ∩ {z | f z ∈ Set.Icc a b}
    have sub : B ∩ {z | f z ≤ b} ⊆ S ∪ T := by
      intro x hx
      rcases hx with ⟨hx, hx'⟩
      by_cases h : f x ≤ a
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, le_of_not_ge h, hx'⟩
    have hfin : μ (S ∪ T) ≠ ⊤ :=
      measure_ne_top_of_subset (Set.union_subset Set.inter_subset_left Set.inter_subset_left) hB
    have h := (measureReal_mono sub hfin).trans (measureReal_union_le S T)
    change μ.real (B ∩ {z | f z ≤ b}) ≤
      μ.real (B ∩ {z | f z ≤ a}) + μ.real (B ∩ {z | f z ∈ Set.Icc a b}) at h
    linarith
  have mono : Monotone (fun a : ℝ => μ.real (B ∩ {z | f z ≤ a})) := by
    intro a b hab
    apply measureReal_mono _ (measure_ne_top_of_subset Set.inter_subset_left hB)
    exact fun x hx => ⟨hx.1, hx.2.trans hab⟩
  rcases le_total a b with hab | hba
  · rw [Set.uIcc_of_le hab, abs_of_nonpos (sub_nonpos.mpr (mono hab))]
    linarith [ordered a b hab]
  · rw [Set.uIcc_comm, Set.uIcc_of_le hba, abs_of_nonneg (sub_nonneg.mpr (mono hba))]
    exact ordered b a hba

/-- The normalized cumulative mass of a remote ball (or other finite set). -/
private noncomputable def distributionTransition {B : Set X} {l h : ℝ}
    (hB : MeasurableSet B) (hBU : B ⊆ U) (hfin : μ B ≠ ⊤)
    (hm : 0 < μ.real B) (hK : 0 ≤ K) (hcoeff : s ≤ K * μ.real B)
    (support : ∀ z ∈ B, l < f z ∧ f z ≤ h)
    (remote : ∀ u ∈ E, ∀ z ∈ B, d ≤ dist u z) :
    LocalTransition μ f U E s K d l h where
  val := fun a => μ.real (B ∩ {z | f z ≤ a}) / μ.real B
  bounds := by
    intro a
    exact ⟨div_nonneg measureReal_nonneg hm.le,
      (div_le_iff₀ hm).mpr (by simpa using measureReal_mono Set.inter_subset_left hfin)⟩
  zero := by
    intro a ha
    have he : B ∩ {z | f z ≤ a} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact (not_lt_of_ge (hz.2.trans ha)) (support z hz.1).1
    simp [he]
  one := by
    intro a ha
    have he : B ∩ {z | f z ≤ a} = B :=
      Set.inter_eq_left.mpr (fun z hz => (support z hz).2.trans ha)
    simp [he, hm.ne']
  charge := by
    intro u hu v _ _
    right
    refine ⟨B, hB, hBU, remote u hu, ?_⟩
    let m := μ.real B
    let diff := μ.real (B ∩ {z | f z ≤ f u}) / m -
      μ.real (B ∩ {z | f z ≤ f v}) / m
    have hdiff : m * |diff| ≤ μ.real (B ∩ {z | f z ∈ Set.uIcc (f u) (f v)}) := by
      dsimp only [diff]
      rw [← sub_div, abs_div, abs_of_nonneg hm.le, mul_comm m, div_mul_cancel₀ _ hm.ne']
      exact raw_diff hfin (f u) (f v)
    change s * |diff| ≤ _
    calc
      s * |diff| ≤ (K * m) * |diff| :=
        mul_le_mul_of_nonneg_right hcoeff (abs_nonneg _)
      _ = K * (m * |diff|) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hdiff hK


/-- Explicit two-sided linear growth at radii strictly below the event scale.
    This accommodates the top scale at the ambient diameter. -/
def LocalGrowthAt (μ : Measure X) (A s : ℝ) : Prop :=
  ∀ x : X, ∀ r : ℝ, 0 < r → r < s →
    ENNReal.ofReal (r/A) ≤ μ (ball x r) ∧ μ (ball x r) ≤ ENNReal.ofReal (A*r)

private structure LocalGeometry (μ : Measure X) (f : X → ℝ) (U : Set X)
    (A W s K d t w e : ℝ) : Prop where
  lip : ∀ x y, dist (f x) (f y) ≤ dist x y
  thick : ∀ x ∈ LocalSlab f U t w, ball x w ⊆ U
  Apos : 0 < A
  Wpos : 0 < W
  spos : 0 < s
  dpos : 0 < d
  width : 32*d < w
  wlt : w < s
  esmall : e < d
  massSmall : 64*A*W*d < w
  growth : LocalGrowthAt μ A s
  cover : CoverMass μ f 1 W
  Knonneg : 0 ≤ K
  coeff : s ≤ K * (d/A)

variable {A W : ℝ}
variable (H : LocalGeometry μ f U A W s K d t w e)

include H in
omit [BorelSpace X] in
private theorem ball_in_part (hC : SlabPart (LocalSlab f U t w) C w)
    {x : X} (hx : x ∈ C) {r : ℝ} (hr : r ≤ w)
    (hl : t-w+r ≤ f x) (hh : f x ≤ t+w-r) :
    ball x r ⊆ C := by
  intro z hz
  have hzdist := mem_ball.mp hz
  have hp := proj_close H.lip hzdist
  have hzS : z ∈ LocalSlab f U t w := ⟨
    H.thick x (hC.1 hx) (mem_ball.mpr (hzdist.trans_le hr)),
    by linarith [hp.1], by linarith [hp.2]⟩
  by_contra hn
  have hsep := hC.2 x hx z hzS hn
  rw [dist_comm] at hsep
  exact (not_lt_of_ge (hr.trans hsep)) hzdist

private def LeftMarked (f : X → ℝ) (C : Set X) (t w d : ℝ) : Prop :=
  ∃ z ∈ C, t-w/2 ≤ f z ∧ f z ≤ t-4*d

private def RightMarked (f : X → ℝ) (C : Set X) (t w d : ℝ) : Prop :=
  ∃ z ∈ C, t+4*d ≤ f z ∧ f z ≤ t+w/2

include H in
omit [BorelSpace X] in
private theorem has_mark (hC : SlabPart (LocalSlab f U t w) C w)
    {x : X} (hx : x ∈ C) (hgap : |f x-t| ≤ e) :
    LeftMarked f C t w d ∨ RightMarked f C t w d := by
  by_contra hn
  have hg := abs_le.mp hgap
  have hw := H.width
  have hd := H.dpos
  have he := H.esmall
  have hsubC : ball x (w/4) ⊆ C :=
    ball_in_part H hC hx (by linarith) (by linarith [hg.1]) (by linarith [hg.2])
  have hsub : ball x (w/4) ⊆ f ⁻¹' closedBall t (4*d) := by
    intro z hz
    have hp := proj_close H.lip (mem_ball.mp hz)
    have hzC := hsubC hz
    have hlo : t-w/2 ≤ f z := by linarith [hp.1, hg.1]
    have hhi : f z ≤ t+w/2 := by linarith [hp.2, hg.2]
    have hleft : t-4*d < f z := by
      by_contra h
      exact hn (Or.inl ⟨z, hzC, hlo, le_of_not_gt h⟩)
    have hright : f z < t+4*d := by
      by_contra h
      exact hn (Or.inr ⟨z, hzC, le_of_not_gt h, hhi⟩)
    change dist (f z) t ≤ 4*d
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have hlo := (H.growth x (w/4) (by linarith) (by linarith [H.wlt])).1
  have hhi := H.cover t (4*d) (by positivity)
  rw [Real.rpow_one] at hhi
  have hmass : w/4/A ≤ W*(4*d) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg H.Wpos.le (by linarith))).mp (hlo.trans ((measure_mono hsub).trans hhi))
  have hmass' := (div_le_iff₀ H.Apos).mp hmass
  have hprod : 0 ≤ A*W*d := by
    exact mul_nonneg (mul_nonneg H.Apos.le H.Wpos.le) hd.le
  nlinarith [H.massSmall]

omit [MeasurableSpace X] [BorelSpace X] in
private theorem remote_of_part {S : Set X} (hD : SlabPart S D w)
    (hE : E ⊆ S \ D) {u z : X} (hu : u ∈ E) (hz : z ∈ D) :
    w ≤ dist u z := by
  rw [dist_comm]
  exact hD.2 z hz u (hE hu).1 (hE hu).2

/- Build a transition from a marked ball in a different separated part. -/
include H in
private theorem marked_transition (hD : SlabPart (LocalSlab f U t w) D w)
    (hE : E ⊆ LocalSlab f U t w \ D) {z : X} (hz : z ∈ D)
    {l h : ℝ} (hlo : t-w+d ≤ f z) (hhi : f z ≤ t+w-d)
    (hl : l+d ≤ f z) (hh : f z ≤ h-d) :
    Nonempty (LocalTransition μ f U E s K d l h) := by
  have hdw : d ≤ w := by linarith [H.dpos, H.width]
  have hds : d < s := by linarith [H.dpos, H.width, H.wlt]
  let B := ball z d
  have hBD : B ⊆ D := ball_in_part H hD hz hdw hlo hhi
  have hBU : B ⊆ U := fun _ hx => (hD.1 (hBD hx)).1
  obtain ⟨hloB, hhiB⟩ := H.growth z d H.dpos hds
  have hfin : μ B ≠ ⊤ := (hhiB.trans_lt ENNReal.ofReal_lt_top).ne
  have hm : d/A ≤ μ.real B := by
    have hh := ENNReal.toReal_mono hfin hloB
    rw [ENNReal.toReal_ofReal (div_nonneg H.dpos.le H.Apos.le)] at hh
    exact hh
  refine ⟨distributionTransition (B := B) isOpen_ball.measurableSet hBU hfin
    ((div_pos H.dpos H.Apos).trans_le hm) H.Knonneg
    (H.coeff.trans (mul_le_mul_of_nonneg_left hm H.Knonneg)) ?_ ?_⟩
  · intro x hx
    have hp := proj_close H.lip (mem_ball.mp hx)
    constructor <;> linarith [hp.1, hp.2]
  · intro u hu x hx
    exact hdw.trans (remote_of_part hD hE hu (hBD hx))

private abbrev LeftTransition (μ : Measure X) (f : X → ℝ) (U E : Set X)
    (s K d t w : ℝ) :=
  LocalTransition μ f U E s K d (t-(w/2+d)) (t-3*d)

private abbrev RightTransition (μ : Measure X) (f : X → ℝ) (U E : Set X)
    (s K d t w : ℝ) :=
  LocalTransition μ f U E s K d (t+3*d) (t+(w/2+d))

include H in
private theorem left_of_mark (hD : SlabPart (LocalSlab f U t w) D w)
    (hE : E ⊆ LocalSlab f U t w \ D) (hm : LeftMarked f D t w d) :
    Nonempty (LeftTransition μ f U E s K d t w) := by
  obtain ⟨z, hz, hlo, hhi⟩ := hm
  have hd := H.dpos
  have hw := H.width
  exact marked_transition H hD hE hz (by linarith) (by linarith) (by linarith) (by linarith)

include H in
private theorem right_of_mark (hD : SlabPart (LocalSlab f U t w) D w)
    (hE : E ⊆ LocalSlab f U t w \ D) (hm : RightMarked f D t w d) :
    Nonempty (RightTransition μ f U E s K d t w) := by
  obtain ⟨z, hz, hlo, hhi⟩ := hm
  have hd := H.dpos
  have hw := H.width
  exact marked_transition H hD hE hz (by linarith) (by linarith) (by linarith) (by linarith)


/- A linear transition across a closed interval containing no evaluation
   points. Close pairs cannot cross the interval of length d. -/
private noncomputable def emptyTransition {l h k : ℝ}
    (lip : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (hd : 0 < d) (hl : l ≤ k) (hh : k+d ≤ h)
    (empty : ∀ x ∈ E, ¬(k ≤ f x ∧ f x ≤ k+d)) :
    LocalTransition μ f U E s K d l h := by
  let P : ℝ → ℝ := fun a => min 1 (max 0 ((a-k)/d))
  have hz (a : ℝ) (ha : a ≤ k) : P a = 0 := by
    have h : (a-k)/d ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) hd.le
    simp [P, max_eq_left h]
  have ho (a : ℝ) (ha : k+d ≤ a) : P a = 1 := by
    have h : 1 ≤ (a-k)/d := (le_div_iff₀ hd).mpr (by linarith)
    exact min_eq_left (h.trans (le_max_right _ _))
  refine ⟨P, ?_, fun a ha => hz a (ha.trans hl),
    fun a ha => ho a (hh.trans ha), ?_⟩
  · intro a
    exact ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
  · intro u hu v hv huv
    have hs (x : X) (hx : x ∈ E) : f x < k ∨ k+d < f x := by
      by_contra hn
      push Not at hn
      exact empty x hx hn
    have hp := proj_close lip huv
    left
    rcases hs u hu with h | h <;> rcases hs v hv with h' | h'
    · rw [hz _ h.le, hz _ h'.le, sub_self]
    · exfalso
      linarith [hp.1]
    · exfalso
      linarith [hp.2]
    · rw [ho _ h.le, ho _ h'.le, sub_self]

include H in
omit [BorelSpace X] in
private theorem left_of_empty (hn : ¬ LeftMarked f C t w d) :
    Nonempty (LeftTransition μ f U C s K d t w) := by
  have hd := H.dpos
  have hw := H.width
  refine ⟨emptyTransition (k := t-6*d) H.lip hd (by linarith) (by linarith) ?_⟩
  intro x hx h
  exact hn ⟨x, hx, by linarith [h.1], by linarith [h.2]⟩

include H in
omit [BorelSpace X] in
private theorem right_of_empty (hn : ¬ RightMarked f C t w d) :
    Nonempty (RightTransition μ f U C s K d t w) := by
  have hd := H.dpos
  have hw := H.width
  refine ⟨emptyTransition (k := t+5*d) H.lip hd (by linarith) (by linarith) ?_⟩
  intro x hx h
  exact hn ⟨x, hx, by linarith [h.1], by linarith [h.2]⟩

/- A close pair either stays in the narrow slab or is in the flat
   end region of every left/right transition. -/
include H in
omit [BorelSpace X] in
private theorem close_slab_or_ends {u v : X} (hu : u ∈ U) (hv : v ∈ U)
    (huv : dist u v < d) :
    (u ∈ LocalSlab f U t w ∧ v ∈ LocalSlab f U t w) ∨
    (f u ≤ t-(w/2+d) ∧ f v ≤ t-(w/2+d)) ∨
    (t+(w/2+d) ≤ f u ∧ t+(w/2+d) ≤ f v) := by
  have hw := H.width
  have hd := H.dpos
  have outside (x y : X) (hx : x ∈ U) (hn : x ∉ LocalSlab f U t w)
      (hxy : dist x y < d) :
      (f x ≤ t-(w/2+d) ∧ f y ≤ t-(w/2+d)) ∨
      (t+(w/2+d) ≤ f x ∧ t+(w/2+d) ≤ f y) := by
    have hp := proj_close H.lip hxy
    by_cases hl : f x < t-w
    · left
      constructor <;> linarith [hp.1, hp.2]
    · have hh : t+w < f x := by
        by_contra hh
        exact hn ⟨hx, le_of_not_gt hl, le_of_not_gt hh⟩
      right
      constructor <;> linarith [hp.1, hp.2]
  by_cases hu' : u ∈ LocalSlab f U t w
  · by_cases hv' : v ∈ LocalSlab f U t w
    · exact Or.inl ⟨hu', hv'⟩
    · rw [dist_comm] at huv
      rcases outside v u hv hv' huv with h | h
      · exact Or.inr (Or.inl ⟨h.2, h.1⟩)
      · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
  · exact Or.inr (outside u v hu hu' huv)

omit [MeasurableSpace X] [BorelSpace X] in
private theorem same_part {S : Set X} (hC : SlabPart S C w)
    {u v : X} (hu : u ∈ S) (hv : v ∈ S)
    (huv : dist u v < d) (hdw : d ≤ w) : u ∈ C ↔ v ∈ C := by
  constructor
  · intro huC
    by_contra hvC
    exact (not_lt_of_ge (hdw.trans (hC.2 u huC v hv hvC))) huv
  · intro hvC
    by_contra huC
    rw [dist_comm] at huv
    exact (not_lt_of_ge (hdw.trans (hC.2 v hvC u hu huC))) huv

omit [MeasurableSpace X] [BorelSpace X] in
private theorem part_complement {S : Set X} (hC : SlabPart S C w)
    (disj : Disjoint C D) : C ⊆ S \ D :=
  fun _ hx => ⟨hC.1 hx, fun hd => Set.disjoint_left.mp disj hx hd⟩

omit [BorelSpace X] in
private theorem LocalCharge.neg {u v : X} {q : ℝ}
    (hq : LocalCharge μ f U s K d u v q) :
    LocalCharge μ f U s K d u v (-q) := by
  rcases hq with h | ⟨B,hB,hBU,hremote,hcharge⟩
  · exact Or.inl (by simp [h])
  · exact Or.inr ⟨B,hB,hBU,hremote,by simpa only [abs_neg] using hcharge⟩

omit [BorelSpace X] in
private theorem LocalProfileSpec.swap {p : X → ℝ} {J : ℝ}
    (h : LocalProfileSpec μ f U C D s K d t w e p J) :
    LocalProfileSpec μ f U D C s K d t w e p J := by
  refine ⟨h.jump, h.bounds, h.left, h.right, ?_, h.control⟩
  rcases h.central with h | h
  · exact Or.inr ⟨h.2, h.1⟩
  · exact Or.inl ⟨h.2, h.1⟩


/- A bump in C, using two transitions controlled on C. -/
include H in
omit [BorelSpace X] in
private theorem bump (hC : SlabPart (LocalSlab f U t w) C w)
    (disj : Disjoint C D)
    (L : LeftTransition μ f U C s K d t w)
    (R : RightTransition μ f U C s K d t w) :
    ∃ p J, LocalProfileSpec μ f U C D s K d t w e p J := by
  classical
  let p : X → ℝ := fun x => if x ∈ C then L.val (f x) - R.val (f x) else 0
  have hd := H.dpos
  have hw := H.width
  have he := H.esmall
  have hdw : d ≤ w := by linarith
  have hz (x : X) (hx : f x ≤ t-(w/2+d)) : p x = 0 := by
    have hL := L.zero (f x) hx
    have hR := R.zero (f x) (by linarith)
    simp [p, hL, hR]
  have ho (x : X) (hx : t+(w/2+d) ≤ f x) : p x = 0 := by
    have hL := L.one (f x) (by linarith)
    have hR := R.one (f x) hx
    simp [p, hL, hR]
  refine ⟨p, 0, ⟨Or.inl rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    by_cases hx : x ∈ C
    · simp only [p, ite_eq_left hx]
      by_cases hl : f x ≤ t+3*d
      · rw [R.zero _ hl, sub_zero]
        exact L.bounds _
      · rw [L.one _ (by linarith)]
        obtain ⟨h₀,h₁⟩ := R.bounds (f x)
        constructor <;> linarith
    · simp [p, hx]
  · intro x hx
    exact hz x (by linarith)
  · intro x hx
    exact ho x (by linarith)
  · right
    constructor
    · intro x hx hxc
      have hg := abs_le.mp hxc
      have hL := L.one (f x) (by linarith [hg.1])
      have hR := R.zero (f x) (by linarith [hg.2])
      simp [p, hx, hL, hR]
    · intro x hx _
      have hnot : x ∉ C := fun hc => Set.disjoint_left.mp disj hc hx
      simp [p, hnot]
  · intro u hu v hv huv
    rcases close_slab_or_ends H hu hv huv with ⟨hu',hv'⟩ | ⟨hu',hv'⟩ | ⟨hu',hv'⟩
    · have same := same_part hC hu' hv' huv hdw
      by_cases huC : u ∈ C
      · have hvC := same.mp huC
        simp only [p, ite_eq_left huC, ite_eq_left hvC]
        by_cases hr : R.val (f u) = R.val (f v)
        · have eqdiff : L.val (f u) - R.val (f u) - (L.val (f v) - R.val (f v)) =
              L.val (f u) - L.val (f v) := by rw [hr]; ring
          rw [eqdiff]
          exact L.charge u huC v hvC huv
        · have hp := proj_close H.lip huv
          have hl : L.val (f u) = L.val (f v) := by
            by_cases hu0 : f u ≤ t+3*d
            · by_cases hv0 : f v ≤ t+3*d
              · exact False.elim (hr (by rw [R.zero _ hu0, R.zero _ hv0]))
              · rw [L.one _ (by linarith [hp.1]), L.one _ (by linarith)]
            · rw [L.one _ (by linarith), L.one _ (by linarith [hp.2])]
          have eqdiff : L.val (f u) - R.val (f u) - (L.val (f v) - R.val (f v)) =
              -(R.val (f u) - R.val (f v)) := by rw [hl]; ring
          rw [eqdiff]
          exact LocalCharge.neg (R.charge u huC v hvC huv)
      · have hvC : v ∉ C := fun h => huC (same.mpr h)
        exact Or.inl (by simp [p, huC, hvC])
    · exact Or.inl (by rw [hz u hu', hz v hv', sub_self])
    · exact Or.inl (by rw [ho u hu', ho v hv', sub_self])

/- For opposite marks, points in C transition on the right, and all
   remaining points transition on the left. -/
include H in
omit [BorelSpace X] in
private theorem opposite (hC : SlabPart (LocalSlab f U t w) C w)
    (disj : Disjoint C D)
    (R : RightTransition μ f U C s K d t w)
    (L : LeftTransition μ f U (LocalSlab f U t w \ C) s K d t w) :
    ∃ p J, LocalProfileSpec μ f U C D s K d t w e p J := by
  classical
  let p : X → ℝ := fun x => if x ∈ C then R.val (f x) else L.val (f x)
  have hd := H.dpos
  have hw := H.width
  have he := H.esmall
  have hdw : d ≤ w := by linarith
  have hz (x : X) (hx : f x ≤ t-(w/2+d)) : p x = 0 := by
    have hL := L.zero (f x) hx
    have hR := R.zero (f x) (by linarith)
    simp [p, hL, hR]
  have ho (x : X) (hx : t+(w/2+d) ≤ f x) : p x = 1 := by
    have hL := L.one (f x) (by linarith)
    have hR := R.one (f x) hx
    simp [p, hL, hR]
  refine ⟨p, 1, ⟨Or.inr rfl, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    by_cases hx : x ∈ C
    · simpa only [p, ite_eq_left hx] using R.bounds (f x)
    · simpa only [p, ite_eq_right hx] using L.bounds (f x)
  · intro x hx
    exact hz x (by linarith)
  · intro x hx
    exact ho x (by linarith)
  · left
    constructor
    · intro x hx hxgap
      have hg := abs_le.mp hxgap
      have hR := R.zero (f x) (by linarith [hg.2])
      simp [p, hx, hR]
    · intro x hx hxgap
      have hnot : x ∉ C := fun hc => Set.disjoint_left.mp disj hc hx
      have hg := abs_le.mp hxgap
      have hL := L.one (f x) (by linarith [hg.1])
      simp [p, hnot, hL]
  · intro u hu v hv huv
    rcases close_slab_or_ends H hu hv huv with ⟨hu',hv'⟩ | ⟨hu',hv'⟩ | ⟨hu',hv'⟩
    · have same := same_part hC hu' hv' huv hdw
      by_cases huC : u ∈ C
      · have hvC := same.mp huC
        simpa only [p, ite_eq_left huC, ite_eq_left hvC] using R.charge u huC v hvC huv
      · have hvC : v ∉ C := fun h => huC (same.mpr h)
        simpa only [p, ite_eq_right huC, ite_eq_right hvC] using
          L.charge u ⟨hu', huC⟩ v ⟨hv', hvC⟩ huv
    · exact Or.inl (by rw [hz u hu', hz v hv', sub_self])
    · exact Or.inl (by rw [ho u hu', ho v hv', sub_self])


include H in
private theorem marked_pair_aux (hC : SlabPart (LocalSlab f U t w) C w)
    (hD : SlabPart (LocalSlab f U t w) D w) (disj : Disjoint C D)
    {x y : X} (hx : x ∈ C) (hy : y ∈ D)
    (hxgap : |f x-t| ≤ e) (hygap : |f y-t| ≤ e) :
    ∃ p J, LocalProfileSpec μ f U C D s K d t w e p J := by
  classical
  have cMark := has_mark H hC hx hxgap
  have dMark := has_mark H hD hy hygap
  have cRemote := part_complement hC disj
  have dRemote := part_complement hD disj.symm
  by_cases dBoth : LeftMarked f D t w d ∧ RightMarked f D t w d
  · obtain ⟨L⟩ := left_of_mark H hD cRemote dBoth.1
    obtain ⟨R⟩ := right_of_mark H hD cRemote dBoth.2
    exact bump H hC disj L R
  by_cases cBoth : LeftMarked f C t w d ∧ RightMarked f C t w d
  · obtain ⟨L⟩ := left_of_mark H hC dRemote cBoth.1
    obtain ⟨R⟩ := right_of_mark H hC dRemote cBoth.2
    obtain ⟨p,J,hp⟩ := bump H hD disj.symm L R
    exact ⟨p,J,hp.swap⟩
  rcases cMark with cLeft | cRight <;> rcases dMark with dLeft | dRight
  · obtain ⟨L⟩ := left_of_mark H hD cRemote dLeft
    obtain ⟨R⟩ := right_of_empty H (fun h => cBoth ⟨cLeft,h⟩)
    exact bump H hC disj L R
  · obtain ⟨L⟩ := left_of_mark H hC (Set.Subset.rfl) cLeft
    obtain ⟨R⟩ := right_of_mark H hD cRemote dRight
    exact opposite H hC disj R L
  · obtain ⟨L⟩ := left_of_mark H hD (Set.Subset.rfl) dLeft
    obtain ⟨R⟩ := right_of_mark H hC dRemote cRight
    obtain ⟨p,J,hp⟩ := opposite H hD disj.symm R L
    exact ⟨p,J,hp.swap⟩
  · obtain ⟨L⟩ := left_of_empty H (fun h => cBoth ⟨h,cRight⟩)
    obtain ⟨R⟩ := right_of_mark H hD cRemote dRight
    exact bump H hC disj L R

omit [BorelSpace X] in
/-- A single growth constant works for all scales at most the distance
    between some two ambient points. -/
theorem localGrowthAt_of_growth (hg : Growth μ 1) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ s : ℝ, (∃ a b : X, s ≤ dist a b) → LocalGrowthAt μ A s := by
  obtain ⟨A,hA,hg⟩ := hg
  refine ⟨A,hA,?_⟩
  intro s hs x r hr hrs
  obtain ⟨a,b,hab⟩ := hs
  simpa only [Real.rpow_one] using hg x r hr ⟨a,b,hrs.trans_le hab⟩

omit [MeasurableSpace X] [BorelSpace X] in
/-- Closure under one step of length < 4*s inside the wide slab gives
    the interior margin required by the local lemma. -/
theorem localSlab_thick_of_wide {c : X} {b : ℝ}
    (lip : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (hs : 0 < s) (hb1 : b < 1)
    (wide : ∀ x ∈ U, ∀ z : X, dist x z < 4*s →
      |f z-f c| ≤ 16*s → z ∈ U) :
    ∀ x ∈ LocalSlab f U (f c) (b*s), ball x (b*s) ⊆ U := by
  intro x hx z hz
  have hbs : b*s < s := by simpa using mul_lt_mul_of_pos_right hb1 hs
  have hd := mem_ball.mp hz
  have hp := proj_close lip hd
  obtain ⟨hxU, hxl, hxh⟩ := hx
  apply wide x hxU z
  · rw [dist_comm]
    linarith
  · rw [abs_le]
    constructor <;> linarith [hp.1, hp.2]

/-- Q = 1 local marked-pair lemma. The region contains the open
    b*s-ball of each point of its narrow slab. This is the interior
    margin property of the wide component. Only the separation
    property of its two marked parts is used. -/
theorem local_marked_pair
    (c y : X) {b δ ε : ℝ}
    (lip : ∀ x y, dist (f x) (f y) ≤ dist x y)
    (hs : 0 < s) (hA : 1 ≤ A) (hW : 1 ≤ W)
    (_hb : 0 < b) (hb1 : b < 1)
    (hδ : 0 < δ) (hδb : δ < b/32) (hδmass : δ < b/(64*A*W))
    (hε : 0 < ε) (hεδ : ε < δ/10)
    (growth : LocalGrowthAt μ A s) (cover : CoverMass μ f 1 W)
    (thick : ∀ x ∈ LocalSlab f U (f c) (b*s), ball x (b*s) ⊆ U)
    (hC : SlabPart (LocalSlab f U (f c) (b*s)) C (b*s))
    (hD : SlabPart (LocalSlab f U (f c) (b*s)) D (b*s))
    (disj : Disjoint C D) (hc : c ∈ C) (hy : y ∈ D)
    (gap : dist (f c) (f y) ≤ 2*ε*s) :
    ∃ p J, LocalProfileSpec μ f U C D s (2*A/δ) (δ*s) (f c) (b*s) (2*ε*s) p J := by
  have hA' : 0 < A := by linarith
  have hW' : 0 < W := by linarith
  have hwidth : 32*(δ*s) < b*s := by
    nlinarith [mul_lt_mul_of_pos_right (show 32*δ < b by linarith) hs]
  have hsmall : 64*A*W*(δ*s) < b*s := by
    have h := (lt_div_iff₀ (by positivity : 0 < 64*A*W)).mp hδmass
    nlinarith [mul_lt_mul_of_pos_right h hs]
  have hcoeff : (2*A/δ)*(δ*s/A) = 2*s := by
    field_simp
  have H : LocalGeometry μ f U A W s (2*A/δ) (δ*s) (f c) (b*s) (2*ε*s) := {
    lip := lip
    thick := thick
    Apos := hA'
    Wpos := hW'
    spos := hs
    dpos := mul_pos hδ hs
    width := hwidth
    wlt := by simpa using mul_lt_mul_of_pos_right hb1 hs
    esmall := by nlinarith [mul_lt_mul_of_pos_right (show 2*ε < δ by linarith) hs]
    massSmall := hsmall
    growth := growth
    cover := cover
    Knonneg := by positivity
    coeff := by rw [hcoeff]; linarith
  }
  apply marked_pair_aux H hC hD disj hc hy
  · rw [sub_self, abs_zero]
    positivity
  · rwa [dist_comm, Real.dist_eq] at gap

omit [BorelSpace X] in
/-- The local charge in the equality-or-remote-mass form. -/
theorem LocalProfileSpec.charge_pair {p : X → ℝ} {J : ℝ}
    (hp : LocalProfileSpec μ f U C D s K d t w e p J)
    {u v : X} (hu : u ∈ U) (hv : v ∈ U) (huv : dist u v < d) :
    p u = p v ∨ ∃ B : Set X, MeasurableSet B ∧ B ⊆ U ∧
      (∀ z ∈ B, d ≤ dist u z) ∧
      s * |p u-p v| ≤ K * μ.real (B ∩ {z | f z ∈ Set.uIcc (f u) (f v)}) := by
  simpa only [LocalCharge, sub_eq_zero] using hp.control u hu v hv huv


end LineCase

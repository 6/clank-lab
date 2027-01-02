import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith

/-!
# Projection control up to a graph stop

The particle set is a nonempty finset in an arbitrary type. We first work with scalar projections,
then deduce a position bound in a real normed space. The only graph inputs are a partition
into connected blocks, a projected edge bound, and a speed bound on block
centers. These witnesses can be chosen separately at every time.
-/

set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology

noncomputable section
namespace Planar.Direction

variable {ι : Type*}

def mass (m : ι → ℝ) (S : Finset ι) : ℝ := ∑ i ∈ S, m i

def moment (m X : ι → ℝ) (S : Finset ι) : ℝ := ∑ i ∈ S, m i * X i

def mean (m X : ι → ℝ) (S : Finset ι) : ℝ := moment m X S / mass m S

def score (m X : ι → ℝ) (ν : ℝ) (S : Finset ι) : ℝ := mean m X S + ν * mass m S

def choices (A : Finset ι) : Finset (Finset ι) := A.powerset.filter Finset.Nonempty

variable {m X U : ι → ℝ} {A S : Finset ι} {ν V : ℝ}

@[simp] theorem mem_choices : S ∈ choices A ↔ S ⊆ A ∧ S.Nonempty := by
  simp [choices]

theorem choices_nonempty (hA : A.Nonempty) : (choices A).Nonempty :=
  ⟨A, mem_choices.mpr ⟨Finset.Subset.refl _, hA⟩⟩

def envelope (hA : A.Nonempty) (m X : ι → ℝ) (ν : ℝ) : ℝ :=
  (choices A).sup' (choices_nonempty hA) (score m X ν)

def Maximizes (A : Finset ι) (m X : ι → ℝ) (ν : ℝ) (S : Finset ι) : Prop :=
  S ∈ choices A ∧ ∀ T ∈ choices A, score m X ν T ≤ score m X ν S

theorem exists_maximizer (hA : A.Nonempty) (m X : ι → ℝ) (ν : ℝ) :
    ∃ S, Maximizes A m X ν S ∧ envelope hA m X ν = score m X ν S := by
  obtain ⟨S, hS, he⟩ := Finset.exists_mem_eq_sup' (choices_nonempty hA) (score m X ν)
  refine ⟨S, ⟨hS, fun T hT => ?_⟩, he⟩
  rw [← he]
  exact Finset.le_sup' (score m X ν) hT

theorem mass_pos (hm : ∀ i ∈ A, 0 < m i) (hS : S ∈ choices A) : 0 < mass m S := by
  obtain ⟨hs, hn⟩ := mem_choices.mp hS
  exact Finset.sum_pos (fun i hi => hm i (hs hi)) hn

theorem mean_mul_mass (hm : ∀ i ∈ A, 0 < m i) (X : ι → ℝ) (hs : S ⊆ A) :
    mean m X S * mass m S = moment m X S := by
  rcases S.eq_empty_or_nonempty with rfl | hn
  · simp [mass, moment]
  exact div_mul_cancel₀ _ (mass_pos hm (mem_choices.mpr ⟨hs, hn⟩)).ne'

/-- Removal, including the singleton case where the inequality is equality. -/
theorem Maximizes.remove_gap (h : Maximizes A m X ν S) (hm : ∀ i ∈ A, 0 < m i)
    {i : ι} (hi : i ∈ S) :
    mean m X S - ν * (mass m S - m i) ≤ X i := by
  classical
  have hs := (mem_choices.mp h.1).1
  have hsub := (Finset.erase_subset i S).trans hs
  have hmass : mass m (S.erase i) + m i = mass m S :=
    Finset.sum_erase_add _ _ hi
  have hmoment : moment m X (S.erase i) + m i * X i = moment m X S :=
    Finset.sum_erase_add _ _ hi
  rw [← mean_mul_mass hm X hsub, ← mean_mul_mass hm X hs] at hmoment
  have haux : mean m X (S.erase i) * mass m (S.erase i) ≤
      (mean m X S + ν * m i) * mass m (S.erase i) := by
    rcases (S.erase i).eq_empty_or_nonempty with he | hn
    · simp [he, mass]
    have ht := mem_choices.mpr ⟨hsub, hn⟩
    have hle := h.2 _ ht
    unfold score at hle
    rw [← hmass, mul_add] at hle
    exact mul_le_mul_of_nonneg_right (by linarith) (mass_pos hm ht).le
  apply le_of_mul_le_mul_left _ (hm i (hs hi))
  rw [← hmass] at hmoment ⊢
  linarith only [hmoment, haux]

/-- Addition of an omitted particle. -/
theorem Maximizes.add_gap (h : Maximizes A m X ν S) (hm : ∀ i ∈ A, 0 < m i)
    {j : ι} (hj : j ∈ A) (hout : j ∉ S) :
    X j ≤ mean m X S - ν * (mass m S + m j) := by
  classical
  have hs := (mem_choices.mp h.1).1
  have hsub := Finset.insert_subset hj hs
  have ht := mem_choices.mpr ⟨hsub, Finset.insert_nonempty _ _⟩
  have hmass : mass m (insert j S) = m j + mass m S := Finset.sum_insert hout
  have hmoment : moment m X (insert j S) = m j * X j + moment m X S :=
    Finset.sum_insert hout
  rw [← mean_mul_mass hm X hsub, ← mean_mul_mass hm X hs] at hmoment
  have hle := h.2 _ ht
  unfold score at hle
  rw [hmass, mul_add] at hle
  have haux : mean m X (insert j S) * mass m (insert j S) ≤
      (mean m X S - ν * m j) * mass m (insert j S) :=
    mul_le_mul_of_nonneg_right (by linarith) (mass_pos hm ht).le
  apply le_of_mul_le_mul_left _ (hm j hj)
  rw [hmass] at hmoment haux
  linarith only [hmoment, haux]

theorem Maximizes.gap (h : Maximizes A m X ν S) (hm : ∀ i ∈ A, 0 < m i)
    {i j : ι} (hi : i ∈ S) (hj : j ∈ A) (hout : j ∉ S) :
    ν * (m i + m j) ≤ X i - X j := by
  linarith only [h.remove_gap hm hi, h.add_gap hm hj hout]

/-- A step of length at most r to another particle in A. -/
def Edge {E : Type*} [PseudoMetricSpace E] (A : Finset ι) (X : ι → E) (r : ℝ)
    (i j : ι) : Prop :=
  j ∈ A ∧ dist (X i) (X j) ≤ r

variable {r : ℝ} {P : Finset (Finset ι)}

/-- Sufficient data about the actual components. Maximality of the blocks
is unnecessary. Paths may even visit other particles of A. -/
structure Blocks {E : Type*} [PseudoMetricSpace E] (A : Finset ι) (X : ι → E)
    (r : ℝ) (P : Finset (Finset ι)) : Prop where
  cover : ∀ i, i ∈ A ↔ ∃ B ∈ P, i ∈ B
  disjoint : (↑P : Set (Finset ι)).PairwiseDisjoint id
  connected : ∀ B ∈ P, ∀ i ∈ B, ∀ j ∈ B, Relation.ReflTransGen (Edge A X r) i j

def Separated (A : Finset ι) (m : ι → ℝ) (ν r : ℝ) : Prop :=
  ∀ i ∈ A, ∀ j ∈ A, r < ν * (m i + m j)

/-- A uniform choice of C for ν = C r and any positive radius. -/
theorem exists_factor (hA : A.Nonempty) (hm : ∀ i ∈ A, 0 < m i) :
    ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → Separated A m (C * r) r := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image A m hA
  refine ⟨(m i)⁻¹, inv_pos.mpr (hm i hi), fun r hr j hj k hk => ?_⟩
  calc
    r = (m i)⁻¹ * r * m i := by
      rw [mul_right_comm, inv_mul_cancel₀ (hm i hi).ne', one_mul]
    _ < _ := mul_lt_mul_of_pos_left
      ((hmin j hj).trans_lt (lt_add_of_pos_right _ (hm k hk)))
      (mul_pos (inv_pos.mpr (hm i hi)) hr)

theorem Maximizes.closed_path (h : Maximizes A m X ν S) (hm : ∀ i ∈ A, 0 < m i)
    (hsep : Separated A m ν r) {i j : ι} (hi : i ∈ S)
    (hp : Relation.ReflTransGen (Edge A X r) i j) : j ∈ S := by
  induction hp with
  | refl => exact hi
  | @tail k l _ e ih =>
    by_contra hnot
    exact (hsep k ((mem_choices.mp h.1).1 ih) l e.1).not_ge
      ((h.gap hm ih e.1 hnot).trans
        ((le_abs_self _).trans (by simpa only [Real.dist_eq] using e.2)))

theorem Maximizes.union_blocks [DecidableEq ι] (h : Maximizes A m X ν S)
    (hm : ∀ i ∈ A, 0 < m i) (hsep : Separated A m ν r) (hp : Blocks A X r P) :
    ∃ Q ⊆ P, S = Q.biUnion id := by
  refine ⟨P.filter (· ⊆ S), Finset.filter_subset _ _, ?_⟩
  ext i
  constructor
  · intro hi
    obtain ⟨B, hB, hib⟩ := (hp.cover i).mp ((mem_choices.mp h.1).1 hi)
    exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, fun j hj =>
      h.closed_path hm hsep hi (hp.connected B hB i hib j hj)⟩, hib⟩
  · intro hi
    obtain ⟨B, hB, hib⟩ := Finset.mem_biUnion.mp hi
    exact (Finset.mem_filter.mp hB).2 hib

/-- The projected velocity of *every* maximizing center is controlled. -/
theorem Maximizes.speed (h : Maximizes A m X ν S) (hm : ∀ i ∈ A, 0 < m i)
    (hsep : Separated A m ν r) (hp : Blocks A X r P)
    (hv : ∀ B ∈ P, |mean m U B| ≤ V) : |mean m U S| ≤ V := by
  classical
  obtain ⟨Q, hQ, he⟩ := h.union_blocks hm hsep hp
  have hd : (↑Q : Set (Finset ι)).PairwiseDisjoint id :=
    fun _ hx _ hy hne => hp.disjoint (hQ hx) (hQ hy) hne
  have hs := mass_pos hm h.1
  rw [← mul_le_mul_iff_left₀ hs, ← abs_of_pos hs, ← abs_mul,
    mean_mul_mass hm U (mem_choices.mp h.1).1, abs_of_pos hs, he]
  unfold moment mass
  rw [Finset.sum_biUnion hd, Finset.sum_biUnion hd, Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro B hB
  have hb : B ⊆ A := fun i hi => (hp.cover i).mpr ⟨B, hQ hB, hi⟩
  have hb0 : 0 ≤ mass m B := Finset.sum_nonneg fun i hi => (hm i (hb hi)).le
  change |moment m U B| ≤ V * mass m B
  rw [← mean_mul_mass hm U hb, abs_mul, abs_of_nonneg hb0]
  exact mul_le_mul_of_nonneg_right (hv B (hQ hB)) hb0

theorem mean_le (hm : ∀ i ∈ A, 0 < m i) (hs : S ∈ choices A)
    {b : ℝ} (hb : ∀ i ∈ A, X i ≤ b) : mean m X S ≤ b := by
  apply (div_le_iff₀ (mass_pos hm hs)).mpr
  unfold mass moment
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hiA := (mem_choices.mp hs).1 hi
  rw [mul_comm b]
  exact mul_le_mul_of_nonneg_left (hb i hiA) (hm i hiA).le

theorem le_envelope (hA : A.Nonempty) (hm : ∀ i ∈ A, 0 < m i)
    (hν : 0 ≤ ν) (X : ι → ℝ) {i : ι} (hi : i ∈ A) : X i ≤ envelope hA m X ν := by
  have hs : ({i} : Finset ι) ∈ choices A :=
    mem_choices.mpr ⟨Finset.singleton_subset_iff.mpr hi, Finset.singleton_nonempty i⟩
  refine le_trans ?_ (Finset.le_sup' (score m X ν) hs)
  have he : mean m X {i} = X i := by
    simp only [mean, mass, moment, Finset.sum_singleton]
    rw [mul_comm, mul_div_cancel_right₀ _ (hm i hi).ne']
  rw [score, he]
  exact le_add_of_nonneg_right (mul_nonneg hν (mass_pos hm hs).le)

theorem envelope_le (hA : A.Nonempty) (hm : ∀ i ∈ A, 0 < m i)
    (hν : 0 ≤ ν) {b : ℝ} (hb : ∀ i ∈ A, X i ≤ b) :
    envelope hA m X ν ≤ b + ν * mass m A := by
  obtain ⟨S, h, he⟩ := exists_maximizer hA m X ν
  rw [he, score]
  refine add_le_add (mean_le hm h.1 hb) (mul_le_mul_of_nonneg_left ?_ hν)
  exact Finset.sum_le_sum_of_subset_of_nonneg (mem_choices.mp h.1).1
    (fun i hi _ => (hm i hi).le)

/-- The error in the maximum projection is at most ν times the total mass. -/
theorem envelope_error (hA : A.Nonempty) (hm : ∀ i ∈ A, 0 < m i)
    (hν : 0 ≤ ν) (X : ι → ℝ) :
    envelope hA m X ν - A.sup' hA X ∈ Icc 0 (ν * mass m A) := by
  refine ⟨sub_nonneg.mpr (Finset.sup'_le _ _ (fun i hi => le_envelope hA hm hν X hi)),
    sub_le_iff_le_add'.mpr ?_⟩
  exact envelope_le hA hm hν (fun i hi => Finset.le_sup' X hi)

section FiniteMaximum

/-- The right derivative of a finite maximum is the largest derivative among
the branches that are active at the base point, including at a tie. -/
theorem right_deriv_max {κ : Type*} (F : Finset κ)
    (f : κ → ℝ → ℝ) (g : ℝ → ℝ) (d : κ → ℝ) (x : ℝ)
    (att : ∀ y, ∃ i ∈ F, g y = f i y) (dom : ∀ y, ∀ i ∈ F, f i y ≤ g y)
    (hd : ∀ i ∈ F, HasDerivAt (f i) (d i) x) :
    ∃ i ∈ F, g x = f i x ∧ (∀ j ∈ F, g x = f j x → d j ≤ d i) ∧
      HasDerivWithinAt g (d i) (Ici x) x := by
  classical
  let T := F.filter (fun i => g x = f i x)
  have ht : T.Nonempty := by
    obtain ⟨i, hi, he⟩ := att x
    exact ⟨i, Finset.mem_filter.mpr ⟨hi, he⟩⟩
  obtain ⟨i, hit, hmax⟩ := Finset.exists_max_image T d ht
  obtain ⟨hi, he⟩ := Finset.mem_filter.mp hit
  refine ⟨i, hi, he, fun j hj hjx => hmax j (Finset.mem_filter.mpr ⟨hj, hjx⟩), ?_⟩
  have active : ∀ᶠ y in 𝓝[>] x, ∀ j ∈ F, g y = f j y → j ∈ T := by
    refine (Finset.eventually_all _).mpr ?_
    intro j hj
    by_cases hjx : g x = f j x
    · exact Eventually.of_forall fun _ _ => Finset.mem_filter.mpr ⟨hj, hjx⟩
    have hlt : f j x < f i x := he ▸ lt_of_le_of_ne (dom x j hj) (Ne.symm hjx)
    have hnear := (hd j hj).continuousAt.eventually_lt (hd i hi).continuousAt hlt
    filter_upwards [hnear.filter_mono nhdsWithin_le_nhds] with y hy hgy
    exact ((hy.trans_le (dom y i hi)).ne hgy.symm).elim
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  apply tendsto_order.mpr
  constructor
  · intro c hc
    have hlim := (hasDerivAt_iff_tendsto_slope_left_right.mp (hd i hi)).2
    filter_upwards [hlim.eventually (Ioi_mem_nhds hc), self_mem_nhdsWithin] with y hy hyx
    apply lt_of_lt_of_le hy
    rw [slope_def_field, slope_def_field, he]
    exact div_le_div_of_nonneg_right (sub_le_sub (dom y i hi) le_rfl) (sub_nonneg.mpr
      (le_of_lt (show x < y from hyx)))
  · intro c hc
    have hupper : ∀ᶠ y in 𝓝[>] x, ∀ j ∈ T, slope (f j) x y < c := by
      refine (Finset.eventually_all _).mpr ?_
      intro j hj
      have hlim := (hasDerivAt_iff_tendsto_slope_left_right.mp
        (hd j (Finset.mem_filter.mp hj).1)).2
      exact hlim.eventually (Iio_mem_nhds ((hmax j hj).trans_lt hc))
    filter_upwards [active, hupper] with y ha hu
    obtain ⟨j, hj, hgy⟩ := att y
    have hjt := ha j hj hgy
    rw [slope_def_field, hgy, (Finset.mem_filter.mp hjt).2, ← slope_def_field]
    exact hu j hjt

end FiniteMaximum

variable {p u : ℝ → ι → ℝ} {a b t : ℝ}

/-- Differentiating a branch uses only particle derivatives in that branch. -/
theorem score_deriv (m : ι → ℝ) (ν : ℝ)
    (hd : ∀ i ∈ A, HasDerivAt (fun y => p y i) (u t i) t)
    (hs : S ∈ choices A) :
    HasDerivAt (fun y => score m (p y) ν S) (mean m (u t) S) t := by
  have hmoment : HasDerivAt (fun y => moment m (p y) S) (moment m (u t) S) t :=
    HasDerivAt.fun_sum (A := fun i y => m i * p y i) (A' := fun i => m i * u t i)
      (fun i hi => (hd i ((mem_choices.mp hs).1 hi)).const_mul (m i))
  exact (hmoment.div_const (mass m S)).add_const (ν * mass m S)

/-- No continuity in time of the partition, or of the maximizing set, is assumed. -/
theorem envelope_right_deriv (hA : A.Nonempty) (hm : ∀ i ∈ A, 0 < m i)
    (hsep : Separated A m ν r)
    (hd : ∀ i ∈ A, HasDerivAt (fun y => p y i) (u t i) t)
    (hp : Blocks A (p t) r P) (hv : ∀ B ∈ P, |mean m (u t) B| ≤ V) :
    ∃ d : ℝ, HasDerivWithinAt (fun y => envelope hA m (p y) ν) d (Ici t) t ∧ |d| ≤ V := by
  have hdom : ∀ y, ∀ T ∈ choices A, score m (p y) ν T ≤ envelope hA m (p y) ν :=
    fun y T hT => Finset.le_sup' (score m (p y) ν) hT
  obtain ⟨S, hs, he, _, hder⟩ := right_deriv_max (choices A) (fun S y => score m (p y) ν S)
    (fun y => envelope hA m (p y) ν) (mean m (u t)) t (by
      intro y
      obtain ⟨T, hT, hte⟩ := exists_maximizer hA m (p y) ν
      exact ⟨T, hT.1, hte⟩) hdom (fun _ hS => score_deriv m ν hd hS)
  have hmax : Maximizes A m (p t) ν S :=
    ⟨hs, fun T hT => (hdom t T hT).trans_eq he⟩
  exact ⟨_, hder, hmax.speed hm hsep hp hv⟩

theorem envelope_continuousOn (hA : A.Nonempty) (m : ι → ℝ) (ν : ℝ)
    (hc : ∀ i ∈ A, ContinuousOn (fun y => p y i) (Icc a b)) :
    ContinuousOn (fun y => envelope hA m (p y) ν) (Icc a b) := by
  unfold envelope
  refine ContinuousOn.finset_sup'_apply (f := fun S y => score m (p y) ν S)
    (choices_nonempty hA) ?_
  intro S hs
  have hmoment : ContinuousOn (fun y => moment m (p y) S) (Icc a b) :=
    continuousOn_finsetSum _ (fun i hi =>
      continuousOn_const.mul (hc i ((mem_choices.mp hs).1 hi)))
  exact (hmoment.div_const _).add continuousOn_const

/-- Instantaneous hypotheses at each time strictly before the stop. -/
def Controlled (A : Finset ι) (m : ι → ℝ) (r V : ℝ)
    (p u : ℝ → ι → ℝ) (t : ℝ) : Prop :=
  (∀ i ∈ A, HasDerivAt (fun y => p y i) (u t i) t) ∧
  ∃ P, Blocks A (p t) r P ∧ ∀ B ∈ P, |mean m (u t) B| ≤ V

/-- Lipschitz control up to and including the stop; at the right endpoint
only continuity of the positions is required. -/
theorem envelope_lipschitz (hA : A.Nonempty) (hm : ∀ i ∈ A, 0 < m i)
    (hsep : Separated A m ν r) (hV : 0 ≤ V)
    (hc : ∀ i ∈ A, ContinuousOn (fun y => p y i) (Icc a b))
    (hd : ∀ t ∈ Ico a b, Controlled A m r V p u t) :
    LipschitzOnWith ⟨V, hV⟩ (fun t => envelope hA m (p t) ν) (Icc a b) := by
  let g := fun t => envelope hA m (p t) ν
  have hr : ∀ t ∈ Ico a b, ∃ d : ℝ, HasDerivWithinAt g d (Ici t) t ∧ |d| ≤ V := by
    intro t ht
    obtain ⟨hdp, P, hp, hv⟩ := hd t ht
    exact envelope_right_deriv hA hm hsep hdp hp hv
  let d := fun t => derivWithin g (Ici t) t
  have hright : ∀ t ∈ Ico a b, HasDerivWithinAt g (d t) (Ici t) t ∧ ‖d t‖ ≤ V := by
    intro t ht
    obtain ⟨v, hv, hb⟩ := hr t ht
    have he : d t = v := hv.derivWithin (uniqueDiffWithinAt_Ici t)
    rw [he, Real.norm_eq_abs]
    exact ⟨hv, hb⟩
  have pair : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y →
      dist (g y) (g x) ≤ V * dist y x := by
    intro x hx y hy hxy
    have sub : Ico x y ⊆ Ico a b := Ico_subset_Ico hx.1 hy.2
    have cont : ContinuousOn g (Icc x y) :=
      (envelope_continuousOn hA m ν hc).mono (Icc_subset_Icc hx.1 hy.2)
    rw [dist_eq_norm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact norm_image_sub_le_of_norm_deriv_right_le_segment cont
      (fun t ht => (hright t (sub ht)).1) (fun t ht => (hright t (sub ht)).2)
      y (right_mem_Icc.mpr hxy)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rcases le_total y x with h | h
  · exact pair y hy x hx h
  · rw [dist_comm, dist_comm x y]
    exact pair x hx y hy h

/-- Ordinary differentiability and the speed bound almost everywhere on the slab. -/
theorem envelope_ae_deriv (hA : A.Nonempty) (hm : ∀ i ∈ A, 0 < m i)
    (hsep : Separated A m ν r) (hV : 0 ≤ V)
    (hc : ∀ i ∈ A, ContinuousOn (fun y => p y i) (Icc a b))
    (hd : ∀ t ∈ Ico a b, Controlled A m r V p u t) :
    ∀ᵐ t : ℝ, t ∈ Icc a b →
      ∃ d : ℝ, HasDerivAt (fun y => envelope hA m (p y) ν) d t ∧ |d| ≤ V := by
  have hl := envelope_lipschitz hA hm hsep hV hc hd
  filter_upwards [hl.ae_differentiableWithinAt_of_mem_real,
    (volume.ae_ne a), (volume.ae_ne b)] with t ht ha hb hmem
  have hlt : t < b := lt_of_le_of_ne hmem.2 hb
  have hdiff := (ht hmem).differentiableAt (Icc_mem_nhds (lt_of_le_of_ne hmem.1 ha.symm) hlt)
  obtain ⟨hdp, P, hp, hv⟩ := hd t ⟨hmem.1, hlt⟩
  obtain ⟨d, hder, hdV⟩ := envelope_right_deriv hA hm hsep hdp hp hv
  have he := (hder.derivWithin (uniqueDiffWithinAt_Ici t)).symm.trans
    (hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici t))
  exact ⟨_, hdiff.hasDerivAt, he ▸ hdV⟩

/-- One-direction position estimate. Use the opposite projection for a lower bound. -/
theorem projection_bound (hA : A.Nonempty) (hm : ∀ i ∈ A, 0 < m i)
    (hsep : Separated A m ν r) (hν : 0 ≤ ν) (hV : 0 ≤ V)
    (hc : ∀ i ∈ A, ContinuousOn (fun y => p y i) (Icc a b))
    (hd : ∀ t ∈ Ico a b, Controlled A m r V p u t)
    {M : ℝ} (hM : ∀ i ∈ A, p a i ≤ M) (ht : t ∈ Icc a b) {i : ι} (hi : i ∈ A) :
    p t i ≤ M + ν * mass m A + V * (t - a) := by
  have hl := envelope_lipschitz hA hm hsep hV hc hd
  have hdist := hl.dist_le_mul t ht a (left_mem_Icc.mpr (ht.1.trans ht.2))
  rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hdist
  have hsub := (le_abs_self _).trans hdist
  exact (le_envelope hA hm hν _ hi).trans
    ((sub_le_iff_le_add'.mp hsub).trans (add_le_add_left (envelope_le hA hm hν hM) _))

/-- Reversing the projection preserves the instantaneous hypotheses. -/
theorem Controlled.neg (h : Controlled A m r V p u t) :
    Controlled A m r V (fun y i => -p y i) (fun y i => -u y i) t := by
  obtain ⟨hd, P, hp, hv⟩ := h
  refine ⟨fun i hi => (hd i hi).neg, P, ⟨hp.cover, hp.disjoint, ?_⟩, ?_⟩
  · intro B hB i hi j hj
    have he : Edge A (fun k => -p t k) r = Edge A (p t) r := by
      funext k l
      simp only [Edge, dist_neg_neg]
    rw [he]
    exact hp.connected B hB i hi j hj
  · intro B hB
    simpa only [mean, moment, mul_neg, Finset.sum_neg_distrib, neg_div, abs_neg] using hv B hB

/-- Quantitative position control for a scalar projection, uniform in the
number and times of graph changes. -/
theorem abs_projection_bound (hA : A.Nonempty) (hm : ∀ i ∈ A, 0 < m i)
    (hsep : Separated A m ν r) (hν : 0 ≤ ν) (hV : 0 ≤ V)
    (hc : ∀ i ∈ A, ContinuousOn (fun y => p y i) (Icc a b))
    (hd : ∀ t ∈ Ico a b, Controlled A m r V p u t)
    {M : ℝ} (hM : ∀ i ∈ A, |p a i| ≤ M) (ht : t ∈ Icc a b) {i : ι} (hi : i ∈ A) :
    |p t i| ≤ M + ν * mass m A + V * (t - a) := by
  refine abs_le.mpr ⟨neg_le.mp ?_, ?_⟩
  · exact projection_bound (p := fun y i => -p y i) (u := fun y i => -u y i)
      hA hm hsep hν hV (fun j hj => (hc j hj).neg) (fun y hy => (hd y hy).neg)
      (fun j hj => (neg_le_abs _).trans (hM j hj)) ht hi
  · exact projection_bound hA hm hsep hν hV hc hd
      (fun j hj => (le_abs_self _).trans (hM j hj)) ht hi

section Vector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q w : ℝ → ι → E}

/-- Center of a block, applied to either positions or velocities. -/
def center (m : ι → ℝ) (Y : ι → E) (S : Finset ι) : E :=
  (mass m S)⁻¹ • ∑ i ∈ S, m i • Y i

theorem project_center (L : E →L[ℝ] ℝ) (m : ι → ℝ) (Y : ι → E) (S : Finset ι) :
    L (center m Y S) = mean m (fun i => L (Y i)) S := by
  simp only [center, map_smul, map_sum, smul_eq_mul, mean, moment, div_eq_inv_mul]

theorem project_le (L : E →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) (x : E) : |L x| ≤ ‖x‖ := by
  rw [← Real.norm_eq_abs]
  exact (L.le_opNorm x).trans (mul_le_of_le_one_left (norm_nonneg _) hL)

/-- A contraction preserves all paths needed to certify the blocks. It may
create extra edges, so the blocks need not be maximal after projection. -/
theorem Blocks.project {Y : ι → E} (hp : Blocks A Y r P)
    (L : E →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) : Blocks A (fun i => L (Y i)) r P := by
  refine ⟨hp.cover, hp.disjoint, ?_⟩
  intro B hB i hi j hj
  refine Relation.ReflTransGen.mono ?_ i j (hp.connected B hB i hi j hj)
  intro k l e
  refine ⟨e.1, ?_⟩
  rw [Real.dist_eq, ← map_sub]
  exact (project_le L hL _).trans (by simpa only [dist_eq_norm] using e.2)

/-- A maximizer of the projected score is a union of physical graph blocks. -/
theorem Maximizes.projected_union [DecidableEq ι] {Y : ι → E} {L : E →L[ℝ] ℝ}
    (h : Maximizes A m (fun i => L (Y i)) ν S) (hm : ∀ i ∈ A, 0 < m i)
    (hsep : Separated A m ν r) (hp : Blocks A Y r P) (hL : ‖L‖ ≤ 1) :
    ∃ Q ⊆ P, S = Q.biUnion id :=
  h.union_blocks hm hsep (hp.project L hL)

/-- Physical hypotheses at one time. A partition into graph components for
the distance threshold r satisfies the first three block conditions by definition. -/
def VectorControlled (A : Finset ι) (m : ι → ℝ) (r V : ℝ)
    (q w : ℝ → ι → E) (t : ℝ) : Prop :=
  (∀ i ∈ A, HasDerivAt (fun y => q y i) (w t i) t) ∧
  ∃ P, Blocks A (q t) r P ∧ ∀ B ∈ P, ‖center m (w t) B‖ ≤ V

theorem VectorControlled.project (h : VectorControlled A m r V q w t)
    (L : E →L[ℝ] ℝ) (hL : ‖L‖ ≤ 1) :
    Controlled A m r V (fun y i => L (q y i)) (fun y i => L (w y i)) t := by
  obtain ⟨hd, P, hp, hv⟩ := h
  refine ⟨fun i hi => L.hasFDerivAt.comp_hasDerivAt t (hd i hi),
    P, hp.project L hL, ?_⟩
  intro B hB
  rw [← project_center]
  exact (project_le L hL _).trans (hv B hB)

/-- Position control through the graph stop. For positive r, `exists_factor`
allows ν = C r with C depending only on the masses. -/
theorem position_bound (hA : A.Nonempty) (hm : ∀ i ∈ A, 0 < m i)
    (hsep : Separated A m ν r) (hν : 0 ≤ ν) (hV : 0 ≤ V)
    (hc : ∀ i ∈ A, ContinuousOn (fun y => q y i) (Icc a b))
    (hd : ∀ t ∈ Ico a b, VectorControlled A m r V q w t)
    {M : ℝ} (hM : ∀ i ∈ A, ‖q a i‖ ≤ M) (ht : t ∈ Icc a b) {i : ι} (hi : i ∈ A) :
    ‖q t i‖ ≤ M + ν * mass m A + V * (t - a) := by
  obtain ⟨L, hL, he⟩ := exists_dual_vector'' ℝ (q t i)
  change L (q t i) = ‖q t i‖ at he
  rw [← he]
  exact projection_bound (p := fun y j => L (q y j)) (u := fun y j => L (w y j))
    hA hm hsep hν hV (fun j hj => L.continuous.comp_continuousOn (hc j hj))
    (fun y hy => (hd y hy).project L hL)
    (fun j hj => (le_abs_self _).trans ((project_le L hL _).trans (hM j hj))) ht hi

end Vector

end Planar.Direction

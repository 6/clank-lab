import NBody.Stopping

/-!
# A binary stop forces a definite amount of work

Adapted from Tanaka, `TruthMines/FiveBody` (MIT licence, see `LICENSE-truth-mines`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace NBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable [Setting]

variable {a b c L : ℝ} {S d : ℝ → ℝ}

lemma first_descent (hab : a ≤ b) (hs : ContinuousOn S (Icc a b))
    (ha : L ≤ S a) (hb : S b ≤ L) :
    ∃ c ∈ Icc a b, S c = L ∧ ∀ t ∈ Icc a c, L ≤ S t := by
  let s := {t | t ∈ Icc a b ∧ S t = L}
  have hc : IsCompact s := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hs continuousOn_const) fun _ h => h.1
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hab hs (show L ∈ Icc _ _ from ⟨hb,ha⟩)
  obtain ⟨c,hh⟩ := hc.exists_isLeast ⟨t,ht,he⟩
  refine ⟨c,hh.1.1,hh.1.2,?_⟩
  intro u hu
  by_contra! h
  have hsub : Icc a u ⊆ Icc a b := Icc_subset_Icc_right (hu.2.trans hh.1.1.2)
  obtain ⟨v,hv,hv'⟩ := intermediate_value_Icc' hu.1 (hs.mono hsub)
    (show L ∈ Icc _ _ from ⟨h.le,ha⟩)
  have heq : v = u := le_antisymm hv.2 (hu.2.trans (hh.2 ⟨hsub hv,hv'⟩))
  exact h.ne (heq ▸ hv')

lemma ofReal_interval (hab : a ≤ b) (hs : ContinuousOn S (Icc a b))
    (hp : ∀ t ∈ Icc a b, 0 ≤ S t) :
    ENNReal.ofReal (∫ t in a..b, S t) = ∫⁻ t in Icc a b, ENNReal.ofReal (S t) := by
  rw [intervalIntegral.integral_of_le hab,← integral_Icc_eq_integral_Ioc]
  exact ofReal_integral_eq_lintegral_ofReal hs.integrableOn_Icc
    ((ae_restrict_mem measurableSet_Icc).mono hp)


section

abbrev Others {ι : Type*} (i j : ι) := {k : ι // i ≠ k ∧ j ≠ k}

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {q u : ℝ → Config ι} {T A v d B : ℝ}

variable {i j : ι}

omit [Fintype ι] in
lemma PairMass.center_dist (p : PairMass) (x y z : Space) :
    ‖z-x‖ ≤ ‖z-p.center x y‖ + ‖y-x‖ ∧ ‖z-y‖ ≤ ‖z-p.center x y‖ + ‖y-x‖ := by
  constructor
  · rw [← p.particle_one x y z]
    exact (norm_add_le _ _).trans (add_le_add_right (p.left_norm _) _)
  · rw [← p.particle_two x y z]
    exact (norm_add_le _ _).trans (add_le_add_right (p.right_norm _) _)

omit [Fintype ι] in
lemma Safe.exterior {x y : Config ι} (h : Safe hm A v x y) (hv : 0 < v) (hij : i ≠ j)
    (ha : (massesAt hm i j).hardRadius ≤ A/2) (he : binding hm x y i j ≤ -(v^2/2))
    (k : Others i j) :
    A*len v ≤ ‖x k - (massesAt hm i j).center (x i) (x j)‖ := by
  let p := massesAt hm i j
  have hp := p.hardRadius_pos
  have hl := len_pos hv
  have hx := (p.hard_bound hv he).trans (mul_le_mul_of_nonneg_right ha hl.le)
  have hs := h.spread hij k.2.1 k.2.2
  obtain ⟨hl',hr⟩ := p.center_dist (x i) (x j) (x k)
  have hA : 0 < A := by linarith
  have hv' : 0 < A*len v := by positivity
  simp only [diameter,le_max_iff] at hs
  change _ ≤ ‖x k - p.center (x i) (x j)‖
  rcases hs with (hs|hs)|hs <;> linarith

variable [DecidableEq ι]

lemma others_sum {E : Type*} [AddCommMonoid E] (hij : i ≠ j) (f : ι → E) :
    (∑ k, f k) = f i + (f j + ∑ k : Others i j, f k) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),← Finset.add_sum_erase _ _
    (show j ∈ Finset.univ.erase i from Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ _⟩)]
  congr 2
  refine Finset.sum_subtype _ ?_ _
  intro k
  simp only [Finset.mem_erase,Finset.mem_univ,and_true]
  tauto

lemma force_first (hij : i ≠ j) (m : ι → ℝ) (x : Config ι) :
    force m x i = m j • grav (x j-x i) +
      field (fun k : Others i j => m k) (fun k => x k) (x i) := by
  unfold force field
  rw [others_sum hij,sub_self,grav_zero,smul_zero,zero_add]

lemma force_second (hij : i ≠ j) (m : ι → ℝ) (x : Config ι) :
    force m x j = m i • grav (x i-x j) +
      field (fun k : Others i j => m k) (fun k => x k) (x j) := by
  unfold force field
  rw [others_sum hij,sub_self,grav_zero,smul_zero,zero_add]

end

section

lemma last_descent {T L : ℝ} {S : ℝ → ℝ} (hT : 0 ≤ T) (hs : ContinuousOn S (Icc 0 T))
    (ha : L ≤ S 0) (hb : S T ≤ L) :
    ∃ c ∈ Icc 0 T, S c = L ∧ ∀ t ∈ Icc c T, S t ≤ L := by
  let s := {t | t ∈ Icc 0 T ∧ S t = L}
  have hc : IsCompact s := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq hs continuousOn_const) fun _ h => h.1
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hT hs (show L ∈ Icc _ _ from ⟨hb,ha⟩)
  obtain ⟨c,hh⟩ := hc.exists_isGreatest ⟨t,ht,he⟩
  refine ⟨c,hh.1.1,hh.1.2,?_⟩
  intro u hu
  by_contra! h
  have hsub : Icc u T ⊆ Icc 0 T := Icc_subset_Icc_left (hh.1.1.1.trans hu.1)
  obtain ⟨r,hr,hr'⟩ := intermediate_value_Icc' hu.2 (hs.mono hsub)
    (show L ∈ Icc _ _ from ⟨hb,h.le⟩)
  have heq : r = u := le_antisymm ((hh.2 ⟨hsub hr,hr'⟩).trans hu.1) hr.1
  exact h.ne' (heq ▸ hr')

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {q u : ℝ → Config ι} {T A v d B : ℝ}

variable [DecidableEq ι] {i j : ι}

def relativeToPair (hm : ∀ i, 0 < m i) (i j : ι) (x : Config ι) (k : Others i j) :=
  x k - (massesAt hm i j).center (x i) (x j)

def effort (hm : ∀ i, 0 < m i) (i j : ι) (x y : Config ι) :=
  work (fun k : Others i j => m k) (relativeToPair hm i j x) (relativeToPair hm i j y)

def LargeTriple (hm : ∀ i, 0 < m i) (A : ℝ) (i j : ι) :=
  let p := massesAt hm i j
  0 < A ∧ p.hardRadius ≤ A/2 ∧
    (∑ k : Others i j, m k) * (p.total * (320 * A ^ (-(α+2)) * p.hardRadius^2)) ≤ 1/8

lemma eventually_large_triple (hm : ∀ i, 0 < m i) :
    ∀ᶠ A : ℝ in atTop, ∀ i j, LargeTriple hm A i j :=
  eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (massesAt hm i j).eventually_large (fun k : Others i j => m k)

theorem Regular.binary_stop (h : Regular m q u (Icc 0 T)) (hT : 0 ≤ T) (hv : 0 < v)
    (hij : i ≠ j) (ha : LargeTriple hm A i j)
    (hs : ∀ t ∈ Icc 0 T, Safe hm A v (q t) (u t))
    (h₀ : -(v^2/2) ≤ binding hm (q 0) (u 0) i j)
    (he : binding hm (q T) (u T) i j = -(v^2)) :
    ∃ a ∈ Icc 0 T, (∀ t ∈ Icc a T, binding hm (q t) (u t) i j ≤ -(v^2/2)) ∧
      v^2/len v^2 ≤ (9216 * (massesAt hm i j).total * (massesAt hm i j).hardRadius^2) *
        ∫ t in a..T, effort hm i j (q t) (u t) := by
  obtain ⟨a,hat,h₁,hb⟩ := last_descent hT (h.binding_cont hij) h₀
    (by linarith only [he,sq_nonneg v])
  refine ⟨a,hat,hb,?_⟩
  have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left hat.1
  have hu := h.mono hsub
  refine (massesAt hm i j).particle_crossing (fun k : Others i j => m k) (fun k => (hm k).le)
    hv ha.1 ha.2.1 ha.2.2 hat.2 (q₁ := fun t => q t i) (q₂ := fun t => q t j)
    (z₁ := fun t => u t i) (z₂ := fun t => u t j) (Q := fun t k => q t k)
    (U := fun t k => u t k) (fun t ht => hu.moves ht i) (fun t ht => hu.moves ht j) ?_ ?_
    (fun t ht k => hu.moves ht k) (fun k => hu.velocity_cont k)
    (fun t ht => (hu.free t ht).ne hij.symm)
    (fun t ht => (hs t (hsub ht)).exterior hv hij ha.2.1 (hb t ht)) hb h₁ he
  · intro t ht
    have hz := hasDerivAt_pi.mp (hu.velocity t ht) i
    rw [force_first hij] at hz
    exact hz
  · intro t ht
    have hz := hasDerivAt_pi.mp (hu.velocity t ht) j
    rw [force_second hij] at hz
    exact hz

end

section

lemma select_work {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : ∀ i, 0 ≤ w i)
    {a b c : ℝ} (hab : a ≤ b) {W : ℝ} (hv : 0 < W) (hc : 0 ≤ c)
    {f : ι → ℝ → ℝ} (hf : ∀ i, ContinuousOn (f i) (Icc a b))
    (hp : ∀ i t, 0 ≤ f i t)
    (h : W ≤ c * ∫ t in a..b, ∑ i, w i * f i t) :
    ∃ i, 1 ≤ ENNReal.ofReal (c * ∑ j, w j) *
      ∫⁻ t in Icc a b, ENNReal.ofReal (f i t/W) := by
  rw [intervalIntegral.integral_finsetSum (f := fun i t => w i * f i t) (fun i _ =>
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hab]; exact continuousOn_const.mul (hf i)))] at h
  simp only [intervalIntegral.integral_const_mul] at h
  cases isEmpty_or_nonempty ι with
  | inl he =>
    simp only [Finset.univ_eq_empty,Finset.sum_empty,mul_zero] at h
    exact (h.not_gt (by positivity)).elim
  | inr he =>
    let F (i : ι) := ∫ t in a..b, f i t
    obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ F Finset.univ_nonempty
    have hu : W ≤ c * (∑ j, w j) * F i := by
      rw [mul_assoc,Finset.sum_mul]
      exact h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j hj =>
        mul_le_mul_of_nonneg_left (hi j hj) (hw j)) hc)
    have hw' : 0 ≤ ∑ j, w j := Finset.sum_nonneg fun j _ => hw j
    refine ⟨i,?_⟩
    rw [← ofReal_interval hab ((hf i).div_const _) (fun t _ => div_nonneg (hp i t) (by positivity)),
      intervalIntegral.integral_div,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_one,
      ← mul_div_assoc]
    exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ (by positivity),one_mul]; exact hu)

variable {ι : Type*} [Fintype ι] {m : ι → ℝ} {hm : ∀ i, 0 < m i}
    {q u : ℝ → Config ι} {T A v d B : ℝ}

variable [DecidableEq ι] {i j : ι}

def workFactor (hm : ∀ i, 0 < m i) (i j : ι) :=
  let p := massesAt hm i j
  (9216 * p.total * p.hardRadius^2) * ∑ k : Others i j, m k

def workTerm (hm : ∀ i, 0 < m i) (i j k : ι) (v : ℝ) (x y : Config ι) :=
  let p := massesAt hm i j
  ‖y k - p.center (y i) (y j)‖ * ‖x k - p.center (x i) (x j)‖ ^ (-(α+3)) / (v^2/len v^2)

theorem Regular.binary_charge (h : Regular m q u (Icc 0 T)) (hT : 0 ≤ T) (hv : 0 < v)
    (hij : i ≠ j) (ha : LargeTriple hm A i j)
    (hs : ∀ t ∈ Icc 0 T, Safe hm A v (q t) (u t))
    (h₀ : -(v^2/2) ≤ binding hm (q 0) (u 0) i j)
    (he : binding hm (q T) (u T) i j = -(v^2)) :
    ∃ a ∈ Icc 0 T, (∀ t ∈ Icc a T, binding hm (q t) (u t) i j ≤ -(v^2/2)) ∧
      ∃ k, i ≠ k ∧ j ≠ k ∧ 1 ≤ ENNReal.ofReal (workFactor hm i j) *
        ∫⁻ t in Icc a T, ENNReal.ofReal (workTerm hm i j k v (q t) (u t)) := by
  obtain ⟨a,hat,hb,hw⟩ := h.binary_stop hT hv hij ha hs h₀ he
  let f (k : Others i j) (t : ℝ) :=
    ‖relativeToPair hm i j (u t) k‖ * ‖relativeToPair hm i j (q t) k‖ ^ (-(α+3))
  have hc : ∀ k, ContinuousOn (f k) (Icc a T) := by
    intro k
    have hsub : Icc a T ⊆ Icc 0 T := Icc_subset_Icc_left hat.1
    have hu := h.mono hsub
    have hy (t) (ht : t ∈ Icc a T) : 0 < ‖relativeToPair hm i j (q t) k‖ :=
      (mul_pos ha.1 (len_pos hv)).trans_le
        ((hs t (hsub ht)).exterior hv hij ha.2.1 (hb t ht) k)
    unfold f
    apply ContinuousOn.mul
    · exact ((hu.velocity_cont k).sub ((hu.velocity_cont i).add
        (((hu.velocity_cont j).sub (hu.velocity_cont i)).const_smul (massesAt hm i j).l))).norm
    · exact ((hu.position_cont k).sub ((hu.position_cont i).add
        (((hu.position_cont j).sub (hu.position_cont i)).const_smul (massesAt hm i j).l))).norm.rpow_const fun t ht => Or.inl (hy t ht).ne'
  have hp := (massesAt hm i j).total_pos
  obtain ⟨k,hk⟩ := select_work (w := fun k : Others i j => m k) (fun k => (hm k).le)
    hat.2 (show 0 < v^2/len v^2 from div_pos (pow_pos hv 2) (pow_pos (len_pos hv) 2)) (c := 9216 * (massesAt hm i j).total * (massesAt hm i j).hardRadius^2)
      (by positivity) hc (fun k t => by unfold f; positivity) hw
  exact ⟨a,hat,hb,k,k.2.1,k.2.2,hk⟩

end

end NBody

import RankThreshold
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Continuation and the collision input

Source map. S. Fleischer and A. Knauf, *Improbability of Collisions in n-Body
Systems*, Arch. Ration. Mech. Anal. **234** (2019), 1007–1039,
https://doi.org/10.1007/s00205-019-01406-4. Locations follow the public
text https://arxiv.org/pdf/1802.08564, §2.

* (2.6)–(2.8) and the equations before Def. 2.1 give `Hamilton` below.
  Example 2.2(1), footnote 1, specializes to α = 1, Zᵢⱼ = −mᵢmⱼ for
  every pair. These are admissible in every spatial dimension d ≥ 2.
* The unique maximal solution and its open time interval are discussed at
  (2.12). Only forward escape is used in (2.13), (2.15). We describe that
  forward orbit by its restriction to [0,T), with no regular continuation
  through T, and ask for a configuration limit in the full space.
* `FKCollisionNull` is precisely the Newtonian specialization of the
  **unnumbered Lebesgue consequence immediately after Theorem 2.5**.
  The theorem itself concerns Liouville measure at fixed energy. This file
  takes the consequence as a named hypothesis. There is no energy
  restriction, centre reduction or time reversal built into that hypothesis.
-/

open Filter MeasureTheory Set
open scoped Topology
noncomputable section
namespace RankThreshold

variable {n d : ℕ} {m : Fin n → ℝ}

/-- Canonical coordinates (positions, momenta). -/
def Hamilton (m : Fin n → ℝ) (w : ℝ → State n d) (t : ℝ) : Prop :=
  Regular (w t) ∧ ∀ i,
    HasDerivAt (fun s => (w s).1 i) ((m i)⁻¹ • (w t).2 i) t ∧
    HasDerivAt (fun s => (w s).2 i)
      (∑ j : Fin n, if i = j then 0 else
        (m i * m j / ‖(w t).1 j - (w t).1 i‖ ^ 3) • ((w t).1 j - (w t).1 i)) t

/-- Forward collisions, (2.13) and (2.15), in trajectory form. By uniqueness
on the regular locus the maximal forward orbit is characterized by having
no extension to a longer forward interval. No condition on the left endpoint. -/
def FKColl (m : Fin n → ℝ) (z : State n d) : Prop :=
  ∃ (w : ℝ → State n d) (T : ℝ), 0 < T ∧ w 0 = z ∧
    (∀ t ∈ Ico 0 T, Hamilton m w t) ∧
    (¬ ∃ (u : ℝ → State n d) (U : ℝ), T < U ∧ EqOn u w (Ico 0 T) ∧
      ∀ t ∈ Ico 0 U, Hamilton m u t) ∧
    ∃ q, Tendsto (fun t => (w t).1) (𝓝[<] T) (𝓝 q)

/-- The external result in canonical coordinates. -/
def FKCollisionNull (d : ℕ) (m : Fin n → ℝ) : Prop :=
  volume {z : State n d | FKColl m z} = 0

namespace Cited

/-- Linear change of initial coordinates, also used with negative coefficients
for the reversed path. -/
def scale (d : ℕ) (m : Fin n → ℝ) (hm : ∀ i, m i ≠ 0) :
    State n d ≃ₗ[ℝ] State n d where
  toFun z := (z.1, fun i => m i • z.2 i)
  invFun z := (z.1, fun i => (m i)⁻¹ • z.2 i)
  left_inv z := by simp [inv_smul_smul₀, hm]
  right_inv z := by simp [smul_inv_smul₀, hm]
  map_add' x y := by simp [smul_add]; rfl
  map_smul' c x := by simp [smul_comm (m _) c]; rfl

variable {x : ℝ → State n d} {t T : ℝ}

private theorem components {v : State n d} (h : HasDerivAt x v t) :
    HasDerivAt (fun s => (x s).1) v.1 t ∧ HasDerivAt (fun s => (x s).2) v.2 t := by
  constructor
  · simpa using h.hasFDerivAt.fst.hasDerivAt
  · simpa using h.hasFDerivAt.snd.hasDerivAt

theorem toHamilton (hm : ∀ i, m i ≠ 0) (h : Solves m x t) :
    Hamilton m (fun s => scale d m hm (x s)) t := by
  refine ⟨h.1, fun i => ⟨?_, ?_⟩⟩
  · change HasDerivAt (fun s => (x s).1 i) ((m i)⁻¹ • m i • (x t).2 i) t
    rw [inv_smul_smul₀ (hm i)]
    exact (hasDerivAt_pi.mp (components h.2).1) i
  · have hp := ((hasDerivAt_pi.mp (components h.2).2) i).const_smul (m i)
    change HasDerivAt _ (m i • force m (x t) i) t at hp
    simp only [force, Finset.smul_sum, smul_ite, smul_zero, smul_smul, ← mul_div_assoc] at hp
    exact hp

theorem fk_of_pos (hm : ∀ i, m i ≠ 0) (ht : 0 < T)
    (h : ∀ t ∈ Ico 0 T, Solves m x t) (hc : Collision x T) :
    FKColl m (scale d m hm (x 0)) := by
  obtain ⟨q, hq, hlim⟩ := hc
  have he : uIcc 0 T \ {T} = Ico 0 T := by
    rw [uIcc_of_le ht.le]; ext; simp
  rw [he, nhdsWithin_Ico_eq_nhdsLT ht] at hlim
  refine ⟨_, T, ht, rfl, fun t h' => toHamilton hm (h t h'), ?_, q, hlim⟩
  rintro ⟨u, U, hU, hu, hsol⟩
  have hT := hsol T ⟨ht.le, hU⟩
  have hcont : ContinuousAt (fun s => (u s).1) T :=
    continuousAt_pi.mpr fun i => (hT.2 i).1.continuousAt
  have hlim' : Tendsto (fun s => (u s).1) (𝓝[<] T) (𝓝 q) := by
    apply hlim.congr'
    filter_upwards [Ico_mem_nhdsLT ht] with s hs
    exact (congrArg Prod.fst (hu hs)).symm
  exact hq ((tendsto_nhds_unique hcont.continuousWithinAt hlim') ▸ hT.1 :
    Function.Injective q)

/-- Reverse the clock and negate velocities. -/
def rev (x : ℝ → State n d) (t : ℝ) : State n d :=
  ((x (-t)).1, -(x (-t)).2)

theorem reverse_solves (h : Solves m x (-t)) : Solves m (rev x) t := by
  refine ⟨h.1, ?_⟩
  have h' := h.2.scomp t (hasDerivAt_id' t).neg
  have hp := (components h').1.prodMk (components h').2.neg
  simp only [neg_smul, one_smul, Prod.fst_neg, Prod.snd_neg, neg_neg] at hp
  exact hp

theorem reverse_collision (h : Collision x T) (ht : T < 0) :
    Collision (rev x) (-T) := by
  obtain ⟨q, hq, hlim⟩ := h
  refine ⟨q, hq, hlim.comp ?_⟩
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hneg : Tendsto (fun r : ℝ => -r) (𝓝 (-T)) (𝓝 (- -T)) := continuous_neg.continuousAt
    rw [neg_neg] at hneg
    exact hneg.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t h
    simp only [uIcc_of_le (neg_nonneg.mpr ht.le), Set.mem_sdiff, mem_Icc, mem_singleton_iff] at h
    simp only [uIcc_of_ge ht.le, Set.mem_sdiff, mem_Icc, mem_singleton_iff]
    grind

theorem collisionNull (hm : ∀ i, 0 < m i) (fk : FKCollisionNull d m) :
    ∀ᵐ z : State n d, ∀ x T, FiniteEnd m z x T → ¬ Collision x T := by
  have hm' : ∀ i, m i ≠ 0 := fun i => (hm i).ne'
  have hn : ∀ i, -m i ≠ 0 := fun i => neg_ne_zero.mpr (hm' i)
  have transfer (e : State n d ≃ₗ[ℝ] State n d) :
      ∀ᵐ z, ¬ FKColl m (e z) := by
    rw [ae_iff]
    simp only [not_not]
    change volume (e ⁻¹' {w | FKColl m w}) = 0
    let : (volume : Measure (State n d)).IsAddHaarMeasure :=
      Measure.prod.instIsAddHaarMeasure (volume : Measure (Points n d)) volume
    rw [Measure.addHaar_preimage_linearEquiv]
    exact mul_eq_zero_of_right _ fk
  filter_upwards [transfer (scale d m hm'), transfer (scale d (fun i => -m i) hn)]
    with z hf hb
  rintro x T ⟨rfl, hT, hs, _⟩ hc
  rcases hT.lt_or_gt with ht | ht
  · apply hb
    have h : ∀ t ∈ Ico 0 (-T), Solves m (rev x) t := by
      intro t h
      apply reverse_solves
      apply hs
      rw [uIcc_of_ge ht.le]
      simp only [Set.mem_sdiff, mem_Icc, mem_singleton_iff]
      grind
    have H := fk_of_pos hm' (neg_pos.mpr ht) h (reverse_collision hc ht)
    simpa [scale, rev, neg_smul] using H
  · apply hf
    refine fk_of_pos hm' ht (fun t h => hs t ?_) hc
    rw [uIcc_of_le ht.le]
    exact ⟨⟨h.1, h.2.le⟩, h.2.ne⟩

/-! ### Continuation by local existence and uniqueness

This proves the part of the maximal-flow assertion at (2.12) needed by
`Inputs`, independently of the citation. Reachability includes both endpoints.
The local gluing step uses full derivatives even at the join. -/

def field (m : Fin n → ℝ) (z : State n d) : State n d := (z.2, force m z)

theorem regular_open : IsOpen {z : State n d | Regular z} := by
  have h : {z : State n d | Regular z} =
      ⋂ i : Fin n, ⋂ j : Fin n, ⋂ _ : i ≠ j, {z : State n d | z.1 i ≠ z.1 j} := by
    ext z
    simp only [mem_iInter, mem_ofPred_eq, Regular, Function.Injective]
    grind
  rw [h]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    isOpen_iInter_of_finite fun _ => isOpen_ne_fun (by fun_prop) (by fun_prop)

theorem smooth {z : State n d} (hz : Regular z) :
    ContDiffAt ℝ 1 (field (d := d) m) z := by
  apply ContDiffAt.prodMk (by fun_prop : ContDiffAt ℝ 1 (fun w : State n d => w.2) z)
  apply contDiffAt_pi.mpr
  intro i
  unfold force
  apply ContDiffAt.sum
  intro j _
  by_cases h : i = j
  · simp only [ite_eq_left h]; fun_prop
  · simp only [ite_eq_right h]
    have hn : z.1 j - z.1 i ≠ 0 := sub_ne_zero.mpr (hz.ne (Ne.symm h))
    have hd : ContDiffAt ℝ 1 (fun w : State n d => w.1 j - w.1 i) z := by fun_prop
    exact (contDiffAt_const.div ((ContDiffAt.norm ℝ hd hn).pow 3)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hn))).smul hd

theorem local_solution {z : State n d} (hz : Regular z) (t : ℝ) :
    ∃ y : ℝ → State n d, y t = z ∧ ∃ ε > (0 : ℝ),
      ∀ s ∈ Ioo (t - ε) (t + ε), Solves m y s := by
  obtain ⟨y, hy, ε, he, hsol⟩ :=
    (smooth (m := m) hz).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ t
  have hmem : t ∈ Ioo (t - ε) (t + ε) := by constructor <;> linarith
  have hreg := (hsol t hmem).continuousAt.preimage_mem_nhds
    (regular_open.mem_nhds (show Regular (y t) from hy.symm ▸ hz))
  obtain ⟨δ, hd, hsub⟩ := Metric.mem_nhds_iff.mp
    (inter_mem (Ioo_mem_nhds hmem.1 hmem.2) hreg)
  rw [Real.ball_eq_Ioo] at hsub
  exact ⟨y, hy, δ, hd, fun s hs => ⟨(hsub hs).2, hsol s (hsub hs).1⟩⟩

def Segment (m : Fin n → ℝ) (z : State n d) (T : ℝ) (x : ℝ → State n d) : Prop :=
  x 0 = z ∧ ∀ t ∈ uIcc 0 T, Solves m x t

variable {z : State n d} {y : ℝ → State n d}

theorem Segment.truncate (h : Segment m z T x) (ht : t ∈ uIcc 0 T) :
    Segment m z t x :=
  ⟨h.1, fun s hs => h.2 s (uIcc_subset_uIcc_left ht hs)⟩

theorem Segment.unique (hx : Segment m z T x) (hy : Segment m z T y) :
    x T = y T := by
  let K := x '' uIcc 0 T ∪ y '' uIcc 0 T
  have cx : ContinuousOn x (uIcc 0 T) := fun s hs =>
    (hx.2 s hs).2.continuousAt.continuousWithinAt
  have cy : ContinuousOn y (uIcc 0 T) := fun s hs =>
    (hy.2 s hs).2.continuousAt.continuousWithinAt
  have hk : IsCompact K :=
    (isCompact_uIcc.image_of_continuousOn cx).union (isCompact_uIcc.image_of_continuousOn cy)
  have hl : LocallyLipschitzOn K (field m) := by
    intro w hw
    have hr : Regular w := by
      rcases hw with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
      · exact (hx.2 s hs).1
      · exact (hy.2 s hs).1
    obtain ⟨L, s, hs, hL⟩ := (smooth (m := m) hr).exists_lipschitzOnWith
    exact ⟨L, s, mem_nhdsWithin_of_mem_nhds hs, hL⟩
  obtain ⟨L, hL⟩ := hl.exists_lipschitzOnWith_of_compact hk
  have h0 := hx.1.trans hy.1.symm
  rcases le_total 0 T with h | h
  · unfold Segment at hx hy
    rw [uIcc_of_le h] at hx hy cx cy
    apply ODE_solution_unique_of_mem_Icc_right (v := fun _ => field m) (s := fun _ => K)
      (fun _ _ => hL) cx (fun s hs => (hx.2 s (Ico_subset_Icc_self hs)).2.hasDerivWithinAt)
      (fun s hs => Or.inl ⟨s, (uIcc_of_le h).symm ▸ Ico_subset_Icc_self hs, rfl⟩)
      cy (fun s hs => (hy.2 s (Ico_subset_Icc_self hs)).2.hasDerivWithinAt)
      (fun s hs => Or.inr ⟨s, (uIcc_of_le h).symm ▸ Ico_subset_Icc_self hs, rfl⟩)
      h0 (right_mem_Icc.mpr h)
  · unfold Segment at hx hy
    rw [uIcc_of_ge h] at hx hy cx cy
    apply ODE_solution_unique_of_mem_Icc_left (v := fun _ => field m) (s := fun _ => K)
      (fun _ _ => hL) cx (fun s hs => (hx.2 s (Ioc_subset_Icc_self hs)).2.hasDerivWithinAt)
      (fun s hs => Or.inl ⟨s, (uIcc_of_ge h).symm ▸ Ioc_subset_Icc_self hs, rfl⟩)
      cy (fun s hs => (hy.2 s (Ioc_subset_Icc_self hs)).2.hasDerivWithinAt)
      (fun s hs => Or.inr ⟨s, (uIcc_of_ge h).symm ▸ Ioc_subset_Icc_self hs, rfl⟩)
      h0 (left_mem_Icc.mpr h)

theorem patch_at (hx : Solves m x t) (hy : Solves m y t) (h : y t = x t)
    (A : Set ℝ) [DecidablePred (· ∈ A)] :
    Solves m (A.piecewise x y) t := by
  have he : A.piecewise x y t = x t := by simp [piecewise, h]
  unfold Solves
  rw [he]
  refine ⟨hx.1, ?_⟩
  have hy' := hy.2
  rw [h] at hy'
  have h₁ := hx.2.hasDerivWithinAt (s := A) |>.congr
    (f₁ := A.piecewise x y) (fun _ hs => piecewise_eq_of_mem _ _ _ hs) he
  have h₂ := hy'.hasDerivWithinAt (s := Aᶜ) |>.congr
    (f₁ := A.piecewise x y) (fun _ hs => piecewise_eq_of_notMem _ _ _ hs) (he.trans h.symm)
  simpa using h₁.union h₂

theorem Solves_congr (h : Solves m x t) (he : y =ᶠ[𝓝 t] x) : Solves m y t := by
  unfold Solves
  rw [he.eq_of_nhds]
  exact ⟨h.1, h.2.congr_of_eventuallyEq he⟩

/-- Keep the old path up to the end and the local solution beyond it.
For a nonzero endpoint we shrink the neighbourhood to preserve its sign. -/
theorem Segment.extend (hx : Segment m z T x) :
    ∃ w, ∀ᶠ s in 𝓝 T, Segment m z s w ∧ Solves m w s := by
  classical
  have hT := hx.2 T right_mem_uIcc
  obtain ⟨y, hy, ε, he, hsol⟩ := local_solution (m := m) hT.1 T
  by_cases hzero : T = 0
  · subst T
    refine ⟨y, ?_⟩
    filter_upwards [Ioo_mem_nhds (sub_lt_self (0 : ℝ) he) (lt_add_of_pos_right 0 he)] with s hs
    exact ⟨⟨hy.trans hx.1, fun t ht => hsol t (by grind [mem_uIcc])⟩, hsol s hs⟩
  have hv : ∀ᶠ s in 𝓝 T, 0 < T ∧ 0 < s ∨ T < 0 ∧ s < 0 := by
    rcases lt_or_gt_of_ne hzero with h | h
    · filter_upwards [Iio_mem_nhds h] with s hs using Or.inr ⟨h, hs⟩
    · filter_upwards [Ioi_mem_nhds h] with s hs using Or.inl ⟨h, hs⟩
  let A := if 0 ≤ T then Iic T else Ici T
  have hA : (0 : ℝ) ∈ A := by unfold A; split <;> simp <;> grind
  let w := A.piecewise x y
  have hw : ∀ s ∈ Ioo (T - ε) (T + ε), (0 < T ∧ 0 < s ∨ T < 0 ∧ s < 0) →
      ∀ t ∈ uIcc 0 s, Solves m w t := by
    intro s hs hsign t ht
    rcases eq_or_ne t T with rfl | hn
    · exact patch_at hT (hsol _ (by constructor <;> linarith)) hy A
    by_cases ha : t ∈ A
    · have hmem : A ∈ 𝓝 t := by
        dsimp [A] at ha ⊢
        split <;> rename_i hvv <;> simp [hvv] at ha
        · exact Iic_mem_nhds (lt_of_le_of_ne ha hn)
        · exact Ici_mem_nhds (lt_of_le_of_ne ha hn.symm)
      refine Solves_congr (hx.2 t ?_) ?_
      · simp only [A] at ha
        grind [mem_uIcc]
      · filter_upwards [hmem] with r hr
        exact piecewise_eq_of_mem _ _ _ hr
    · have hclosed : IsClosed A := by unfold A; split; exact isClosed_Iic; exact isClosed_Ici
      refine Solves_congr (hsol t ?_) ?_
      · simp only [A] at ha
        grind [mem_uIcc]
      · filter_upwards [hclosed.isOpen_compl.mem_nhds ha] with r hr
        exact piecewise_eq_of_notMem _ _ _ hr
  refine ⟨w, ?_⟩
  filter_upwards [Ioo_mem_nhds (sub_lt_self T he) (lt_add_of_pos_right T he), hv] with s hs hvv
  exact ⟨⟨(piecewise_eq_of_mem _ _ _ hA).trans hx.1, hw s hs hvv⟩, hw s hs hvv s right_mem_uIcc⟩

def reachable (m : Fin n → ℝ) (z : State n d) : Set ℝ :=
  {t | ∃ x, Segment m z t x}

open Classical in
def orbit (m : Fin n → ℝ) (z : State n d) (t : ℝ) : State n d :=
  if h : t ∈ reachable m z then h.choose t else z

theorem orbit_eq (hx : Segment m z T x) : orbit m z T = x T := by
  have h : T ∈ reachable m z := ⟨x, hx⟩
  rw [orbit, dite_eq_left h]
  exact Segment.unique h.choose_spec hx

theorem orbit_solves (ht : t ∈ reachable m z) : Solves m (orbit m z) t := by
  obtain ⟨x, hx⟩ := ht
  obtain ⟨w, hw⟩ := hx.extend
  refine Solves_congr hw.self_of_nhds.2 ?_
  filter_upwards [hw] with s hs
  exact orbit_eq hs.1

/-- A nonglobal solution has a finite endpoint in at least one direction.
A frontier point of the open interval of reachable times serves as that endpoint. -/
theorem continuation (m : Fin n → ℝ) (z : State n d) (hz : Regular z)
    (hng : ¬ Global m z) : ∃ x T, FiniteEnd m z x T := by
  obtain ⟨y, hy, ε, he, hsol⟩ := local_solution (m := m) hz 0
  have hseg : Segment m z 0 y := by
    refine ⟨hy, ?_⟩
    simpa using hsol 0 (by constructor <;> linarith)
  have h0 : (0 : ℝ) ∈ reachable m z := ⟨y, hseg⟩
  have heq := (orbit_eq hseg).trans hy
  have ho : IsOpen (reachable m z) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro t ⟨x, hx⟩
    obtain ⟨w, hw⟩ := Segment.extend hx
    filter_upwards [hw] with s hs using ⟨w, hs.1⟩
  have hn : reachable m z ≠ univ := by
    intro h
    exact hng ⟨_, heq, fun t => orbit_solves (by rw [h]; trivial)⟩
  obtain ⟨T, hT⟩ := nonempty_frontier_iff.mpr ⟨⟨0, h0⟩, hn⟩
  rw [frontier, ho.interior_eq] at hT
  refine ⟨orbit m z, T, heq, ?_, ?_, fun h => hT.2 h⟩
  · rintro rfl
    exact hT.2 h0
  · rintro t ⟨ht, hne⟩
    apply orbit_solves
    rcases lt_or_gt_of_ne (show t ≠ T from hne) with h | h
    · obtain ⟨s, hs, x, hx⟩ := mem_closure_iff.mp hT.1 (Ioi t) isOpen_Ioi h
      exact ⟨x, Segment.truncate hx (by grind [mem_uIcc])⟩
    · obtain ⟨s, hs, x, hx⟩ := mem_closure_iff.mp hT.1 (Iio t) isOpen_Iio h
      exact ⟨x, Segment.truncate hx (by grind [mem_uIcc])⟩

end Cited

/-- Specialize the published result at the indicated positive masses and dimension. -/
def FleischerKnauf : Prop :=
  ∀ (n d : ℕ), 2 ≤ n → 2 ≤ d → ∀ m : Fin n → ℝ, (∀ i, 0 < m i) → FKCollisionNull d m

theorem inputs_of_cited (fk : FleischerKnauf) (hn : 2 ≤ n) (hd : 2 ≤ d) (hm : ∀ i, 0 < m i)
    (generic : ∀ᵐ z : State n d, 2 * (n - 3) < (angular m z).rank)
    (growth : ∀ (z : State n d) x T, FiniteEnd m z x T →
      2 * (n - 3) < (angular m z).rank → Capped m x T)
    (endpoint : ∀ (z : State n d) x T, FiniteEnd m z x T →
      2 * (n - 3) < (angular m z).rank → Capped m x T → Collision x T) :
    Inputs d m :=
  ⟨Cited.continuation m, generic, growth, endpoint,
    Cited.collisionNull hm (fk n d hn hd m hm)⟩

#print axioms Cited.continuation
#print axioms Cited.collisionNull
#print axioms inputs_of_cited
end RankThreshold

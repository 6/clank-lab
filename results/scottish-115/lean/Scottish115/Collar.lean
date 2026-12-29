import Scottish115.Periodicity

noncomputable section
open Set Topology Filter
namespace Scottish115.Ribbon
open Hopf
variable {p q : S3} {T : S3 ≃ₜ S3} {Q : ℕ} {B : Base p q T Q}

namespace Curves
variable (C : Curves B)

/-- Near a coincidence at the cores, bring the right-hand parameter into
the same inverse-function chart by a locally fixed number of periods. -/
private theorem pairwise_near (m n : Mark p q) (s t : ℝ) :
    ∀ᶠ y : (D₂ × D₂) × (ℝ × ℝ) in 𝓝 ((0,0),(s,t)),
      C.chart m y.2.1 y.1.1 = C.chart n y.2.2 y.1.2 →
      m = n ∧ y.1.1 = y.1.2 ∧ Modulo Q y.2.1 y.2.2 := by
  let L := fun y : (D₂ × D₂) × (ℝ × ℝ) => (y.2.1,y.1.1)
  let R := fun y : (D₂ × D₂) × (ℝ × ℝ) => (y.2.2,y.1.2)
  have hl : Continuous L := by unfold L; fun_prop
  have hr : Continuous R := by unfold R; fun_prop
  by_cases h : C.chart m s 0 = C.chart n t 0
  · obtain ⟨rfl,j,hj⟩ := C.core_sep h
    obtain ⟨W,hw,hi⟩ := local_injection (C.smooth m) (C.ne m s) (C.regular m s)
    let R' := fun y : (D₂ × D₂) × (ℝ × ℝ) => (y.2.2 + j * Q, y.1.2)
    have hr' : Continuous R' := by unfold R'; fun_prop
    have hW : W ∈ 𝓝 (R' ((0,0),(s,t))) := by simpa [R', ← hj] using hw
    have hU : W ∈ 𝓝 (L ((0,0),(s,t))) := hw
    filter_upwards [hl.continuousAt.preimage_mem_nhds hU,
      hr'.continuousAt.preimage_mem_nhds hW] with y h₁ h₂
    intro he
    have hm : Modulo Q (y.2.2+j*Q) y.2.2 := ⟨j,rfl⟩
    have hxy : L y = R' y := hi h₁ h₂ (he.trans (C.periodic m hm _).symm)
    exact ⟨rfl, congrArg Prod.snd hxy, j, congrArg Prod.fst hxy⟩
  · let y : (D₂ × D₂) × (ℝ × ℝ) := ((0,0),(s,t))
    have h₁ : ContinuousAt (diskMap (C.g m) ∘ L) y :=
      (C.core_cont m s).comp (f := L) (hl.continuousAt (x := y))
    have h₂ : ContinuousAt (diskMap (C.g n) ∘ R) y :=
      (C.core_cont n t).comp (f := R) (hr.continuousAt (x := y))
    have hne : (diskMap (C.g m) ∘ L) y ≠ (diskMap (C.g n) ∘ R) y := h
    filter_upwards [(h₁.dist h₂).eventually_ne (dist_ne_zero.mpr hne)] with z hz
    exact fun e => (hz (dist_eq_zero.mpr e)).elim

theorem inj_near :
    ∀ᶠ u : D₂ × D₂ in 𝓝 (0,0), ∀ m n s t, C.chart m s u.1 = C.chart n t u.2 →
      m = n ∧ u.1 = u.2 ∧ Modulo Q s t := by
  refine eventually_all.mpr fun m => eventually_all.mpr fun n => ?_
  let K := Icc (0:ℝ) (0+Q)
  have h : ∀ᶠ u : D₂ × D₂ in 𝓝 (0,0), ∀ v ∈ K ×ˢ K,
      C.chart m v.1 u.1 = C.chart n v.2 u.2 → m = n ∧ u.1 = u.2 ∧ Modulo Q v.1 v.2 :=
    (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      (fun v _ => C.pairwise_near m n v.1 v.2)
  filter_upwards [h] with u hu
  intro s t e
  have hQ : 0 < (Q:ℝ) := by exact_mod_cast B.pos
  obtain ⟨a,ha,hsa⟩ := modulo_rep hQ s 0
  obtain ⟨b,hb,htb⟩ := modulo_rep hQ t 0
  rw [C.periodic m hsa, C.periodic n htb] at e
  obtain ⟨hm,hd,i,hi⟩ := hu (a,b) ⟨ha,hb⟩ e
  obtain ⟨j,hj⟩ := hsa
  obtain ⟨k,hk⟩ := htb
  exact ⟨hm,hd,j+i-k,by dsimp at hi; push_cast; linarith⟩


theorem open_near :
    ∀ᶠ u : D₂ in 𝓝 0, ∀ m (t : ℝ), strip (C.g m) (t,u) ≠ 0 ∧
      (t ∈ Icc (0:ℝ) (0+Q) → OpenAt (diskMap (C.g m)) (t,u)) := by
  refine eventually_all.mpr fun m => ?_
  have h : ∀ᶠ u : D₂ in 𝓝 0, ∀ t ∈ Icc (0:ℝ) (0+Q),
      strip (C.g m) (t,u) ≠ 0 ∧ OpenAt (diskMap (C.g m)) (t,u) := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro t _
    have hg := local_properties (C.smooth m) (C.ne m t) (C.regular m t)
    have hc : Tendsto Prod.swap (𝓝 ((0:D₂),t)) (𝓝 (t,0)) := continuous_swap.continuousAt
    filter_upwards [hc.eventually hg] with x hx
    exact ⟨hx.1,hx.2.2⟩
  filter_upwards [h] with u hu
  intro t
  obtain ⟨a,ha,hmod⟩ := modulo_rep (show 0 < (Q:ℝ) by exact_mod_cast B.pos) t 0
  exact ⟨by rw [C.periodic_strip m hmod]; exact (hu a ha).1, fun ht => (hu t ht).2⟩

theorem close_near (c : ∀ m : Mark p q, Path m.val (T m.val)) {τ : ℝ}
    (h : ∀ m (t : unitInterval), dist (B.H (C.chart m t 0)) (c m t) < τ) :
    ∀ᶠ u : D₂ in 𝓝 0, ∀ m (t : unitInterval), dist (B.H (C.chart m t u)) (c m t) < τ := by
  refine eventually_all.mpr fun m => ?_
  refine (isCompact_univ.eventually_forall_of_forall_eventually
    (x₀ := (0:D₂)) (P := fun u (t : unitInterval) =>
      dist (B.H (C.chart m t u)) (c m t) < τ) ?_).mono (fun u hu t => hu t trivial)
  intro t _
  let L := fun v : D₂ × unitInterval => (v.2.val,v.1)
  have hL : Continuous L := by unfold L; fun_prop
  have hd : ContinuousAt (diskMap (C.g m) ∘ L) (0,t) :=
    (C.core_cont m t).comp (f := L) (hL.continuousAt (x := (0,t)))
  exact ((B.H.continuous.continuousAt.comp hd).dist
    ((c m).continuous.comp continuous_snd).continuousAt).eventually
      (gt_mem_nhds (h m t))

/-- A single width, after the period, paths and tolerance have all been fixed. -/
structure Width (c : ∀ m : Mark p q, Path m.val (T m.val)) (τ : ℝ) where
  d : ℝ
  pos : 0 < d
  sep : ∀ u v : D₂, ‖u‖ ≤ d → ‖v‖ ≤ d → ∀ m n s t, C.chart m s u = C.chart n t v →
      m = n ∧ u = v ∧ Modulo Q s t
  ne : ∀ u : D₂, ‖u‖ ≤ d → ∀ m t, strip (C.g m) (t,u) ≠ 0
  opens : ∀ u : D₂, ‖u‖ ≤ d → ∀ m t, t ∈ Icc (0:ℝ) (0+Q) →
      OpenAt (diskMap (C.g m)) (t,u)
  near : ∀ u : D₂, ‖u‖ ≤ d → ∀ m (t : unitInterval), dist (B.H (C.chart m t u)) (c m t) < τ

theorem has_width (c : ∀ m : Mark p q, Path m.val (T m.val)) {τ : ℝ}
    (h : ∀ m (t : unitInterval), dist (B.H (C.chart m t 0)) (c m t) < τ) :
    Nonempty (C.Width c τ) := by
  obtain ⟨a, ha, na⟩ := Metric.eventually_nhds_iff.mp C.inj_near
  obtain ⟨b, hb, nb⟩ := Metric.eventually_nhds_iff.mp (C.open_near.and (C.close_near c h))
  obtain ⟨d, hd, hm⟩ := exists_between (lt_min ha hb)
  have H {u : D₂} (hu : ‖u‖ ≤ d) : dist u 0 < min a b := by simpa using hu.trans_lt hm
  refine ⟨d, hd, fun u v hu hv => na (y := (u,v)) ?_,
    fun _ hu m t => ((nb (lt_min_iff.mp (H hu)).2).1 m t).1,
    fun _ hu m t => ((nb (lt_min_iff.mp (H hu)).2).1 m t).2,
    fun _ hu => (nb (lt_min_iff.mp (H hu)).2).2⟩
  exact max_lt (lt_min_iff.mp (H hu)).1 (lt_min_iff.mp (H hv)).1

end Curves
end Scottish115.Ribbon

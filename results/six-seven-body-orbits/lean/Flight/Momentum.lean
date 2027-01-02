import Flight.UniformSlab

/-! # Simultaneous control of ejections by the departure estimate

Only the starting closest-pair speed is used. The radii between the
start and the putative violation may pass below h any number of times.
The continuation uses the orbit on its actual half-open lifetime. -/

noncomputable section
namespace SixSeven.Flight
open NBody MeasureTheory Filter Set
open scoped Topology

variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {K H M T L v V a b c C : ℝ} {z : FullPhase (Fin n)} {q u : ℝ → Config (Fin n)}

structure Corridor (K v : ℝ) (d : Triple n) (q u : ℝ → Config (Fin n)) (a b : ℝ) : Prop where
  radius : ∀ t ∈ Icc a b, d.S hm (q t) ≤ 2*s n v
  sep : ∀ t ∈ Icc a b, d.Qge hm (q t) (qScale n v)
  speed : ∀ t ∈ Icc a b, d.OuterBound hm (u t) (K*v)
  position : ∀ t ∈ Icc a b, d.OuterBound hm (q t) (K*v)
  start : d.Closest (q a) → ‖d.p hm (u a)‖ ≤ K*v

lemma launch_slab (hα : α = 1) (hv : 1 ≤ v) (d : Triple n)
    (hz : z ∈ Ending m M T) (hex : z ∉ BoundedEnding hm M T)
    (hL : ¬ Reaches m z L) (hT : L ≤ T) (h₀ : (q 0,u 0) = z) (hr : Regular m q u (Ico 0 L))
    (he : ∀ t ∈ Ico 0 L, |totalEnergy m (q t) (u t)| ≤ H)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < L) (hg : Corridor hm K v d q u a b)
    (hs : h n v ≤ d.S hm (q b)) (hc : d.Closest (q b))
    (hp : ‖d.p hm (u b)‖ ∈ Icc V (2*V)) (hv' : K*v < V/2)
    (h : CanLaunch d hm K H T c C v V) :
    ∃ l r, 0 ≤ l ∧ r < L ∧ l < r ∧ d.S hm (q l) = s n V ∧ d.S hm (q r) = 2*s n V ∧
      ∀ t ∈ Ioc l r, outgoing hm c C V d (q t,u t) ∧ V/2 ≤ ‖d.p hm (u t)‖ := by
  obtain ⟨B,Δ,h,hx,hy,hsmall⟩ := h
  have hw := h.runway
  have hv₀ := zero_lt_one.trans_le hv
  have hq : 0 < qScale n v := Real.rpow_pos_of_pos hv₀ _
  have hi : Icc a b ⊆ Ico 0 L := fun _ ht => ⟨ha.trans ht.1,ht.2.trans_lt hb⟩
  have hsep t ht := (le_separation d hm).mpr ⟨qScale_le_one n hv,hg.sep t ht⟩
  have hf : FastRegion d hm B V (qScale n v/2) (2*(K*v)) H q u (Icc a b) := by
    refine ⟨hw.threshold,hw.positive,hw.high,hw.gap,hr.mono hi,fun t ht =>
      ((le_separation d hm).mp ((half_le_self hq.le).trans (hsep t ht))).2,?_,?_,
      fun _ ht => he _ (hi ht)⟩
    · exact fun t ht i h => (d.member_le hm h _).trans ((mul_le_mul_of_nonneg_left
        (hg.radius t ht) (upper_pos hm d).le).trans hsmall)
    exact fun t ht => (outer_iff d hm).mpr fun i => ((outer_iff d hm).mp
      (hg.speed t ht) i).trans (by linarith [hw.speed])
  obtain ⟨x,hxt,hlaunch⟩ := hf.launch hα hab (fun e => (hg.start e).trans_lt hv')
    (hx.trans_le hs) hc hp
  have hx₀ := ha.trans hxt.1
  have hbm := right_mem_Icc.mpr hab
  obtain ⟨y,hyt,hf',hl',hy'⟩ := hw.complete hα hz hex hL h₀ hr hx₀ hb he
    (hf.mono (Icc_subset_Icc_left hxt.1)) hlaunch (by linarith [hsep b hbm])
    (hg.speed b hbm) hp (hx.trans_le hs) (hy.trans hs)
  obtain ⟨l,r,hl,hr',he'⟩ := hf'.slab hα h hl' (hg.position x hxt)
    (by linarith [hyt.2]) hy'
  exact ⟨l,r,hx₀.trans hl,hr'.trans_lt hyt.2,he'⟩

def MomentumCap (K H T v : ℝ) (z : FullPhase (Fin n)) : Prop :=
  ∀ L : ℝ, L ≤ T → ¬ Reaches m z L → ∀ q u : ℝ → Config (Fin n),
    (q 0,u 0) = z → Regular m q u (Ico 0 L) →
    (∀ t ∈ Ico 0 L, |totalEnergy m (q t) (u t)| ≤ H) →
    ∀ (d : Triple n) (a b : ℝ), 0 ≤ a → a ≤ b → b < L → Corridor hm K v d q u a b →
      h n v ≤ d.S hm (q b) → d.Closest (q b) → ‖d.p hm (u b)‖ ≤ (16*K)*v

theorem momentum_cap (hα : α = 1) (hK : 1 ≤ K) (H : ℝ)
    (hd : ∀ c C : ℝ, 0 < c → 0 < C → DepartureEstimate hm M T c C) :
    ∃ bad : ℝ → Set (FullPhase (Fin n)), Tendsto (fun v => volume (bad v)) atTop (𝓝 0) ∧
      ∀ᶠ v in atTop, ∀ z ∈ Ending m M T, z ∉ bad v → z ∉ BoundedEnding hm M T →
        MomentumCap hm K H T v z := by
  obtain ⟨c,C,hc,hC,h⟩ := all_slab hm hK H T
  obtain ⟨bad,hbad,hw⟩ := no_full_crossing hm hα hc hC (hd c C hc hC)
  refine ⟨bad,hbad,?_⟩
  filter_upwards [hw,h,eventually_ge_atTop 1] with v hw h hv z hz hg hex
  intro L hT hL q u h₀ hr he d a b ha hab hb hf hs hcl
  by_contra! hp
  have hv' := zero_lt_one.trans_le hv
  have hk := le_mul_of_one_le_left hv'.le hK
  obtain ⟨j,⟨hj,hj'⟩,-⟩ := existsUnique_scale hv'
    (show v ≤ ‖d.p hm (u b)‖ by linarith)
  obtain ⟨l,r,hl,hr',hlt,h₁,h₂,h₃⟩ := launch_slab hm hα hv d hz hex hL hT h₀ hr he ha hab hb
    hf hs hcl ⟨hj,hj'.le⟩ (by linarith) (h d _ (by linarith))
  exact hw z hz hg r q u ⟨hl.trans hlt.le,hr'.le.trans hT⟩ h₀
    (hr.mono fun _ ht => ⟨ht.1,ht.2.trans_lt hr'⟩) j l r d hl le_rfl hlt h₁ h₂ h₃

end SixSeven.Flight

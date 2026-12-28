import LocalArc
import FlowCut
import ClockPaths

/-! Repair the rank clocks and discard flow outside the positive-flow source component
separately on each phase. Both endpoints belong to the phase. -/

namespace Traffic.RepairArc
open Set PhaseRank

private theorem clock_zero {m : ℕ} (p : Profile m) : clock p 0 = 0 := by
  simpa [time, stamp] using clock_time p 0

private theorem inside {m : ℕ} (hm : 0 < m) (i : Fin m) {z : ℝ}
    (hz : z ∈ Icc (time m i.val) (time m (i.val + 1))) : z ∈ Icc (0 : ℝ) 1 := by
  refine ⟨le_trans ?_ hz.1, hz.2.trans ?_⟩
  · unfold time
    positivity
  · rw [← time_end hm]
    exact time_mono m i.isLt

/-- A positive-flow path from the source pins down every repaired label on it. -/
private theorem on_used {G : Network} {w : G.E → ℝ} {L U : G.V → ℝ}
    (hs : U G.src = L G.src) (hl : ∀ v, L v ≤ U v)
    (hu : ∀ e, U (G.head e) ≤ max (L (G.head e)) (U (G.tail e) + G.delay e))
    (ha : ∀ e, 0 < w e → L (G.tail e) + G.delay e ≤ L (G.head e))
    {v : G.V} (hv : FlowCut.Used G w v) : U v = L v := by
  induction hv with
  | start => exact hs
  | @step e _ he ih =>
    apply le_antisymm _ (hl _)
    apply (hu e).trans
    rw [ih, max_eq_left (ha e he)]

/-- If two phase slopes are proportional, the corresponding affine difference is constant. -/
private theorem affine {m : ℕ} (f p : Profile m) (i : Fin m) (k : ℝ)
    (h : f i = k * p i) {z : ℝ} (hz : z ∈ Icc (time m i.val) (time m (i.val+1))) :
    clock f z - k * clock p z = clock f (time m i.val) - k * clock p (time m i.val) := by
  rw [clock_phase f i hz, clock_phase p i hz, clock_time, clock_time, h]
  ring

theorem repair (G : Network) (m : ℕ) (ph : Phases G m) :
    ∃ (U : G.V → ℝ → ℝ) (X : G.E → ℝ → ℝ),
      (∀ v, ContinuousOn (U v) (Icc 0 1) ∧ StrictMonoOn (U v) (Icc 0 1)) ∧
      (∀ v, 0 ≤ U v 0) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, U G.src z = z / G.rate ∧ U G.dst z = z ∧
        ∀ v, ClockPaths.Reach G U z v) ∧
      (∀ e, X e 0 = 0) ∧
      (∀ z ∈ Icc (0 : ℝ) 1, G.div (fun e => X e z) = G.flux z) ∧
      (∀ e, U (G.head e) 0 ≤ U (G.tail e) 0 + G.delay e) ∧
      (∀ e, LocalArc.Local m (G.cap e) (G.delay e) (U (G.tail e)) (U (G.head e)) (X e)) := by
  obtain ⟨hm, ha, p, x, hp, hsd, hc, hd⟩ := ph
  let L := fun v => clock (p v)
  let w := fun (i : Fin m) (e : G.E) => G.cap e * x e i
  let f : G.E → Profile m := fun e i => FlowCut.trimmed G (w i) e
  have hw (i : Fin m) (e : G.E) : 0 ≤ w i e := by
    apply mul_nonneg (G.capPos e).le
    rcases compatible_phase (hc e) i with ⟨_, h⟩ | ⟨_, h⟩
    · exact h.ge
    · exact h.symm ▸ (hp (G.head e) i).le
  have active (i : Fin m) (e : G.E) (he : 0 < w i e) :
      (∀ z ∈ Icc (time m i.val) (time m (i.val+1)),
        L (G.tail e) z + G.delay e ≤ L (G.head e) z) ∧ x e i = p (G.head e) i := by
    rcases compatible_phase (hc e) i with ⟨_, h⟩ | h
    · simp [w, h] at he
    · exact h
  obtain ⟨U, hreg, hU⟩ := ClockPaths.exists_clocks G ha L
    (fun v => ⟨clock_continuousOn _, clock_strictMonoOn hm (hp v)⟩)
  have fixed (i : Fin m) {v : G.V} (hv : FlowCut.Used G (w i) v)
      {z : ℝ} (hz : z ∈ Icc (time m i.val) (time m (i.val+1))) : U v z = L v z := by
    have h := inside hm i hz
    obtain ⟨hs, hl, hu, _⟩ := hU z h.1 h.2
    exact on_used (L := fun a => L a z) (U := fun a => U a z) hs hl hu
      (fun e he => (active i e he).1 z hz) hv
  have h0 := hU 0 le_rfl zero_le_one
  have u0 (v : G.V) : 0 ≤ U v 0 := (clock_zero (p v)).symm.le.trans (h0.2.1 v)
  refine ⟨U, fun e => clock (f e), hreg, u0, ?_, fun e => clock_zero _, ?_, ?_, ?_⟩
  · intro z hz
    obtain ⟨i, hi⟩ := exists_phase hm hz
    have hsrc : p G.src = flat m (1 / G.rate) := funext fun a => (hsd a).1
    have hdst : p G.dst = flat m 1 := funext fun a => (hsd a).2
    obtain ⟨hs, _, _, hr⟩ := hU z hz.1 hz.2
    refine ⟨hs.trans ?_, (fixed i (FlowCut.used_dst (hw i) (hd i)) hi).trans ?_, hr⟩
    · change clock (p G.src) z = _
      rw [hsrc, clock_flat hm _ hz, ← mul_div_assoc, mul_one]
    · change clock (p G.dst) z = _
      rw [hdst, clock_flat hm _ hz, mul_one]
  · intro z hz
    exact funext (clock_flux hm G f (fun i => FlowCut.trimmed_flux (hw i) (hd i)) hz)
  · intro e
    apply (h0.2.2.1 e).trans
    apply max_le _ le_rfl
    exact (clock_zero (p (G.head e))).le.trans (add_nonneg (u0 _) (G.delayNN e))
  · intro e i
    dsimp only
    have hleft : time m i.val ∈ Icc (time m i.val) (time m (i.val+1)) :=
      ⟨le_rfl, time_mono m (Nat.le_succ _)⟩
    rcases (FlowCut.trimmed_nonneg (hw i) e).eq_or_lt with hzro | he
    · left
      intro z hz
      have h := inside hm i hz
      obtain ⟨_, hl, hu, _⟩ := hU z h.1 h.2
      have hle : L (G.head e) z ≤ L (G.tail e) z + G.delay e := by
        rcases compatible_phase (hc e) i with ⟨hfree, _⟩ | ⟨_, hx⟩
        · exact hfree z hz
        -- A discarded positive edge has equal raw labels at every rank in this phase.
        have hpos : 0 < w i e := by
          unfold w
          rw [hx]
          exact mul_pos (G.capPos e) (hp _ _)
        have hnot : ¬ FlowCut.Used G (w i) (G.tail e) := by
          intro ht
          exact hpos.ne (hzro.trans (FlowCut.trimmed_eq ht))
        have mono (a : G.E) (hpos' : 0 < w i a) : L (G.tail a) z ≤ L (G.head a) z :=
          (le_add_of_nonneg_right (G.delayNN a)).trans ((active i a hpos').1 z hz)
        have heq := FlowCut.flat_of_not_used (hw i) (hd i) (L := fun v => L v z)
          mono hpos hnot
        exact heq.le.trans (le_add_of_nonneg_right (G.delayNN e))
      refine ⟨(hu e).trans (max_le (hle.trans (add_le_add_left (hl _) _)) le_rfl), ?_⟩
      have hf : f e i = 0 := hzro.symm
      rw [clock_phase (f e) i hz, clock_time, hf, mul_zero, add_zero]
    · right
      obtain ⟨ht, hh⟩ := FlowCut.trimmed_pos he
      have hf : f e i = w i e := FlowCut.trimmed_eq ht
      have hpos : 0 < w i e := he.trans_eq hf
      obtain ⟨hae, hx⟩ := active i e hpos
      constructor
      · intro z hz
        rw [fixed i ht hz, fixed i hh hz, fixed i hh hleft]
        refine ⟨hae z hz, affine (f e) (p (G.head e)) i (G.cap e) ?_ hz⟩
        rw [hf]
        exact congrArg (G.cap e * ·) hx
      · refine ⟨w i e / p (G.tail e) i, (div_pos hpos (hp _ _)).le, ?_⟩
        intro z hz
        rw [fixed i ht hz, fixed i ht hleft]
        exact affine (f e) (p (G.tail e)) i _ (by rw [hf, div_mul_cancel₀ _ (hp _ _).ne']) hz

end Traffic.RepairArc

#print axioms Traffic.RepairArc.repair

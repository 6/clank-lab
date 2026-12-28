import PairBlock

/-! Uniform bound on the mixed terms. The number of stamps cancels
the clock mesh in the mixed factor. Only the stage law remains. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open scoped Classical
open Schedule DyadLaw Finset Real
variable {d : Data} (a : Scale d) (K L W : ℕ) (t v r : ℝ)

def Scale.blockBudget (s : ℕ) :=
  d.span/d.C.ν * max (exp 1 * (2 * a.bill K L (k d.N s) W t v)) 0

def Scale.mixedBudget :=
  (stages d.N).avg fun s => d.mixedFactor r * ((2:ℝ)^s * a.blockBudget K L W t v s)

variable {a K L W t v r} {J s B : ℕ} {c b : ℝ} {Y : Prices d.g.m}

theorem fits.block_budget (h : d.fits (k d.N s) B) (ht : Tests d.g Y)
    (m : d.MarginsOK K (J+5) L c b t) (bw : a.Window W v)
    (hf : a.fineTick) (hc : 2*a.c ≤ d.δ) (j : ℕ) :
    (shifts d.T.prefix_pos).avg (fun i => a.blockTotal Y K J ⟨s,j,i⟩ B) ≤
      a.blockBudget K L W t v s := by
  let y := DyadLaw.L d.R s + j
  let U := d.liveKeys (k d.N s) y B
  let M := max (exp 1 * (2 * a.bill K L (k d.N s) W t v)) 0
  change (shifts d.T.prefix_pos).avg (fun i => ∑ u ∈ U,
    a.slotTotal Y K J (k d.N s) y B u (z d.T.Z i)) ≤ _
  rw [Law.linear _ U (fun u i => a.slotTotal Y K J (k d.N s) y B u (z d.T.Z i))]
  refine le_trans (b := ∑ _ ∈ U, M) (sum_le_sum fun u hu =>
    (h.shift_total ht m bw hf (mem_filter.mp hu).2 hc).trans (le_max_left _ _)) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ d.sizes.hν).mpr
    (h.count y (k_pos ..))) (le_max_right _ _)

theorem Scale.Replay.mixed_mean (H : a.Replay K J r) (ht : Tests d.g Y)
    (m : d.MarginsOK K (J+5) L c b t) (bw : a.Window W v) (hf : a.fineTick) :
    d.draw.dist.avg (fun u =>
      (PinMass.natLaw d.sizes.ht H.step).avg (a.mixedCost Y.price r u.1 u.2)) ≤
        a.mixedBudget K L W t v r := by
  have hc : 2*a.c ≤ d.δ := by linarith only [H.floor,H.pos,H.small]
  let F (w : DyadLaw.Sample) := d.mixedFactor r *
    ∑ B ∈ range (2^w.1), a.blockTotal Y K J w B
  rw [Draw.dist,Law.joint_avg]
  refine le_trans (b := d.Q.avg F) (d.Q.mono ?_) ?_
  · intro w hw
    rw [Law.exchange,← (PinMass.natLaw d.sizes.ht H.step).const (F w)]
    exact Law.mono _ fun _ hp => H.mixed_sum ht hw hp
  rw [Q,DyadLaw.avg,Scale.mixedBudget]
  apply Law.mono
  intro u hu
  have hs : u ≤ d.N := Nat.le_of_lt_succ (mem_range.mp hu)
  rw [← (speeds d.hR u).const (d.mixedFactor r * _)]
  apply Law.mono
  intro j _
  unfold F
  rw [Law.scale]
  apply mul_le_mul_of_nonneg_left _ H.factor_nn
  rw [Law.linear _ (range (2^u)) (fun B i => a.blockTotal Y K J ⟨u,j,i⟩ B)]
  refine le_trans (b := ∑ _ ∈ range (2^u), a.blockBudget K L W t v u)
    (sum_le_sum (fun B hB => (block_fit hs (mem_range.mp hB)).block_budget ht m bw hf hc j)) ?_
  simp

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.fits.block_budget
#print axioms Traffic.V2.Dyadic.Data.Scale.Replay.mixed_mean

import NearTies
import NearTime

/-! One common expression for the two nearby budgets. The
multipliers for a direct change and for a pin are different. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open scoped Classical
open DyadLaw Finset Real
variable {d : Data} (a : Scale d) (K L W : ℕ) (t v r : ℝ)

def Scale.nearBlock (Y : Prices d.g.m) (J : ℕ) (w : DyadLaw.Sample) (B : ℕ) :=
  ∑ u ∈ d.nearKeys r (k d.N w.1) (d.speedIndex w) B,
    a.nearTotal Y K J (k d.N w.1) (d.speedIndex w) B (d.q w.1) u (d.B w).z

def Scale.nearRate (s : ℕ) :=
  d.nearSpan r/d.C.ν *
    max (exp 1 * (a.nearWidth K (d.q s) * a.bill K L (k d.N s) W t v)) 0

def Scale.nearBudget (γ : ℝ) :=
  (stages d.N).avg fun s => γ * ((2:ℝ)^s * a.nearRate K L W t v r s)

variable {a K L W t v r} {J s B : ℕ} {c b A : ℝ} {Y : Prices d.g.m}

theorem fits.near_budget (h : d.fits (k d.N s) B) (ht : Tests d.g Y)
    (m : d.MarginsOK K (J+5) L c b t) (bw : a.Window W v)
    (H : a.Near K J r A) (j : ℕ) :
    (shifts d.T.prefix_pos).avg (fun i => a.nearBlock K r Y J ⟨s,j,i⟩ B) ≤
      a.nearRate K L W t v r s := by
  let y := DyadLaw.L d.R s + j
  let U := d.nearKeys r (k d.N s) y B
  let M := max (exp 1 * (a.nearWidth K (d.q s) * a.bill K L (k d.N s) W t v)) 0
  change (shifts d.T.prefix_pos).avg (fun i => ∑ u ∈ U,
    a.nearTotal Y K J (k d.N s) y B (d.q s) u (z d.T.Z i)) ≤ _
  rw [Law.linear _ U (fun u i => a.nearTotal Y K J (k d.N s) y B (d.q s) u (z d.T.Z i))]
  refine le_trans (b := ∑ _ ∈ U, M) (sum_le_sum fun u hu =>
    (h.near_shift ht m bw H (mem_filter.mp hu).2).trans (le_max_left _ _)) ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right ((le_div_iff₀ d.sizes.hν).mpr
    (h.near_count y r (k_pos ..))) (le_max_right _ _)

theorem Scale.Near.budget (H : a.Near K J r A) (ht : Tests d.g Y)
    (m : d.MarginsOK K (J+5) L c b t) (bw : a.Window W v)
    (G : DyadLaw.Sample → (Fin d.g.m → ℕ) → ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (h : ∀ w ∈ d.Q.S, d.offsets.avg (G w) ≤
      γ * ∑ B ∈ range (2^w.1), a.nearBlock K r Y J w B) :
    d.draw.dist.avg (fun u => G u.1 u.2) ≤ a.nearBudget K L W t v r γ := by
  let F (w : DyadLaw.Sample) := γ * ∑ B ∈ range (2^w.1), a.nearBlock K r Y J w B
  rw [Draw.dist,Law.joint_avg]
  refine le_trans (b := d.Q.avg F) (d.Q.mono h) ?_
  rw [Q,DyadLaw.avg,Scale.nearBudget]
  apply Law.mono
  intro u hu
  have hs : u ≤ d.N := Nat.le_of_lt_succ (mem_range.mp hu)
  rw [← (speeds d.hR u).const (γ * _)]
  apply Law.mono
  intro j _
  unfold F
  rw [Law.scale]
  apply mul_le_mul_of_nonneg_left _ hγ
  rw [Law.linear _ (range (2^u)) (fun B i => a.nearBlock K r Y J ⟨u,j,i⟩ B)]
  refine le_trans (b := ∑ _ ∈ range (2^u), a.nearRate K L W t v r u)
    (sum_le_sum (fun B hB => (block_fit hs (mem_range.mp hB)).near_budget ht m bw H j)) ?_
  simp

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.fits.near_budget
#print axioms Traffic.V2.Dyadic.Data.Scale.Near.budget

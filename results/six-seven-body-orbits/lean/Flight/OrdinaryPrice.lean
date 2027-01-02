import Flight.Prices

/-! # Ordinary edges, slow edges and the lower cutoff on lengths -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Filter MeasureTheory Set Metric
open scoped ENNReal
set_option synthInstance.maxSize 3072
variable [Setting] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {i j : ι} {m : ι → ℝ} {B v z r : ℝ}
local notation "d" => Setting.d

omit [DecidableEq ι] in
lemma pay_ball {E : Set (FullPhase ι)} {A : ℝ} (b : Bin n v z)
    (hb : Up v (ballVolume d) 0.0001)
    (h : volume E ≤ ENNReal.ofReal A) (ha : Up v A r)
    (he : r+((z+0.0001)*d+0.0001) ≤ cost n d z) :
    Fits v (cost n d z) (E ×ˢ closedBall (0 : Space) (radius v z)) := by
  apply Fits.by_cost _ (b.upper (b.um ha (b.um (b.un b.p d) hb)) he)
  rw [Measure.volume_eq_prod,Measure.prod_prod,ENNReal.ofReal_mul ha.1,
    volume_closed_ball finrank_space _ b.pp.le]
  exact mul_le_mul_left h _

def tiny (m : ι → ℝ) (i j : ι) (B v z : ℝ) :=
  {u : FullPhase ι | ‖moment m u.1‖ ≤ B ∧ ‖moment m u.2‖ ≤ B ∧
    (∀ a b, ‖a‖ = 1 → ‖b‖ = 1 → |totalSpin m u.1 u.2 a b| ≤ B) ∧
    ‖u‖ ≤ width v ∧ ‖u.1 j-u.1 i‖ ≤ v^(-60:ℝ)} ×ˢ closedBall (0 : Space) (radius v z)

def plain (n : ℕ) (m : ι → ℝ) (i j : ι) (B v z : ℝ) :=
  mergedEdge m i j B (width v) (2*width v) (2*width v) (2*v^(-delta n)) ×ˢ
    closedBall (0 : Space) (radius v z)

def slow (m : ι → ℝ) (i j : ι) (B v z : ℝ) :=
  mergedEdge m i j B (width v) (2*v^(0.42:ℝ)) (speedCut v) (2*v^(0.04:ℝ)) ×ˢ
    closedBall (0 : Space) (radius v z)

theorem pay_unmarked (hm : ∀ l, 0 < m l) (hl : Low n d) (hc : Fintype.card ι = n-2)
    (hij : i ≠ j) (hB : 0 < B) :
    ∀ᶠ v in atTop, ∀ z, Bin n v z →
      Fits v (cost n d z) (tiny m i j B v z) ∧ Fits v (cost n d z) (plain n m i j B v z) ∧
        Fits v (cost n d z) (slow m i j B v z) := by
  let k := n-4
  have hc' : Fintype.card ι = k+2 := by unfold k; rcases hl with h|h <;> omega
  have hk : k+1 ≤ d := by unfold k; rcases hl with h|h <;> omega
  obtain ⟨C,hC,h⟩ := merged_volume hm hc' hk hij hB
  obtain ⟨D,hD,g⟩ := single_O hm hc' hk hij hB
  filter_upwards [up_const C hC,up_const D hD,up_const _ (ballVolume_nonneg d)] with v hv hd hb z b
  have hp := b.pos
  have hw := b.wp
  have ht := b.um b.two b.w
  have h₁ := b.um b.two (b.up (-delta n))
  have h₂ := b.um b.two (b.up 0.04)
  have h₃ := b.um b.two (b.up 0.42)
  have hu : Up v (min 1 (2*v^(-delta n))) (0.0001+ -delta n) :=
    ⟨le_min zero_le_one h₁.1,(min_le_right ..).trans h₁.2⟩
  have hs : Up v (min 1 (2*v^(0.04:ℝ))) 0 :=
    ⟨le_min zero_le_one h₂.1,(min_le_left ..).trans b.u1.2⟩
  refine ⟨pay_ball b hb (h _ _ hw (by positivity)) (b.um (b.um hv (b.un b.w _))
      (b.un (b.up (-60)) _)) ?_,
    pay_ball b hb (g _ _ _ _ hw (by positivity) (by positivity) (by positivity))
      (b.um (b.um (b.um (b.um (b.um hd (b.un b.w _)) ht) ht) (b.un h₁ _)) (b.un hu _)) ?_,
    pay_ball b hb (g _ _ _ _ hw (by positivity) (by unfold speedCut; positivity) (by positivity))
      (b.um (b.um (b.um (b.um (b.um hd (b.un b.w _)) (b.up 0.40)) h₃)
        (b.un h₂ _)) (b.un hs _)) ?_⟩
  all_goals
    rcases hl with ⟨rfl,hd|hd⟩|⟨rfl,hd⟩ <;> rw [hd] <;>
      norm_num [k,cost,basePower,delta] <;> linarith [b.hi]

end SixSeven.Flight.Twin

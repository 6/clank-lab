import ClockTick
import BlockClock
import Slopes

/-! All tie orders at a fixed key can be tested against a single row law.
Pay once per coordinate in a product of factors tending to one. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Real TripleLaw LevelWeights LevelWeights.Params Offsets
variable {d : Data} (a : Scale d) (f g : Maps d)

def Maps.adjusts (f g : Maps d) (a : Scale d) :=
  ∀ i, f.level i = g.level i ∨
    ∃ (T : ℝ) (z : ℤ), T = (z:ℝ)*d.C.ν ∧ T ≤ 0 ∧
      2*a.c ≤ exp (T-a.params.m-d.C.ν) ∧
      (f.level i = fun u => a.params.clockLevel false T (d.C.X u)) ∧
      (g.level i = fun u => a.params.clockLevel true T (d.C.X u))

theorem Scale.clip_positive (hr : a.regular) : 0 < d.clip := by
  have hl : log a.params.τ < 0 :=
    log_neg a.params.ht (d.limits.2.1.trans_lt (by norm_num))
  have hp : 0 < (d.clip:ℝ)*a.params.ν := (neg_pos.mpr hl).trans hr.1.2
  exact Nat.cast_pos.mp (pos_of_mul_pos_left hp a.params.hn.le)

theorem Maps.tick_bound (hr : a.regular) (h : f.adjusts g a)
    (i : Fin d.g.m) (l : ℕ) :
    (f.law a i).μ l ≤ tickCost a.params.γ d.κ d.C.ν * (g.law a i).μ l := by
  change LawCell.μ a.params d.clip (f.level i) l ≤
    tickCost a.params.γ d.κ d.C.ν * LawCell.μ a.params d.clip (g.level i) l
  rcases h i with he|⟨T,z,hT,ht,hc,he,hg⟩
  · rw [he]
    exact le_mul_of_one_le_left (LawCell.μ_nonneg ..)
      (tickCost_one a.params.hg d.hκ a.params.hn)
  rw [he,hg]
  exact a.params.clock_mass hr.1 hT ht hc
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr d.hd.le) (by norm_num))
    (a.clip_positive hr) l

def Scale.fineTick : Prop := d.g.m * ((d.κ + 2*a.params.γ)*d.C.ν) ≤ 1

theorem Maps.product_bound (hr : a.regular) (h : f.adjusts g a) (hf : a.fineTick)
    (x : Fin d.g.m → ℕ) :
    (prod (f.law a)).μ x ≤ exp 1 * (prod (g.law a)).μ x := by
  have hn (b : Maps d) (i : Fin d.g.m) : 0 ≤ (b.law a i).μ (x i) :=
    LawCell.μ_nonneg a.params d.clip (b.level i) (x i)
  have bound := prod_le_prod₀ (s := univ) (fun i _ => hn f i)
    (fun i _ => f.tick_bound a g hr h i (x i))
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, tickCost,
    ← exp_nat_mul] at bound
  exact bound.trans (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hf)
    (prod_nonneg fun i _ => hn g i))

theorem Maps.avg_bound (hr : a.regular) (h : f.adjusts g a) (hf : a.fineTick)
    (F : (Fin d.g.m → ℕ) → ℝ) (hn : ∀ x, a.params.Ready d.T.D x → 0 ≤ F x) :
    (prod (f.law a)).avg F ≤ exp 1 * (prod (g.law a)).avg F := by
  unfold Law.avg
  rw [mul_sum]
  refine sum_le_sum ?_
  intro x hx
  rw [← mul_assoc]
  have hb := f.product_bound a g hr h hf x
  rcases ((prod (g.law a)).prob x hx).eq_or_lt with he|hp
  · rw [← he, mul_zero] at hb ⊢
    rw [le_antisymm hb ((prod (f.law a)).prob x hx)]
  exact mul_le_mul_of_nonneg_right hb (hn x (g.ready a x ⟨hx,hp⟩))

variable {k j B : ℕ} {z : ℤ} (ties : Fin d.g.m → Bool)
open Margins

theorem Scale.adjusts_from {r : ℝ} (hr : d.runningFrom r k j B z) (hc : 2*a.c ≤ r) :
    (a.atKey k j B z ties).adjusts (a.atKey k j B z (fun _ => true)) a := by
  intro i
  by_cases hi : d.inBlock k B i
  · obtain ⟨⟨u,hu⟩,ht,hv⟩ := runningFrom.cut a hr hi hc
    rw [a.atKey_eq ties hi, a.atKey_eq (fun _ => true) hi]
    cases ties i
    · exact Or.inr ⟨_,u,hu,ht,hv,rfl,rfl⟩
    exact Or.inl rfl
  left
  funext u
  unfold inBlock at hi
  simp only [atKey]
  split
  · rfl
  next h =>
    rw [ite_eq_right (show block d.C.D k i ≠ B from fun he => hi ⟨le_of_not_gt h,he⟩),
      ite_eq_right (show block d.C.D k i ≠ B from fun he => hi ⟨le_of_not_gt h,he⟩)]

theorem Scale.atKey_adjusts (hr : d.running k j B z) (hc : 2*a.c ≤ d.δ) :
    (a.atKey k j B z ties).adjusts (a.atKey k j B z (fun _ => true)) a :=
  a.adjusts_from ties (r := d.δ) hr hc

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Maps.tick_bound
#print axioms Traffic.V2.Dyadic.Data.Maps.product_bound
#print axioms Traffic.V2.Dyadic.Data.Maps.avg_bound
#print axioms Traffic.V2.Dyadic.Data.Scale.atKey_adjusts

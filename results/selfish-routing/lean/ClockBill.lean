import RowFunds
import KeyTable

/-! Combine the tail and row estimates. The resulting bill is independent
of both the clock and the tested prices. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Finset Function Real TripleLaw LevelWeights LevelWeights.Params
open scoped Classical

variable {d : Data} (a : Scale d) (f : Maps d)
  {K J L w n : ℕ} {c b t v : ℝ} {Y : Prices d.g.m} {e : ℕ → Fin d.g.m}

structure Scale.Window (a : Scale d) (w : ℕ) (v : ℝ) : Prop where
  regular : a.regular
  cap : 16 ≤ a.params.U
  mesh : d.C.ν ≤ d.T.τ / (a.ξ / 2)
  positive : 0 < w
  right : 0 ≤ v
  floor : 2*a.ξ ≤ a.params.floorAt v
  power : (1 - min 1 (a.params.floorAt v / (2*a.c))) ^ (w / 2) ≤ 1 / 2

def Scale.fail (a : Scale d) (n w : ℕ) (v : ℝ) :=
  exceptional n w (exp (-d.κ * log a.params.U * 3 / 4)) (exp (-v))

def Scale.bill (a : Scale d) (K L n w : ℕ) (t v : ℝ) :=
  let W := d.funds K L t 1
  let B := d.funds K L t (d.markRisk K)
  let s := a.params
  12*d.g.s*(s.mainRate w*B + s.rareRate n*a.fail n w v*W) +
    (s.mainRate w + 2*s.rareRate n)*(((n : ℝ) + n^2)*s.charge W)

theorem Maps.fail_bound (bw : a.Window w v) (h : f.bounded a)
    (tab : Table a.params (f.law a) e d.T.D n d.T.Z)
    (hac : ∀ i < n, f.active a (e i)) :
    (prod (f.law a)).chance (fun x => ¬a.params.light e n w x) ≤ a.fail n w v := by
  have pos : 0 < a.params.floorAt v := lt_of_lt_of_le (by exact mul_pos zero_lt_two a.hx) bw.floor
  exact tab.chance (fun i _ => f.tall_chance a h bw.cap (e i)) pos bw.floor
    bw.positive bw.power (exp_pos _).le (exp_le_one_iff.mpr (neg_nonpos.mpr bw.right))
    (fun i hi => f.clock_low a (hac i hi) bw.right bw.floor)

theorem Maps.bill_avg (ht : Tests d.g Y) (r : d.MarginsOK K (J+5) L c b t)
    (bw : a.Window w v) (h : f.bounded a)
    (tab : Table a.params (f.law a) e d.T.D n d.T.Z)
    (hac : ∀ i < n, f.active a (e i)) :
    tab.law.avg (fun l => (prod (f.law a)).avg (fun x =>
      Law.flag (a.screen K J x) * a.params.prices Y e n x
        (a.params.row d.T.D (WalkBudget.z d.g.s l) x))) ≤ a.bill K L n w t v := by
  have hW := (d.fund_nonneg ht r ∅).trans (d.fund_le_funds ht r ∅)
  refine tab.estimate ht (light := a.params.light e n w) bw.positive
    (fun _ hl => hl.1) (fun _ hl => hl.2) bw.mesh hW (a.five _ ht r)
    (fun x => d.fund Y K L b t (d.danger a.params K x))
    (fun _ _ => d.fund_nonneg ht r _) ?_ ?_ (f.funded a h ht r)
    (fun _ _ _ => d.fund_le_funds ht r _) (f.fail_bound a bw h tab hac)
  · intro x hx hs l hl
    exact a.afford ht r hs (tab.ready x hx) (Edits.refl x)
      (fun _ _ => le_add_of_nonneg_right a.params.ht.le) hl
  · intro x hx hs i hi hp l hl
    have hu := (a.params.interior hp).2
    have hr := (tab.ready x hx).update (e i) (Nat.succ_pos (x (e i)))
      (Nat.le_of_succ_le hu)
    refine a.afford ht r hs hr (Edits.two (tab.start i hi) (tab.start i hi)
      (fun _ hj _ => update_of_ne hj _ _)) ?_ hl.le
    intro j _
    by_cases he : j = e i
    · subst j
      rw [update_self, a.params.succ]
    · rw [update_of_ne he]
      exact le_add_of_nonneg_right a.params.ht.le

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Maps.fail_bound
#print axioms Traffic.V2.Dyadic.Data.Maps.bill_avg

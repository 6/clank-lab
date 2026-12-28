import RowImage
import Light

/-! The low tail follows from the next missed clock cut. It also covers
sites still at one, whose mass includes the entire unstarted tail. -/
namespace Traffic.V2
noncomputable section
open Real LevelWeights

def LevelWeights.Params.floorAt (s : Params) (t : ℝ) := s.c * exp (s.m - t)

theorem LevelWeights.Params.low_forces_tail (s : Params) {l : ℕ} {X T t : ℝ}
    (hu : l ≤ s.L) (hc : 2 * s.c ≤ exp (T - s.m - s.ν))
    (miss : l < s.L → T ≤ X + Band.roundedLog s.ν (s.p (l+1)))
    (ht : s.m ≤ t) (hξ : 2 * s.ξ ≤ s.floorAt t) (hl : s.p l < s.floorAt t) :
    t < X := by
  have hv : s.floorAt t ≤ s.c :=
    mul_le_of_le_one_right s.hc.le (exp_le_one_iff.mpr (sub_nonpos.mpr ht))
  have hL : l < s.L := by
    refine lt_of_le_of_ne hu ?_
    rintro rfl
    change (s.L : ℝ) * s.τ < _ at hl
    linarith only [hl,hv,s.cu,s.cap_eq,s.hc]
  have hnext := miss hL
  have hb : 0 < s.p (l+1) := by rw [s.succ]; exact add_pos_of_nonneg_of_pos (s.p_nn _) s.ht
  have hlog : log (s.p (l+1)) < T - s.ν - t := by
    apply (log_lt_iff_lt_exp hb).mpr
    calc
      _ < 2 * s.floorAt t := by rw [s.succ]; linarith only [hl, hξ, s.tiny, s.hx]
      _ = 2 * s.c * exp (s.m - t) := by unfold floorAt; ring
      _ ≤ exp (T - s.m - s.ν) * exp (s.m - t) := mul_le_mul_of_nonneg_right hc (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  linarith only [hlog,hnext,(Band.roundedLog_bounds s.hn (s.p (l+1))).2]

namespace Dyadic.Data
variable {d : Data} (a : Scale d) (f : Maps d)

theorem offset_right (d : Data) {t : ℝ} (ht : 0 ≤ t) :
    d.P.chance (fun b => d.C.X b > t) ≤ exp (-t) := by
  have hd := d.hd
  have hs := d.hs
  have hn := DyadLaw.ν_pos d.N d.hR d.hd
  have hγ : 1 ≤ 1 / d.δ ^ 2 := (one_le_div (by positivity : 0 < d.δ ^ 2)).mpr (by nlinarith)
  change (Offsets.law d.clip d.hd d.hκ hn).chance
    (fun b => Offsets.point d.C.ν d.clip b > t) ≤ _
  rw [Offsets.chance_eq]
  apply (Offsets.sum_gt_le_exp (γ := 1 / d.δ ^ 2) (K := d.clip) (m := -d.δ / 4) (x := t) (by positivity) d.hκ hn (by linarith)
    (le_trans (neg_nonpos.mpr (by positivity)) ht)).trans
  exact exp_le_exp.mpr (by
    nlinarith only [hd,mul_le_mul_of_nonpos_right hγ (show -d.δ/4 - t ≤ 0 by linarith)])

theorem Maps.low_chance (i : Fin d.g.m) {T t : ℝ}
    (hc : 2 * a.c ≤ exp (T - a.params.m - d.C.ν))
    (miss : ∀ b ∈ d.P.S, f.level i b < d.T.L →
      T ≤ d.C.X b + Band.roundedLog d.C.ν (a.params.p (f.level i b + 1)))
    (ht : 0 ≤ t) (hξ : 2 * a.ξ ≤ a.params.floorAt t) :
    (f.law a i).chance (fun z => a.params.p z < a.params.floorAt t) ≤ exp (-t) := by
  unfold Law.chance
  rw [← f.avg a]
  refine le_trans ?_ (d.offset_right ht)
  change d.P.chance (fun b => a.params.p (f.level i b) < a.params.floorAt t) ≤ _
  apply Law.sub
  intro b hb hl
  have hm : a.params.m ≤ t := by change -d.δ / 4 ≤ t; linarith [d.hd]
  exact a.params.low_forces_tail (f.bounds i b hb).2 hc (miss b hb) hm hξ hl

end Dyadic.Data
end
end Traffic.V2

#print axioms Traffic.V2.LevelWeights.Params.low_forces_tail
#print axioms Traffic.V2.Dyadic.Data.Maps.low_chance

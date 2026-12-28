import DonorRow
import PinMean

/-! The two adjacent sites are in the same block. Every retained event
lies in the active interval for the pinned predecessor. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Real Schedule Finset DyadLaw Function Margins
variable {d : Data} {w : DyadLaw.Sample} {x : Fin d.g.m → ℕ} {i : Fin d.g.m}
    {e : Keys.Label d.g.m} {r A : ℝ}

theorem pred_block (hn : ¬Schedule.skip d.C (d.B w) i) :
    block d.C.D (k d.N w.1) i = block d.C.D (k d.N w.1) (pred i) := by
  have ha := pred_adjacent hn
  have hd := pred_suffix hn
  have hs : d.C.M + 1 ≤ slot d.C.D (k d.N w.1) i :=
    le_of_not_gt fun h => hn (Or.inr (Or.inl h))
  have he : k d.N w.1 * block d.C.D (k d.N w.1) i + slot d.C.D (k d.N w.1) i =
      i.val - d.C.D := Nat.div_add_mod _ _
  apply le_antisymm
  · apply (Nat.le_div_iff_mul_le (k_pos d.N w.1)).mpr
    rw [mul_comm]
    omega
  · exact Nat.div_le_div_right (Nat.sub_le_sub_right (show (pred i).val ≤ i.val by omega) _)

theorem kept_info (hk : 0 < keep d.C (d.B w) x e) :
    ¬Schedule.skip d.C (d.B w) e.1 ∧
    y d.C x e ∈ Set.Icc (log d.δ) (Schedule.h d.C - 2*d.δ^2) ∧
    0 < d.χ (x e.1) := by
  unfold keep at hk
  split at hk
  · rename_i h
    exact ⟨h.1,h.2.1,pos_of_mul_pos_left hk (d.weight _).1⟩
  exact (lt_irrefl _ hk).elim

theorem kept_label (hi : e.1 ∈ d.sites) (hl : e.2 ∈ Icc 2 d.C.L)
    (hk : 0 < keep d.C (d.B w) x e) : e ∈ E d.C x :=
  (memE ..).mpr ⟨⟨(mem_filter.mp hi).2,mem_Icc.mp hl⟩,
    (kept_info hk).2.1.2.trans (sub_le_self _ (by positivity))⟩

theorem kept_level (hχ : d.χ = fun u => Ramp.χ d.δ (d.C.X u))
    (he : e ∈ E d.C x) (hk : 0 < keep d.C (d.B w) x e) : e.2 ≤ ⌊1/d.C.τ⌋₊ := by
  have ht := d.sizes.ht
  have hc : 0 < Ramp.χ d.δ (d.C.X (x e.1)) :=
    lt_of_lt_of_eq (kept_info hk).2.2 (congrFun hχ _)
  have hx : -d.δ/4 ≤ d.C.X (x e.1) :=
    le_trans (le_add_of_nonneg_right (pow_nonneg d.hd.le 3)) (Ramp.χ_support d.hd hc).1.le
  obtain ⟨⟨_,hl,_⟩,hy⟩ := (memE ..).mp he
  have hp : 0 < e.2 * d.C.τ :=
    mul_pos (by exact_mod_cast (show 0 < e.2 by omega)) ht
  exact Nat.le_floor ((le_div_iff₀ ht).mpr (Band.level_le_one d.hd d.hs hx hp
    (Band.roundedLog_bounds d.sizes.hν _).1 hy))

theorem kept_outside (ho : d.OffsetRange A) (hK : A+1 < d.clip * d.C.ν)
    (hk : 0 < keep d.C (d.B w) x e) (i : Fin d.g.m) : d.outsideGood x i := by
  have h := d.kept_safe ho hK hk
  exact ⟨⟨x i,by rw [passes,update_eq_self]; exact h.count⟩,fun j _ => h.inside j⟩

theorem kept_during (hw : w ∈ d.Q.S) (hτ : d.C.τ ≤ r/6) (hr : 8*r ≤ d.δ)
    (he : e ∈ E d.C x) (hk : 0 < keep d.C (d.B w) x e) :
    d.during w x (pred e.1) e r := by
  obtain ⟨hs,hy,_⟩ := kept_info hk
  have hd := pred_suffix hs
  have hb := pred_block hs
  refine ⟨hd,hb,?_⟩
  obtain ⟨hl,hu⟩ := abs_lt.mp (d.local_close x hw he hd hb.symm)
  have hr' : 0 < 2*r := by linarith [d.sizes.ht]
  have h := log_le_sub_one_of_pos (div_pos hr' d.hd)
  rw [log_div hr'.ne' d.hd.ne'] at h
  have hx : 2*r/d.δ ≤ 1/4 := (div_le_iff₀ d.hd).mpr (by linarith)
  constructor
  · nlinarith [hy.1, d.hs, d.hd]
  · linarith [hy.2, sq_nonneg d.δ]

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.kept_level
#print axioms Traffic.V2.Dyadic.Data.kept_outside
#print axioms Traffic.V2.Dyadic.Data.kept_during

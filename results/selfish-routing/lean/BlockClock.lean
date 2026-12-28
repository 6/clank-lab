import KeyTable
import BlockTime

/-! Freeze a single key in one block. Earlier blocks have reached the
end cut and later blocks have yet to move. The initial prefix is read
separately. Different choices at equality give comparable product laws. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open Schedule Margins Finset Real LevelWeights LevelWeights.Params DyadLaw
variable (d : Data)

def inBlock (k B : ℕ) (i : Fin d.g.m) :=
  d.C.D ≤ i.val ∧ block d.C.D k i = B

def timeAt (j : ℕ) (z : ℤ) (i : Fin d.g.m) :=
  (z:ℝ) * d.C.ν - (j * d.C.ν)*i.val

def stamp (j : ℕ) (x : Fin d.g.m → ℕ) (e : Keys.Label d.g.m) : ℤ :=
  (x e.1 : ℤ) - d.clip + d.position j e

theorem stamp_eq (j : ℕ) (x : Fin d.g.m → ℕ) (e : Keys.Label d.g.m) :
    (d.stamp j x e : ℝ) * d.C.ν = keyTime d.C x j e := by
  rw [at_clock, stamp]
  simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast]

def runningFrom (r : ℝ) (k j B : ℕ) (z : ℤ) :=
  ∀ i, d.inBlock k B i →
    log r - d.δ^2 ≤ d.timeAt j z i ∧ d.timeAt j z i ≤ Schedule.h d.C

def running := d.runningFrom d.δ

theorem stamp_running {w : DyadLaw.Sample} (hw : w ∈ d.Q.S)
    {x : Fin d.g.m → ℕ} {e : Keys.Label d.g.m} (he : e ∈ E d.C x)
    (hy : y d.C x e ∈ Set.Icc (log d.δ) (Schedule.h d.C - 2*d.δ^2)) :
    d.running (k d.N w.1) (d.speedIndex w) (block d.C.D (k d.N w.1) e.1)
      (d.stamp (d.speedIndex w) x e) := by
  intro i hi
  rw [timeAt, stamp_eq]
  have hb := abs_lt.mp (d.local_close x hw he hi.1 hi.2)
  unfold localTime at hb
  constructor <;> linarith only [hb.1, hb.2, hy.1, hy.2, sq_nonneg d.δ]

variable {d : Data} (a : Scale d)
    {k j B : ℕ} {z : ℤ} {i : Fin d.g.m}

theorem runningFrom.cut {r : ℝ} (hr : d.runningFrom r k j B z) (hi : d.inBlock k B i)
    (hc : 2*a.c ≤ r) :
    (∃ u : ℤ, d.timeAt j z i = (u:ℝ)*d.C.ν) ∧ d.timeAt j z i ≤ 0 ∧
      2*a.c ≤ exp (d.timeAt j z i - a.params.m - d.C.ν) := by
  obtain ⟨hl,hu⟩ := hr i hi
  refine ⟨⟨z - (j:ℤ)*i.val, ?_⟩, hu.trans ?_, hc.trans ((log_le_iff_le_exp ((mul_pos (by norm_num : (0:ℝ) < 2) a.params.hc).trans_le hc)).mp ?_)⟩
  · unfold timeAt
    push_cast
    ring
  · change log (1 - 2*d.δ) ≤ 0
    exact log_nonpos (by linarith [d.hs]) (by linarith [d.hd])
  · change log r ≤ d.timeAt j z i - -d.δ/4 - d.C.ν
    have hν : d.C.ν ≤ d.δ^2 := d.sizes.mesh
    nlinarith only [hl,hν,d.hd,d.hs]

theorem running.cut (hr : d.running k j B z) (hi : d.inBlock k B i)
    (hc : 2*a.c ≤ d.δ) :
    (∃ u : ℤ, d.timeAt j z i = (u:ℝ)*d.C.ν) ∧ d.timeAt j z i ≤ 0 ∧
      2*a.c ≤ exp (d.timeAt j z i - a.params.m - d.C.ν) :=
  runningFrom.cut a (r := d.δ) hr hi hc

def Scale.atKey (a : Scale d) (k j B : ℕ) (z : ℤ)
    (ties : Fin d.g.m → Bool) : Maps d where
  level i u :=
    if i.val < d.C.D then 1
    else if block d.C.D k i < B then a.params.clockLevel true (Schedule.h d.C) (d.C.X u)
    else if block d.C.D k i = B then
      a.params.clockLevel (ties i) (d.timeAt j z i) (d.C.X u)
    else 1
  bounds i u _ := by
    split
    · exact ⟨le_rfl, d.sizes.levels⟩
    split
    · exact a.params.clockLevel_range ..
    split
    · exact a.params.clockLevel_range ..
    · exact ⟨le_rfl, d.sizes.levels⟩

variable (ties : Fin d.g.m → Bool)

theorem Scale.atKey_eq (hi : d.inBlock k B i) (j : ℕ) (z : ℤ) :
    (a.atKey k j B z ties).level i = fun u =>
      a.params.clockLevel (ties i) (d.timeAt j z i) (d.C.X u) := by
  simp only [atKey, ite_eq_right (not_lt.mpr hi.1), hi.2, lt_self_iff_false,
    ite_false, ite_true]

theorem Scale.active_from {r : ℝ} (hr : d.runningFrom r k j B z) (hi : d.inBlock k B i)
    (hc : 2*a.c ≤ r) : (a.atKey k j B z ties).active a i := by
  obtain ⟨⟨u,hu⟩,ht,hv⟩ := runningFrom.cut a hr hi hc
  exact ⟨ties i, _, u, hu, ht, hv, a.atKey_eq ties hi j z⟩

theorem Scale.atKey_active (hr : d.running k j B z) (hi : d.inBlock k B i)
    (hc : 2*a.c ≤ d.δ) : (a.atKey k j B z ties).active a i :=
  a.active_from ties (r := d.δ) hr hi hc

theorem Scale.bounded_from {r : ℝ} (hr : d.runningFrom r k j B z) :
    (a.atKey k j B z ties).bounded a := by
  intro i u _
  have h1 : a.params.p 1 ≤ max d.T.τ (exp (Schedule.h d.C - d.C.X u)) := by
    rw [p, Nat.cast_one, one_mul]
    exact le_max_left ..
  simp only [atKey]
  split
  · exact h1
  next h =>
    split
    · exact a.params.p_clockLevel_le ..
    split
    next he =>
      exact (a.params.p_clockLevel_le ..).trans (max_le_max_left _
        (exp_le_exp.mpr (sub_le_sub (hr i ⟨le_of_not_gt h,he⟩).2 le_rfl)))
    exact h1

theorem Scale.atKey_bounded (hr : d.running k j B z) :
    (a.atKey k j B z ties).bounded a :=
  a.bounded_from ties (r := d.δ) hr

end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.stamp_running
#print axioms Traffic.V2.Dyadic.Data.Scale.atKey_active
#print axioms Traffic.V2.Dyadic.Data.Scale.atKey_bounded

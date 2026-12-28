import IntervalPrice
import LawCell
import Dyadic

/-! Use the actual clipped offset distribution of the schedule at each site.
A deterministic map to levels may differ at every site. The interior mass
test is required only on the interval undergoing price comparisons. -/
namespace Traffic.V2.Dyadic.Data
noncomputable section
open LevelWeights LevelWeights.Params TripleLaw Finset

structure Scale (d : Data) where
  ξ : ℝ
  c : ℝ
  hx : 0 < ξ
  small : 32 * (1 + 1 / d.δ ^ 2 + d.κ) * d.T.τ ≤ ξ
  xc : 4 * ξ ≤ c
  cu : 4 * c ≤ d.T.U

variable {d : Data} (a : Scale d)

def Scale.params : Params where
  γ := 1 / d.δ ^ 2
  κ := d.κ
  m := -d.δ / 4
  ξ := a.ξ
  c := a.c
  U := d.T.U
  τ := d.T.τ
  ν := d.C.ν
  L := d.T.L
  hg := by have := d.hd; positivity
  hk := d.hκ
  hx := a.hx
  ht := d.T.step_pos
  hn := DyadLaw.ν_pos d.N d.hR d.hd
  small := a.small
  xc := a.xc
  cu := a.cu
  cap_eq := d.T.cap

theorem Scale.grid : a.params.Levels d.g := d.T.level _

structure Maps (d : Data) where
  level : Fin d.g.m → ℕ → ℕ
  bounds : ∀ i, ∀ b ∈ Offsets.S d.clip, 1 ≤ level i b ∧ level i b ≤ d.T.L

namespace Maps
variable (f : Maps d)

def law (f : Maps d) (a : Scale d) (i : Fin d.g.m) :=
  LawCell.law a.params d.clip (f.level i) (f.bounds i)

theorem avg (i : Fin d.g.m) (F : ℕ → ℝ) :
    d.P.avg (fun b => F (f.level i b)) = (f.law a i).avg F :=
  (LawCell.avg a.params d.clip (f.level i) (f.bounds i) F).symm

def row (x : Fin d.g.m → ℕ) (i : Fin d.g.m) := f.level i (x i)

theorem transform (F : (Fin d.g.m → ℕ) → ℝ) :
    (d.P.iid (Fin d.g.m)).avg (fun x => F (f.row x)) = (prod (f.law a)).avg F :=
  transformation (f.law a) d.P f.level (fun i => f.avg a i) F

theorem ready (x : Fin d.g.m → ℕ) (hx : (prod (f.law a)).live x) :
    a.params.Ready d.T.D x := by
  intro i _
  obtain ⟨hi,hp⟩ := (live_iff _).mp hx i
  have hu := Nat.le_of_lt_succ (mem_range.mp (show x i ∈ range (d.T.L+1) from hi))
  refine ⟨Nat.one_le_iff_ne_zero.mpr ?_, hu⟩
  intro hz
  rw [hz] at hp
  exact hp.ne' (LawCell.μ_zero a.params d.clip _ (f.bounds i))

theorem table {e : ℕ → Fin d.g.m} {n : ℕ}
    (hs : ∀ i < n, d.T.D ≤ (e i).val)
    (ho : ∀ i j, i < j → j < n → e i < e j)
    (hb : ∀ i < n, Cell a.params (f.law a (e i)).μ) :
    Table a.params (f.law a) e d.T.D n d.T.Z :=
  ⟨a.grid, fun _ hl => d.T.z_grid _ hl, d.T.span, d.T.step, f.ready a,
    hs, ho, fun i hi => ⟨hb i hi, rfl, LawCell.μ_zero a.params d.clip _ (f.bounds (e i))⟩⟩

end Maps
end
end Traffic.V2.Dyadic.Data

#print axioms Traffic.V2.Dyadic.Data.Maps.transform
#print axioms Traffic.V2.Dyadic.Data.Maps.table

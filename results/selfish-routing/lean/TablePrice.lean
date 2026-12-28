import ThreeSteps
import TripleLaw
import RowBill
import Resample
import ForceSign

/-! Grid rows with a constant prefix and independent levels elsewhere.
Resampling three single sites commutes with reading their profile. -/
namespace Traffic.V2.LevelWeights.Params
noncomputable section
open Function Curl Finset

variable {m : ℕ} (s : Params)
def row (D : ℕ) (z : ℝ) (x : Fin m → ℕ) : Profile m :=
  fun i => if i.val < D then z else s.p (x i)

def replace (i j k : Fin m) (x : Fin m → ℕ) (a b c : ℕ) :=
  update (update (update x i a) j b) k c

variable {D : ℕ} {z : ℝ} {i j k : Fin m}

theorem row_update (x : Fin m → ℕ) (hi : D ≤ i.val) (a : ℕ) :
    s.row D z (update x i a) = update (s.row D z x) i (s.p a) := by
  funext u
  by_cases hu : u = i
  · subst u
    simp [row, not_lt.mpr hi]
  · simp [row, hu]

theorem row_replace (x : Fin m → ℕ) (hi : D ≤ i.val) (hij : i < j) (hjk : j < k)
    (a b c : ℕ) :
    s.row D z (replace i j k x a b c) = ThreeSteps.X (s.row D z x) i j k s.τ a b c := by
  have hj : D ≤ j.val := hi.trans hij.le
  have hk : D ≤ k.val := hj.trans hjk.le
  rw [replace, s.row_update _ hk, s.row_update _ hj, s.row_update _ hi]
  rfl

theorem replace_other (x : Fin m → ℕ) (a b c : ℕ) {u : Fin m}
    (hi : u ≠ i) (hj : u ≠ j) (hk : u ≠ k) : replace i j k x a b c u = x u := by
  simp [replace, hi, hj, hk]

variable {g : Grid} {Y : Prices g.m} {u v w : Fin g.m}

def read (Y : Prices g.m) (p : Profile g.m) (x : Fin g.m → ℕ)
    (u v w : Fin g.m) : ℝ :=
  s.force (x u) (x v) (x w) (s.change Y p u v - s.change Y p w v)

def fee (Y : Prices g.m) (p : Profile g.m) (x : Fin g.m → ℕ)
    (u v w : Fin g.m) (light : Prop) : ℝ :=
  s.bill light (x u) (x v) (x w) (A Y p u v s.τ) (A Y p v w s.τ)

theorem read_fee {P : Fin g.m → Law ℕ} (ht : Tests g Y) (hg : s.Levels g)
    (hu : D ≤ u.val) (huv : u < v) (hvw : v < w)
    (hI : Box s (P u)) (hJ : Box s (P v)) (hK : Box s (P w))
    (x : Fin g.m → ℕ) (hx : g.has (s.row D z x)) (light : (Fin g.m → ℕ) → Prop)
    (hs : ∀ y, light y → s.p (y v) ≤ s.U / 2) :
    Law.three (P u) (P v) (P w) (replace u v w)
        (fun y => s.read Y (s.row D z y) y u v w) x ≤
      Law.three (P u) (P v) (P w) (replace u v w)
        (fun y => s.fee Y (s.row D z y) y u v w (light y)) x := by
  have h := ThreeSteps.weighted_triangle_of_support ht s.ht.le huv hvw hx hg
    hI.outer_weight hJ.mid_weight hK.outer_weight
  let X := ThreeSteps.X (s.row D z x) u v w s.τ
  have ha (a b c) : replace u v w x a b c u = a := by
    simp [replace, huv.ne, (huv.trans hvw).ne]
  have hb (a b c) : replace u v w x a b c v = b := by simp [replace, hvw.ne]
  have hc (a b c) : replace u v w x a b c w = c := by simp [replace]
  have hl (a b c : ℕ) (_ : a ≤ s.L) (_ : b ≤ s.L) (_ : c ≤ s.L)
      (hy : light (replace u v w x a b c)) : s.p b ≤ s.U / 2 := by
    simpa only [hb] using hs _ hy
  simp only [Law.three, read, fee, s.row_replace x hu huv hvw, ha, hb, hc]
  exact box_price hI hJ hK
    (fun a b c => s.change Y (X a b c) u v - s.change Y (X a b c) w v)
    (fun a b c => A Y (X a b c) u v s.τ)
    (fun a b c => A Y (X a b c) v w s.τ)
    (fun a b c => light (replace u v w x a b c)) hl h

end
end Traffic.V2.LevelWeights.Params

#print axioms Traffic.V2.LevelWeights.Params.row_replace
#print axioms Traffic.V2.LevelWeights.Params.read_fee

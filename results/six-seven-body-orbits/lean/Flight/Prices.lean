import Flight.Mesh
import Flight.Parameters
import Flight.SingleTarget

/-! # Uniform prices for the outer windows, before finite unions -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Filter MeasureTheory Set
open scoped ENNReal

def width (v : ℝ) := v^(1.0001:ℝ)
def radius (v z : ℝ) := v^(z+0.0001)
def basePower (n : ℕ) : ℝ := if n = 6 then 10.988 else 16.994
def cost (n d : ℕ) (z : ℝ) := (d:ℝ)*z + basePower n - 4*z - 0.027

variable [Setting] {n : ℕ} {v z C x y : ℝ}
local notation "d" => Setting.d

structure Bin (n : ℕ) (v z : ℝ) : Prop extends Base v where
  lowDim : Low n d
  lo : 0.40 ≤ z
  hi : z ≤ 1

namespace Bin
variable (b : Bin n v z)
include b

lemma w : Up v (width v) 1.0001 := b.up _
lemma p : Up v (radius v z) (z+0.0001) := b.up _
lemma p' : Down v (radius v z) (z+0.0001) := b.down _
lemma wp : 0 < width v := Real.rpow_pos_of_pos b.pos _
lemma pp : 0 < radius v z := Real.rpow_pos_of_pos b.pos _


lemma small_pay (hr : 0 < x) (hxy : x ≤ y) (h : x*y ≤ v^(1.021:ℝ)) :
    Up v x 0.5105 := by
  have h₁ : x^2 ≤ v^(1.021:ℝ) := (by rw [sq]; exact (mul_le_mul_of_nonneg_left hxy hr.le).trans h)
  have h₂ : (v^(0.5105:ℝ))^2 = v^(1.021:ℝ) := by
    rw [← Real.rpow_mul_natCast b.pos.le]
    norm_num
  exact ⟨hr.le,le_of_sq_le_sq (h₁.trans_eq h₂.symm) (Real.rpow_nonneg b.pos.le _)⟩

end Bin

variable {ι : Type} [Fintype ι] [DecidableEq ι] {i j s : ι} {m : ι → ℝ} {B θ φ : ℝ}

def singleFee (n : ℕ) (v z : ℝ) := v^(beta n z+0.0002)

theorem pay_single (hm : ∀ l, 0 < m l) (hl : Low n d) (hc : Fintype.card ι = n-2)
    (hij : i ≠ j) (hb : 0 < B) (ht : θ ≠ 0) :
    ∀ᶠ v in atTop, ∀ z, Bin n v z → ∀ U, 0 < U → Fits v (cost n d z)
      (one m i j B (width v) (radius v z) θ U (singleFee n v z)) := by
  rcases hl with ⟨rfl,hd⟩|⟨rfl,hd⟩
  · obtain ⟨C,hC,h⟩ := single_three hm hc (by omega) hij hb ht
    filter_upwards [up_const C hC] with v hv z b U hu
    refine Fits.by_cost (h _ _ _ _ b.wp b.pp hu (Real.rpow_pos_of_pos b.pos _))
      (b.upper (b.ud (b.um (b.um (b.um hv (b.un b.p d)) (b.un b.w 9))
        (b.un (b.up (beta 6 z+0.0002)) 3)) (b.dn b.p' 3)) ?_)
    rcases hd with h|h <;> rw [h] <;> norm_num [cost,basePower,beta,max_def] <;>
      split <;> linarith [b.lo,b.hi]
  · obtain ⟨C,hC,h⟩ := single_four hm hc (by omega) hij hb ht
    filter_upwards [up_const C hC] with v hv z b U hu
    refine Fits.by_cost (h _ _ _ _ b.wp b.pp hu (Real.rpow_pos_of_pos b.pos _))
      (b.upper (b.ud (b.um (b.um (b.um hv (b.un b.p d)) (b.un b.w 13))
        (b.un (b.up (beta 7 z+0.0002)) 4)) b.p') ?_)
    rw [hd]
    norm_num [cost,basePower,beta,max_def]
    split <;> linarith [b.lo,b.hi]

theorem pay_adjacent (hm : ∀ l, 0 < m l) (hl : Low n d) (hc : Fintype.card ι = n-2)
    (hij : i ≠ j) (his : i ≠ s) (hjs : j ≠ s) (hb : 0 < B) (ht : θ ≠ 0) :
    ∀ᶠ v in atTop, ∀ z, Bin n v z → ∀ L U R S : ℝ, 0 < L → L ≤ 4*width v → 0 < U →
      0 < R → 0 < S → R*S ≤ v^(1.021:ℝ) → Fits v (cost n d z)
        {a : FullPhase ι × Space | a.1 ∈ adjacent m i j s B (width v) L U R ∧
          shot s i θ (radius v z) (width v) U S a} := by
  rcases hl with ⟨rfl,hd⟩|⟨rfl,hd⟩
  · obtain ⟨C,hC,h⟩ := of_bound (k := 1) hm hc (by omega) hij his hjs hb ht
    filter_upwards [up_const C hC] with v hv z b L U R S hl hw hu hr hs hp
    refine Fits.by_cost (h _ _ _ _ _ _ b.wp hl hw hu b.pp hr hs)
      (b.upper (b.um (b.um (b.um hv (b.un b.p d)) (b.un b.w 6))
        (b.un (b.ud (show Up v (R*S) 1.021 from ⟨by positivity,hp⟩) b.p') 2)) ?_)
    rcases hd with h|h <;> rw [h] <;> norm_num [cost,basePower] <;> linarith [b.hi]
  · obtain ⟨C,hC,h⟩ := of_bound (k := 2) hm hc (by omega) hij his hjs hb ht
    filter_upwards [up_const C hC] with v hv z b L U R S hl hw hu hr hs hp
    refine Fits.by_cost (h _ _ _ _ _ _ b.wp hl hw hu b.pp hr hs)
      (b.upper (b.um (b.um (b.um hv (b.un b.p d)) (b.un b.w 11))
        (b.un (b.ud (show Up v (R*S) 1.021 from ⟨by positivity,hp⟩) b.p') 3)) ?_)
    rw [hd]; norm_num [cost,basePower]; linarith [b.hi]

end SixSeven.Flight.Twin

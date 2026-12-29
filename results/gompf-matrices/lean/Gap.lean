import Ascent
namespace Gompf.Gram
variable {n d x y a b : Int}

def F (n a b : Int) := a*(a-b)*(a+b-b*n)-b*b*b
def slope (a b : Int) := a*b*(a-b)
def offset (a b : Int) := a*(a-b)*(2*a-3*b)-2*b*b*b
def err (x y : Int) := (2*y+5*x)*y*(x+y)
def area (x y : Int) := x*y*(x+y)

theorem formula (n a b : Int) :
    2*F n a b = offset a b - (2*n-5)*slope a b := by
  unfold F offset slope; grind only

def gap (x y : Int) : Prop :=
  1 ≤ x → x ≤ y → err x y < 59995 * mag (23998-area x y)

instance (x y : Int) : Decidable (gap x y) := by unfold gap; infer_instance

set_option maxHeartbeats 4000000 in
theorem testGap : ((List.range 25).all fun x =>
    (List.range 164).all fun y => decide (gap x y)) = true := by
  decide +kernel

theorem gap_bound (hx : 1 ≤ x) (hy : x ≤ y) (h : area x y ≤ 26500) :
    err x y < 59995 * mag (23998-area x y) := by
  have a : x < 25 := by
    apply Classical.byContradiction; intro n
    have := triple_le (by decide) (by decide) (by decide)
      (show 25 ≤ x by omega) (show 25 ≤ y by omega) (show 50 ≤ x+y by omega)
    unfold area at h; grind only
  have b : y < 164 := by
    apply Classical.byContradiction; intro n
    have := triple_le (by decide) (by decide) (by decide)
      hx (show 164 ≤ y by omega) (show 165 ≤ x+y by omega)
    unfold area at h; grind only
  have test := testGap
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at test
  have k := test x.toNat (by omega) y.toNat (by omega)
  rw [show (x.toNat : Int) = x by omega,show (y.toNat : Int) = y by omega] at k
  exact k hx hy

end Gompf.Gram

import TrianglePacking.Build
/-! Altered layers that the checker has to reject. -/
namespace TrianglePacking

def recheck (s : Spec) (l : List Pt) : Bool :=
  check unit s.M s.R s.F s.c s.N (l.mergeSort fun a b => a.1 + a.2 ≤ b.1 + b.2)

/-- unchanged -/
example : recheck s1_1468 s1_1468.layer = true := by native_decide
/-- one core disk moved by 10⁻⁶ to the right, or up -/
example : recheck s1_1468 (s1_1468.layer.modify 6500 fun a => (a.1 + 1000000, a.2)) = false := by native_decide
example : recheck s1_1468 (s1_1468.layer.modify 6500 fun a => (a.1, a.2 + 1000000)) = false := by native_decide
/-- one disk removed, doubled, or outside -/
example : recheck s1_1468 (s1_1468.layer.drop 1) = false := by native_decide
example : recheck s1_1468 (s1_1468.layer.modify 100 fun _ => s1_1468.layer[101]!) = false := by native_decide
example : recheck s1_1468 (s1_1468.layer.modify 0 fun a => (a.1 - 1, a.2)) = false := by native_decide
/-- a smaller excess -/
example : check unit 1468 9 (s1_1468.F - 5000000) s1_1468.c s1_1468.N s1_1468.layer = false := by native_decide

end TrianglePacking

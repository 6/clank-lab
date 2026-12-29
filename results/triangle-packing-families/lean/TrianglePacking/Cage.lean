import TrianglePacking.KernelCage

namespace TrianglePacking

theorem CagePattern.need {k : ℕ} (hk : 2 ≤ k) {s : ℝ} (hs : 0 ≤ s) (hs' : s < 17811 / 100000)
    {A3 A5 A6 A7 A8 A10 : ℝ × ℝ} {a4 a9 a11 : ℝ} {u w e : ℕ → ℝ}
    (p : CagePattern k s A3 A5 A6 A7 A8 A10 a4 a9 a11 u w e) : 138895 / 10 ^ 5 < z s (k - 2) :=
  p.need_kernel hk hs hs'

end TrianglePacking

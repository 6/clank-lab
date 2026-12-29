import Graham
import TrianglePacking.Props
import Single

/-! The explicit comparisons stated with L. Nonnegative excess follows
from feasibility. -/
namespace TrianglePacking

theorem even_packing {k : ℕ} (hk : 734 ≤ k) {s : ℝ} {u w e : ℕ → ℝ}
    (fit : Fits (T (2*k)+1) (2*k-1+s)) (pat : Pattern k 1 s u w e) :
    L (T (2*k)+1) < 2*k-1+s := by
  have hf : Fits (T (2*k)+1) (((2*k : ℕ) : ℝ)-1+s) := by push_cast; exact fit
  obtain ⟨S,hS,h⟩ := family_2k k hk
  exact lt_of_le_of_lt (hS.L_le (hS.side_nonneg (by omega))) (h s u w e (hf.excess_nonneg le_rfl) pat)

theorem two_packing {k : ℕ} (hk : 759 ≤ k) {s : ℝ} {u w e : ℕ → ℝ}
    (fit : Fits (T (3*k+1)+2) (3*k+s)) (pat : Pattern k 2 s u w e) :
    L (T (3*k+1)+2) < 3*k+s := by
  have hf : Fits (T (3*k+1)+2) (((3*k+1 : ℕ) : ℝ)-1+s) := by
    push_cast
    rwa [add_sub_cancel_right]
  obtain ⟨S,hS,h⟩ := family_3k1 k hk
  exact lt_of_le_of_lt (hS.L_le (hS.side_nonneg (by omega))) (h s u w e (hf.excess_nonneg (by decide)) pat)

private theorem odd_nonneg {k : ℕ} {s : ℝ} (fit : Fits (T (2*k+1)+1) (2*k+s)) : 0 ≤ s := by
  have hf : Fits (T (2*k+1)+1) (((2*k+1 : ℕ) : ℝ)-1+s) := by
    push_cast
    rwa [add_sub_cancel_right]
  exact hf.excess_nonneg le_rfl

theorem odd_packing {k : ℕ} (hk : 734 ≤ k) {s : ℝ} {u w e : ℕ → ℝ}
    {A3 A5 A6 A7 A8 A10 : ℝ × ℝ} {a4 a9 a11 : ℝ}
    (fit : Fits (T (2*k+1)+1) (2*k+s))
    (pat : CagePattern k s A3 A5 A6 A7 A8 A10 a4 a9 a11 u w e) :
    L (T (2*k+1)+1) < 2*k+s := by
  obtain ⟨S,hS,h⟩ := family_2k1 k hk
  exact lt_of_le_of_lt (hS.L_le (hS.side_nonneg (by omega)))
    (h s A3 A5 A6 A7 A8 A10 a4 a9 a11 u w e (odd_nonneg fit) pat)

theorem odd_excess {k : ℕ} (hk : 3 ≤ k) {s : ℝ} {u w e : ℕ → ℝ}
    {A3 A5 A6 A7 A8 A10 : ℝ × ℝ} {a4 a9 a11 : ℝ}
    (fit : Fits (T (2*k+1)+1) (2*k+s))
    (pat : CagePattern k s A3 A5 A6 A7 A8 A10 a4 a9 a11 u w e) :
    2 / √3 - 1 < s := pat.excess (by omega) (odd_nonneg fit)

theorem single_packing {s : ℝ} {u w e : ℕ → ℝ}
    (fit : Fits (T 1440+1) (1439+s)) (pat : Pattern 720 1 s u w e) :
    L (T 1440+1) ≤ 1439.1784368 ∧ 1439.178437 < 1439+s := by
  have hf : Fits (T 1440+1) (((1440 : ℕ) : ℝ)-1+s) := by norm_num; exact fit
  exact ⟨single.2.1,single.2.2 s u w e (hf.excess_nonneg le_rfl) pat⟩

end TrianglePacking

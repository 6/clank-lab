import Gap
namespace Gompf.Gram
variable {n d x y a b : Int}
def Sorted (a b x y : Int) := (a = x ∧ b = x+y) ∨
    (a = y ∧ b = x+y) ∨
    (a = x+y ∧ b = x) ∨
    (a = x+y ∧ b = y) ∨
    (a = -x ∧ b = y) ∨
    (a = -y ∧ b = x)
theorem sorted (hx : 1 ≤ x) (hy : x ≤ y) (h : Sorted a b x y) :
    mag (slope a b) = area x y ∧ mag (offset a b) ≤ err x y ∧
      x+y = biggest a b (a-b) := by
  have xx := sq_nn x
  have yy := sq_nn y
  have xy := Int.mul_nonneg (show 0 ≤ x by omega) (show 0 ≤ y by omega)
  have z := Int.mul_nonneg xx (show 0 ≤ x by omega)
  have p := Int.mul_le_mul_of_nonneg_right hy xx
  have q := Int.mul_le_mul_of_nonneg_right hy xy
  have r := Int.mul_le_mul_of_nonneg_right hy yy
  rcases h with h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h <;>
    refine ⟨?_,?_,by unfold biggest mag; omega⟩ <;>
    unfold mag <;> simp only [slope,area,offset,err,Int.max_def] <;> split <;> grind only


theorem order_pos (a0 : a ≠ 0) (b0 : 0 < b) (ne : a ≠ b) :
    ∃ x y, 1 ≤ x ∧ x ≤ y ∧ Sorted a b x y := by
  by_cases t : a < 0
  · by_cases u : -a ≤ b
    · exact ⟨-a,b,by omega,u,by unfold Sorted; omega⟩
    · exact ⟨b,-a,by omega,by omega,by unfold Sorted; omega⟩
  by_cases s : a < b
  · by_cases u : a ≤ b-a
    · exact ⟨a,b-a,by omega,u,by unfold Sorted; omega⟩
    · exact ⟨b-a,a,by omega,by omega,by unfold Sorted; omega⟩
  by_cases u : b ≤ a-b
  · exact ⟨b,a-b,by omega,u,by unfold Sorted; omega⟩
  · exact ⟨a-b,b,by omega,by omega,by unfold Sorted; omega⟩

theorem sort_pair (a0 : a ≠ 0) (b0 : b ≠ 0) (ne : a ≠ b) :
    ∃ x y, 1 ≤ x ∧ x ≤ y ∧ mag (slope a b) = area x y ∧ mag (offset a b) ≤ err x y ∧
      x+y = biggest a b (a-b) := by
  by_cases k : 0 < b
  · obtain ⟨x,y,u,v,o⟩ := order_pos a0 k ne
    exact ⟨x,y,u,v,sorted u v o⟩
  obtain ⟨x,y,u,v,o⟩ := order_pos (show -a ≠ 0 by omega) (show 0 < -b by omega)
    (show -a ≠ -b by omega)
  have j := sorted u v o
  rw [show slope (-a) (-b) = -slope a b by unfold slope; grind only,
      show offset (-a) (-b) = -offset a b by unfold offset; grind only] at j
  unfold biggest mag at *
  exact ⟨x,y,u,v,by omega⟩

theorem err_linear (hx : 1 ≤ x) (hy : x ≤ y) :
    err x y ≤ (2*y+5)*area x y := by
  have h := Int.mul_le_mul_of_nonneg_right hx (sq_nn y)
  have g := Int.mul_le_mul_of_nonneg_right hx
    (Int.mul_nonneg (Int.mul_nonneg (show 0 ≤ x by omega)
      (show 0 ≤ y by omega)) (show 0 ≤ y by omega))
  have q := Int.mul_le_mul_of_nonneg_right h (show 0 ≤ y by omega)
  unfold err area; grind only

theorem area_pos (hx : 1 ≤ x) (hy : x ≤ y) : 0 < area x y :=
  Int.mul_pos (Int.mul_pos (by omega) (by omega)) (by omega)

theorem area_small (hx : 1 ≤ x) (hy : x ≤ y) (hn : 30000 < n) (ys : 25*y ≤ 2*n)
    (hi : (2*n-5)*area x y-err x y ≤ 23998*(2*n-5)) : area x y ≤ 26500 := by
  have e := err_linear hx hy
  have j := Int.mul_le_mul_of_nonneg_right ys (Int.le_of_lt (area_pos hx hy))
  have k := Int.mul_le_mul_of_nonneg_right hn (Int.le_of_lt (area_pos hx hy))
  apply Classical.byContradiction; intro ne
  have f := Int.mul_le_mul_of_nonneg_left (show 26500 ≤ area x y by omega)
    (show 0 ≤ n by omega)
  grind only

theorem tight (hx : 1 ≤ x) (hy : x ≤ y) (h : area x y ≤ 26500) :
    err x y ≤ 329*area x y := by
  have k : y ≤ 162 := by
    apply Classical.byContradiction; intro ne
    have t := triple_le (by decide) (by decide) (by decide)
      hx (show 163 ≤ y by omega) (show 164 ≤ x+y by omega)
    unfold area at h; grind only
  exact Int.le_trans (err_linear hx hy)
    (Int.mul_le_mul_of_nonneg_right (by omega) (Int.le_of_lt (area_pos hx hy)))
end Gompf.Gram

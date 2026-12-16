import Route

/- One translated coordinate on the actual
   odd periodic cell. The opposite bond is at +N, not at the plane. -/
namespace Potts.Cut

def axis (N : Nat) (a x : Int) := (x-a+N) % (2*(N : Int)+1) - N

theorem axis_range (N : Nat) (a x : Int) :
    -(N : Int) ≤ axis N a x ∧ axis N a x ≤ N := by
  have := Int.emod_lt_of_pos (x-a+N) (by omega : 0 < 2*(N : Int)+1)
  have := Int.emod_nonneg (x-a+N) (by omega : 2*(N : Int)+1 ≠ 0)
  unfold axis
  omega

theorem axis_wrap {d : Nat} (N : Nat) (a : Int) (x : V d) (i : Fin d) :
    axis N a (wrap N x i) = axis N a (x i) := by
  simp only [axis, wrap, Int.natCast_add, Int.natCast_mul, Int.natCast_one, show ((2 : Nat) : Int) = 2 by decide]
  let m : Int := 2*(N : Int)+1
  rw [show (x i + N)%m-N-a+N = (x i+N)%m-a by omega,
    Int.emod_sub_emod, show x i+N-a = x i-a+N by omega]

theorem reflect_axis (N : Nat) (a x : Int) :
    axis N a (2*a-x) = -axis N a x := by
  let m : Int := 2*(N : Int)+1
  let t := x-a+N
  have hl := Int.emod_nonneg t (by unfold m; omega : m ≠ 0)
  have hu := Int.emod_lt_of_pos t (by unfold m; omega : 0 < m)
  have eq : (2*(N : Int)-t)%m = 2*(N : Int)-t%m := by
    rw [Int.sub_emod, Int.emod_eq_of_lt (a := 2*(N : Int)) (b := m) (by omega) (by unfold m; omega),
      Int.emod_eq_of_lt (by unfold m at *; omega) (by unfold m at *; omega)]
  unfold axis
  rw [show 2*a-x-a+N = 2*(N : Int)-t by unfold t; omega, eq]
  change 2*(N : Int)-t%m-N = -(t%m-N)
  omega

theorem opposite (N : Nat) (x : Int) : axis N (x-N) x = N := by
  unfold axis
  rw [Int.emod_eq_of_lt (by omega) (by omega)]
  omega

theorem next_axis (N : Nat) (a x : Int) :
    axis N a (x+1) = if axis N a x = N then -(N : Int) else axis N a x+1 := by
  let m : Int := 2*(N : Int)+1
  let t := x-a+N
  have hl := Int.emod_nonneg t (by unfold m; omega : m ≠ 0)
  have hu := Int.emod_lt_of_pos t (by unfold m; omega : 0 < m)
  unfold axis
  rw [show x+1-a+N = t+1 by unfold t; omega, ← Int.emod_add_emod]
  change (t%m+1)%m-N = if t%m-N = N then -(N : Int) else t%m-N+1
  split
  · rw [show t%m+1 = m by unfold m at *; omega, Int.emod_self]
    omega
  · rw [Int.emod_eq_of_lt (by omega) (by unfold m at *; omega)]
    omega

/-- Every directed bond can serve as the cut. For a given translate,
    the only bonds between strict halves go from +N to −N. -/
theorem crossing {d N : Nat} (hn : 0 < N) (a : Int) (x : V d) (i j : Fin d) :
    let u := axis N a (x i)
    let v := axis N a (wrap N (step x j 1) i)
    ((0 < u ∧ v < 0) ∨ (u < 0 ∧ 0 < v)) ↔ j = i ∧ u = N ∧ v = -(N : Int) := by
  dsimp only
  rw [axis_wrap]
  by_cases h : j = i
  · simp only [step,h,ite_true,next_axis]
    have := axis_range N a (x i)
    split <;> grind
  · simp only [step,ite_eq_right h]; grind

#print axioms crossing
end Potts.Cut

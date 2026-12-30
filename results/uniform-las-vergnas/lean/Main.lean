import Checks
import Flip
namespace LV

def rowGP {n : Nat} (A : Board n) (k : Nat) : Prop :=
  ∀ s x y z t, A.size s + 2 = k →
  A.lt x y → A.lt y z → A.lt z t →
  ¬ A.has s x → ¬ A.has s y → ¬ A.has s z → ¬ A.has s t →
  GP (pair A s x y ^^ pair A s z t)
     (pair A s x z ^^ pair A s y t)
     (pair A s x t ^^ pair A s y z)

theorem onlyRow {n : Nat} {A : Board n} (reg : Regular A) (gp : Grassmann A)
    (s : A.S) (fl : rowGP (flip A s) (A.size s)) : Grassmann (flip A s) := by
  intro u x y z t hxy hyz hzt hx hy hz ht
  by_cases eq : A.size u + 2 = A.size s
  · exact fl u x y z t eq hxy hyz hzt hx hy hz ht
  have same (a b) (hab : A.lt a b) (ha : ¬ A.has u a) (hb : ¬ A.has u b) :
      pair (flip A s) u a b = pair A u a b := by
    have ne : A.ins (A.ins u a) b ≠ s := by
      intro e
      exact eq ((reg.twice _ _ _ hab ha hb).symm.trans (congrArg A.size e))
    simp only [pair, flip, ne, ite_false]
  have hxz := reg.trans _ _ _ hxy hyz
  have hyt := reg.trans _ _ _ hyz hzt
  have hxt := reg.trans _ _ _ hxz hzt
  rw [same x y hxy hx hy, same z t hzt hz ht, same x z hxz hx hz,
      same y t hyt hy ht, same x t hxt hx ht, same y z hyz hy hz]
  exact gp _ _ _ _ _ hxy hyz hzt hx hy hz ht

/-- The ground set consists of eight consecutive copies of Fin 12.
A subset is an eight-tuple of 12-bit masks. False represents positive. -/
def example96 : Board 96 := join (join (join seed w1) w2) pos

/-- The signs on the 53-subsets satisfy all uniform three-term GP
relations. Reversing the sign on any one 53-subset breaks one. -/
theorem noMutation :
    rowGP example96 53 ∧
    ∀ s, example96.size s = 53 → ¬ rowGP (flip example96 s) 53 := by
  have H := goodSeed checked
  have C := construction seed H (seedGap checked)
  have law : Laws example96 :=
    joinLaws _ pos (joinLaws _ w2 (joinLaws _ w1 seedLaws))
  have reg : Regular example96 :=
    regular pos (regular w2 (regular w1 H.toRegular))
  have gp : Grassmann example96 := C.1
  constructor
  · intro u x y z t _
    exact gp u x y z t
  intro s hs fl
  have hh : rowGP (flip example96 s) (example96.size s) := by rw [hs]; exact fl
  exact C.2 s hs (factor_of_flip law reg gp s (by omega) (by omega) (onlyRow reg gp s hh))

#print axioms noMutation
end LV

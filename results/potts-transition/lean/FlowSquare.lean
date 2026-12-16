import Std

namespace Potts
namespace Network

def square (x y : Nat) := (x-y)^2 + (y-x)^2

private theorem cast_square (x y : Nat) :
    (↑(square x y) : Rat) = ((y : Rat) - (x : Rat))^2 := by
  have cast_sub (a b : Nat) (hle : b ≤ a) :
      (↑(a - b : Nat) : Rat) = (a : Rat) - (b : Rat) := by
    have hsum : (↑(a - b : Nat) : Rat) + (b : Rat) = (a : Rat) := by
      rw [← Rat.natCast_add, Nat.sub_add_cancel hle]
    grind
  rcases Nat.le_total x y with hxy | hyx
  · simp only [square, Nat.sub_eq_zero_of_le hxy, Nat.zero_pow (by decide : 0 < 2),
      Nat.zero_add, Rat.natCast_pow, cast_sub y x hxy]
  · simp only [square, Nat.sub_eq_zero_of_le hyx, Nat.zero_pow (by decide : 0 < 2),
      Nat.add_zero, Rat.natCast_pow, cast_sub x y hyx]
    grind

theorem square_shift (x y h k : Nat) (p : Rat) (H : Nat)
    (h₁ : (y : Rat) - (x : Rat) = H*p) (i l : Rat)
    (h₂ : (k : Rat) - (h : Rat) = H*(l-i)) :
    (↑(square (x+h) (y+k)) : Rat) =
    ↑(square h k) + (H : Rat)^2 * (p*p + 2*(p*(l-i))) := by
  rw [cast_square, cast_square, Rat.natCast_add, Rat.natCast_add]
  have hsum : (y : Rat) + k - ((x : Rat) + h) = H*p + H*(l-i) := by
    calc
      (y : Rat) + k - ((x : Rat) + h) = ((y : Rat) - x) + ((k : Rat) - h) := by
        grind
      _ = H*p + H*(l-i) := by rw [h₁, h₂]
  rw [hsum, h₂]
  grind

end Network
end Potts

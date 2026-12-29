import Mathlib.Data.Nat.Basic

/-!
# A box checker for the function `G` of `MBoxSound.lean`, on natural numbers

A number `a` stands for `a / 2^20`. `dn` rounds down and `up` rounds up.
-/

namespace TheoremM

/-- fixed point, `one` stands for `1` -/
abbrev one : ℕ := 1048576

def dn (a b : ℕ) : ℕ := a * b / 1048576
def up (a b : ℕ) : ℕ := a * b / 1048576 + 1

/-- Evaluates `n` before it goes on (for the kernel). -/
def force {α : Type} (n : ℕ) (f : ℕ → α) : α := Nat.casesOn n (f 0) fun m => f (m + 1)

/-- The last sum: `N² (1 + 4/3 n + 2 n² + 16/5 n³ + 16/3 n⁴)` from below. -/
def series (N n : ℕ) : ℕ :=
  dn (dn N N) (one + dn n (4 * one / 3 + dn n (2 * one + dn n (16 * one / 5 + dn n (16 * one / 3)))))

def fin (yh qh e1 e2 k1 k2 zl N : ℕ) : Bool :=
  force (series N (dn zl N)) fun s => Nat.ble (e2 + k2 + (up yh (one + qh) / 2 + 1)) (e1 + k1 + s)

/-- `N = t + (1 - t) i` from below, `i ≥ i1 - i2`. -/
def lowN (tl i1 i2 : ℕ) : ℕ :=
  if Nat.ble i2 i1 then (if Nat.ble (i1 - i2) one then tl + dn (one - tl) (i1 - i2) else one)
  else tl - up (one - tl) (i2 - i1)

def test (tl th cl ch ql qh yl yh : ℕ) : Bool :=
  force (one - (up ch (one + qh) / 2 + 1)) fun Bl =>
  if Nat.ble (up th th) (2 * dn (dn (dn cl (one - th)) (one - th)) (dn yl Bl)) then true else
  force (min (dn tl (one - tl)) (dn th (one - th))) fun ul =>
  force (if Nat.ble th 524288 then up th (one - th) else if Nat.ble 524288 tl then up tl (one - tl) else 262144) fun uh =>
  force (dn ul ul) fun kl => force (up uh uh) fun kh =>
  force (up ch qh) fun a => force (up a a) fun x =>
  force (524288 + (x / 8 + 1) + (up x x / 16 + 1) + (5 * up x (up x x) / 16 + 1)) fun P =>
  force ((one + kl) / 2) fun A => force (up (one - yl) (up ch P)) fun B =>
  force (dn ql ql) fun q2 => force (dn (dn (one + kl) q2) (A - B)) fun e1 =>
  force (up (up (one + kh) (up qh qh)) (B - A)) fun e2 =>
  force ((one - yh) * one / ch) fun E1 => force (one + kh / 2 + 1) fun E2 =>
  force (dn kl (E1 - E2)) fun k1 => force (up kh (E2 - E1)) fun k2 =>
  force (dn (dn (one + kl) (one + kl)) q2) fun z1 => force (2 * kh + up kh kh) fun z2 =>
  force (dn yl Bl + dn cl (z1 - z2) / 2) fun i1 => force (up ch (z2 - z1) / 2 + 1) fun i2 =>
  force (lowN tl i1 i2) fun N =>
  fin yh qh e1 e2 k1 k2 (dn cl (one - th)) N

def run : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _, _, _, _, _ => false
  | f + 1, tl, th, cl, ch, ql, qh, yl, yh =>
    if test tl th cl ch ql qh yl yh then true else
    force (10 * (th - tl)) fun a => force (7 * (ch - cl)) fun b =>
    force (7 * (qh - ql)) fun c => force (10 * (yh - yl)) fun d =>
    if Nat.ble b a && Nat.ble c a && Nat.ble d a then
      force ((tl + th) / 2) fun m => run f tl m cl ch ql qh yl yh && run f m th cl ch ql qh yl yh
    else if Nat.ble c b && Nat.ble d b then
      force ((cl + ch) / 2) fun m => run f tl th cl m ql qh yl yh && run f tl th m ch ql qh yl yh
    else if Nat.ble d c then
      force ((ql + qh) / 2) fun m => run f tl th cl ch ql m yl yh && run f tl th cl ch m qh yl yh
    else
      force ((yl + yh) / 2) fun m => run f tl th cl ch ql qh yl m && run f tl th cl ch ql qh m yh
end TheoremM

import Grids
namespace LV
abbrev Index := Fin 12
abbrev Mask := Fin 4096

def marked (s : Mask) (x : Index) := s.val.testBit x.val
def put (s : Mask) (x : Index) : Mask :=
  ⟨s.val ||| (1 <<< x.val), by
    apply Nat.or_lt_two_pow (n := 12) s.isLt
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact Nat.pow_lt_pow_right (by decide) x.isLt⟩
def cut (s : Mask) (x : Index) : Mask :=
  ⟨s.val &&& (4095 ^^^ (1 <<< x.val)), Nat.lt_of_le_of_lt Nat.and_le_left s.isLt⟩
def precedes (x y : Index) := decide (x.val < y.val)
def signBits : Nat :=  0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00ffffffffffffffffffffffffffffffff0000000000000000ffffffff0000000e0000000000000000ffffffff0000000effffffffffffff000000000fff0c0e0fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff0003000000000000000000000000000000ffffffffffffff00030000000f00030203ffffffffffffffff00000000fffffff1000000000000fffcffff0003fffc0ccfffffffffffffff000000000fff0c0e0f0000000f00030203fffc0ddc0ecfdb32ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff00ffffffffffffffff00000000ffff00f200000000ffff00f2ffff00f200f302d3ffffffffffffffff00000000fffffff100000000000000fffffffff000f3f1f0ffffffff0000ff0dffff0002fff10edbffff00f200f302d3fffc0ddc0ecfdb32ffffffffffffffffffffffffffffff00000000000000fffcfffffff0fffcfdfcffffffff0000ff0d0000ff0dff0cfd2cffff00f2fff00ddcfffc0ddc0ecfdb32ffffffffffffff000000000fff0c0e0f0000000f00030203fffc0ddc0ecfdb32ffff00f200f302d3fffc0ddc0ecfdb32fffc0ddc0ecfdb3201d4e44def4d4d24
def seedSign (s : Mask) := signBits.testBit s.val
def count6 (s : Nat) : Nat := (0x6554544354434332544343324332322154434332433232214332322132212110 >>> (4*s)) &&& 15
def bits (s : Nat) : Nat := count6 (s % 64) + count6 (s / 64)
def count (s : Mask) := bits s.val
abbrev seed : Board 12 :=
  ⟨Index, Mask, precedes, fun s x => marked s x, put, cut, count, seedSign⟩

def every : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, f => f n && every n f

def f2 (s x y : Nat) := signBits.testBit (s ||| (1 <<< x) ||| (1 <<< y))
def f1 (s x : Nat) := signBits.testBit (s ||| (1 <<< x))
def triple (a b c : Bool) := (a == b) || (b == c)

def check4 (s : Nat) : Bool :=
  every 12 fun t => s.testBit t || every t fun z => s.testBit z ||
    every z fun y => s.testBit y || every y fun x => s.testBit x ||
    triple (f2 s x y ^^ f2 s z t) (f2 s x z ^^ f2 s y t) (f2 s x t ^^ f2 s y z)
def check3 (s : Nat) : Bool :=
  every 12 fun z => s.testBit z || every z fun y => s.testBit y ||
    every y fun x => s.testBit x ||
    triple (f2 s x y ^^ f1 s z) (f2 s x z ^^ f1 s y) (f2 s y z ^^ f1 s x)

def checkSize (s : Nat) :=
  decide (bits s ≤ 12) &&
  (bits s == 0 || !(every 12 fun x => !s.testBit x)) &&
  (bits s == 12 || !(every 12 fun x => s.testBit x)) &&
  every 12 fun x =>
    if s.testBit x then bits (s &&& (4095 ^^^ (1 <<< x))) + 1 == bits s
    else bits (s ||| (1 <<< x)) == bits s + 1

def delta (s x y : Nat) :=
  let t := s &&& (4095 ^^^ (1 <<< x))
  decide (y < x) ^^ f1 t y ^^ signBits.testBit s ^^ signBits.testBit t ^^ f1 s y

def same (s : Nat) (d : Bool) :=
  every 12 fun x => !s.testBit x || every 12 fun y => s.testBit y || delta s x y == d

def checkGap (s : Nat) := bits s != 3 || (!(same s false) && !(same s true))
def test (s : Nat) := checkSize s && checkGap s && check3 s && check4 s

theorem every_iff {n : Nat} {f : Nat → Bool} :
    every n f = true ↔ ∀ i, i < n → f i = true := by
  induction n with
  | zero => simp [every]
  | succ n ih =>
    rw [every, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hn,hi⟩ i h
      by_cases e : i = n
      · exact e ▸ hn
      exact hi i (by omega)
    · intro h
      exact ⟨h n (by omega), fun i hi => h i (by omega)⟩

def batch (i : Nat) := every 32 fun s => test (32*i+s)
end LV

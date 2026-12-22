import Activation

namespace Sandpile.Lattice
open Sandpile.Delay Sandpile.Boxes Sandpile.Hierarchy Classical
noncomputable section
variable {d : Nat}
open Sandpile.Charges Sandpile.Packing
open Sandpile.Endpoints

structure Schedule (d : Nat) where
  n : Nat → Nat
  L : Nat → Nat
  H : Nat → Int → Prop
  Q : Pass → Int
  D : Pass → Nat
  N : Pass → Nat
  R : Pass → Nat
  start : n 0 = 1
  unit : ∀ j, 0 < n j
  pos : ∀ j, 2 ≤ L j
  next : ∀ j, n (j+1) = n j * L j
  mono : ∀ j p, j ≤ p → ∀ u, H p u → H j u
  space : ∀ p, 0 < p → Spaced (H p) (2*n p)
  qpos : ∀ a, 0 < Q a / 2
  chain : ∀ a b, a ≠ b → (Q a ∣ Q b ∧ Q a ∣ Q b / 2) ∨
      (Q b ∣ Q a ∧ Q b ∣ Q a / 2)
  planes : ∀ a : Pass, 0 < a.1 → ∀ z, colour (Q a) z → H a.1 z
  scale : ∀ a, 10*D a ≤ R a
  large : ∀ a, 20 ≤ R a
  cap : ∀ a, 0 < N a
  short : ∀ a, 2*T (N a) (R a)+1 < L a.1
  gap : ∀ j, 2*T (N (j,false)) (R (j,false))+2 ≤ R (j,true)/2
  pad : ∀ a, 0 < a.1 → reach (budget d (D a) (N a) (n a.1)) (Q a) ≤
    (↑(R a/5):Int)*n a.1

namespace Schedule
variable (u : Schedule d)

theorem spacing (j p : Nat) (hp : j+1 ≤ p) :
    Spaced (u.H p) ((u.n j:Int)*u.L j) := by
  intro a b ha hb lt
  have h := u.space (j+1) (by omega) (u.mono _ _ hp a ha) (u.mono _ _ hp b hb) lt
  rw [u.next,Int.natCast_mul] at h
  have := Int.mul_nonneg (Int.natCast_nonneg (u.n j)) (Int.natCast_nonneg (u.L j))
  omega

def data (a : Pass) : PassData where
  D := u.D a
  N := u.N a
  R := u.R a
  n := u.n a.1
  H := u.H (a.1+1)
  gap := (u.n a.1:Int)*u.L a.1
  scale := u.scale a
  large := u.large a
  cap := u.cap a
  unit := u.unit _
  spacing := u.spacing _ _ (Nat.le_refl _)
  wide := Int.mul_le_mul_of_nonneg_left (by have := u.short a; omega)
    (Int.natCast_nonneg _)

def origin (j : Nat) (y : Site d) : Site d := fun i => y i / u.n j
def input (M : Region d) (a : Pass) :=
  if a.2 then (u.data (a.1,false)).carry M else M
def small (j : Nat) (M : Region d) := (u.data (j,false)).family M
def big (j : Nat) (M : Region d) := (u.data (j,true)).family (u.input M (j,true))
def out (j : Nat) (M : Region d) := (u.data (j,true)).carry (u.input M (j,true))

def slice (j : Nat) (M : Region d) : Stage d where
  L := u.L j
  n := u.n j
  pos := by have := u.pos j; omega
  unit := by have := u.unit j; omega
  H := u.H (j+1)
  P := u.H (j+1)
  sub := fun _ => id
  spacing := u.spacing _ _ (Nat.le_refl _)
  S := u.small j M
  B := u.big j M

theorem sizes (j : Nat) (M : Region d) : (u.slice j M).Sizes := by
  constructor
  · change (↑(2*T (u.N (j,false)) (u.R (j,false))):Int)+1 < u.L j
    have h := u.short (j,false); dsimp only at h; omega
  · change (↑(2*T (u.N (j,true)) (u.R (j,true))):Int)+1 < u.L j
    have h := u.short (j,true); dsimp only at h; omega
  · intro a b ne x y hx hy
    obtain ⟨i,h⟩ := (u.data (j,true)).sep (u.input M (j,true)) ne hx hy
    change ∃ i, x i + ((↑(2*T (u.N (j,false)) (u.R (j,false))):Int)+2) < y i ∨
      y i + ((↑(2*T (u.N (j,false)) (u.R (j,false))):Int)+2) < x i
    have := u.gap j
    simp only [data] at h
    exact ⟨i,by omega⟩

def full (w : Field d) (j : Nat) (x : Site d) :=
  ∀ y, u.origin j y = x → w.F j y
def miss (w : Field d) (r j : Nat) (M : Region d) (x : Site d) :=
  j < r ∧ ¬(u.slice j M).Seeded x (u.full w j) ((r-(j+1):Nat):Int)
def promote (j : Nat) (M : Region d) (x : Site d) :=
  ∃ y, (u.slice j M).par y = x ∧ u.out j M y
def defect (w : Field d) (s : Nat) (x : Site d) :=
  ∃ y, u.origin 1 y = x ∧ s < 2*badCount w.P y

def marks (w : Field d) (s r : Nat) : Nat → Region d
  | 0 => fun _ => False
  | j+1 => fun x =>
    let M := marks w s r j
    (j = 0 ∧ u.defect w s x) ∨ u.promote j M x ∨ u.miss w r j M x

theorem empty (x : Site d) : ¬(u.slice 0 (fun _ => False)).blocked x := by
  rintro (a|b)
  · obtain ⟨_,_,h⟩ := (u.data (0,false)).has_mark a
    exact h
  · obtain ⟨_,_,h⟩ := (u.data (0,true)).has_mark b
    exact h.1

def build (w : Field d) (s r : Nat) : Scales d where
  L j := u.L j
  n j := u.n j
  H := u.H
  unit j := by have := u.unit j; omega
  pos j := by have := u.pos j; omega
  next j := by rw [u.next,Int.natCast_mul]
  mono := u.mono
  space := u.spacing
  topSpace := u.space
  S j := u.small j (u.marks w s r j)
  B j := u.big j (u.marks w s r j)
  shortS j := (u.sizes j _).shortS
  shortB j := (u.sizes j _).shortB
  gap j := (u.sizes j _).gap
  base := u.empty

theorem address (w : Field d) (s r j : Nat) (x : Site d) :
    (u.build w s r).addr j x = u.origin j x := by
  induction j with
  | zero => rw [Scales.addr]; funext i; simp [origin,u.start]
  | succ j ih =>
    rw [Scales.addr,ih]; funext i
    change x i / u.n j / u.L j = x i / u.n (j+1)
    rw [Int.ediv_ediv_of_nonneg (Int.natCast_nonneg _),u.next,Int.natCast_mul]

#print axioms build
end Schedule
end
end Sandpile.Lattice

import RibbonEuler
import Reduction

/-!
Combinatorial oriented alternating link diagrams on the sphere S²
(4-regular spherical signed rotation systems), with Seifert circles,
diagram complexity, Figure 11 crossing swaps, spherical views (isomorphisms
and global turnover), combinatorial flypes, curls and nugatory crossings.

Convention at each crossing `v < n`:
- Darts `4*v + 0, 4*v + 1, 4*v + 2, 4*v + 3` in counterclockwise order.
- `4*v + 0` is under-in, `4*v + 2` is under-out.
- For a positive crossing (`sign v = true`), `4*v + 3` is over-in and `4*v + 1` is over-out.
- For a negative crossing (`sign v = false`), `4*v + 1` is over-in and `4*v + 3` is over-out.
- Face permutation: `faceNext mate d = turn (mate d) 3` (left face of dart `d`).
-/
namespace Diag
open Ribbon Swaps

def turn (d k : Nat) : Nat := 4 * (d / 4) + (d + k) % 4

def overIn (sign : Nat → Bool) (v : Nat) : Nat := if sign v then 3 else 1
def overOut (sign : Nat → Bool) (v : Nat) : Nat := if sign v then 1 else 3

def isInBool (sign : Nat → Bool) (d : Nat) : Bool :=
  d % 4 == 0 || d % 4 == overIn sign (d / 4)

def isOutBool (sign : Nat → Bool) (d : Nat) : Bool :=
  d % 4 == 2 || d % 4 == overOut sign (d / 4)

def smoothOut (sign : Nat → Bool) (d : Nat) : Nat :=
  if d % 4 == 0 then 4 * (d / 4) + overOut sign (d / 4) else 4 * (d / 4) + 2

def smoothIn (sign : Nat → Bool) (d : Nat) : Nat :=
  if d % 4 == 2 then 4 * (d / 4) + overIn sign (d / 4) else 4 * (d / 4)

/-- Side of the Seifert circle at incoming dart `d`: true if the smoothed corner
turns counterclockwise (other strand on the left), false if clockwise. -/
def side (sign : Nat → Bool) (d : Nat) : Bool :=
  (d % 4 == 0) == sign (d / 4)

def faceNext (mate : Nat → Nat) (d : Nat) : Nat := turn (mate d) 3
def facePrev (mate : Nat → Nat) (d : Nat) : Nat := mate (turn d 1)

theorem turn_lt {n d k : Nat} (hd : d < 4 * n) : turn d k < 4 * n := by
  unfold turn; omega

theorem turn_div {d k : Nat} : turn d k / 4 = d / 4 := by
  unfold turn; omega

theorem turn_add (d j k : Nat) : turn (turn d j) k = turn d (j + k) := by
  unfold turn
  have hdiv : (4 * (d / 4) + (d + j) % 4) / 4 = d / 4 := by omega
  rw [hdiv]
  have hmod : (4 * (d / 4) + (d + j) % 4 + k) % 4 = (d + (j + k)) % 4 := by omega
  rw [hmod]

theorem turn_zero (d : Nat) : turn d 0 = d := by
  unfold turn; omega

theorem turn_four (d : Nat) : turn d 4 = d := by
  unfold turn; omega

theorem turn_1_3 (d : Nat) : turn (turn d 1) 3 = d := by
  rw [turn_add, turn_four]

theorem turn_3_1 (d : Nat) : turn (turn d 3) 1 = d := by
  rw [turn_add, turn_four]

theorem isIn_iff_not_isOut (sign : Nat → Bool) (d : Nat) :
    isInBool sign d = !isOutBool sign d := by
  unfold isInBool isOutBool overIn overOut
  cases sign (d / 4) <;>
  (have : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega) <;>
  rcases this with h | h | h | h <;> simp [h]

theorem smoothOut_isOut (sign : Nat → Bool) {d : Nat} (hd : isInBool sign d = true) :
    isOutBool sign (smoothOut sign d) = true := by
  unfold isInBool isOutBool smoothOut overIn overOut at *
  have hdiv0 : (4 * (d / 4) + 1) / 4 = d / 4 := by omega
  have hdiv2 : (4 * (d / 4) + 2) / 4 = d / 4 := by omega
  have hdiv3 : (4 * (d / 4) + 3) / 4 = d / 4 := by omega
  cases hs : sign (d / 4) <;>
  (have : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega) <;>
  rcases this with h | h | h | h <;> simp [hs, h, hdiv0, hdiv2, hdiv3] at hd ⊢

theorem smoothIn_isIn (sign : Nat → Bool) {d : Nat} (hd : isOutBool sign d = true) :
    isInBool sign (smoothIn sign d) = true := by
  unfold isInBool isOutBool smoothIn overIn overOut at *
  have hdiv0 : (4 * (d / 4)) / 4 = d / 4 := by omega
  have hdiv1 : (4 * (d / 4) + 1) / 4 = d / 4 := by omega
  have hdiv3 : (4 * (d / 4) + 3) / 4 = d / 4 := by omega
  cases hs : sign (d / 4) <;>
  (have : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega) <;>
  rcases this with h | h | h | h <;> simp [hs, h, hdiv0, hdiv1, hdiv3] at hd ⊢

theorem smoothIn_smoothOut (sign : Nat → Bool) {d : Nat} (hd : isInBool sign d = true) :
    smoothIn sign (smoothOut sign d) = d := by
  unfold isInBool smoothIn smoothOut overIn overOut at *
  have hdiv1 : (4 * (d / 4) + 1) / 4 = d / 4 := by omega
  have hdiv2 : (4 * (d / 4) + 2) / 4 = d / 4 := by omega
  have hdiv3 : (4 * (d / 4) + 3) / 4 = d / 4 := by omega
  cases hs : sign (d / 4) <;>
  (have : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega) <;>
  rcases this with h | h | h | h <;> simp [hs, h, hdiv1, hdiv2, hdiv3] at hd ⊢ <;> omega

theorem smoothOut_smoothIn (sign : Nat → Bool) {d : Nat} (hd : isOutBool sign d = true) :
    smoothOut sign (smoothIn sign d) = d := by
  unfold isOutBool smoothIn smoothOut overIn overOut at *
  have hdiv0 : (4 * (d / 4)) / 4 = d / 4 := by omega
  have hdiv1 : (4 * (d / 4) + 1) / 4 = d / 4 := by omega
  have hdiv3 : (4 * (d / 4) + 3) / 4 = d / 4 := by omega
  cases hs : sign (d / 4) <;>
  (have : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega) <;>
  rcases this with h | h | h | h <;> simp [hs, h, hdiv0, hdiv1, hdiv3] at hd ⊢ <;> omega

theorem smoothOut_lt {n : Nat} (sign : Nat → Bool) {d : Nat} (hd : d < 4 * n) :
    smoothOut sign d < 4 * n := by
  unfold smoothOut overOut; split <;> (try split) <;> omega

theorem smoothIn_lt {n : Nat} (sign : Nat → Bool) {d : Nat} (hd : d < 4 * n) :
    smoothIn sign d < 4 * n := by
  unfold smoothIn overIn; split <;> (try split) <;> omega

theorem smoothOut_div (sign : Nat → Bool) (d : Nat) :
    smoothOut sign d / 4 = d / 4 := by
  unfold smoothOut overOut; split <;> (try split) <;> omega

theorem smoothIn_div (sign : Nat → Bool) (d : Nat) :
    smoothIn sign d / 4 = d / 4 := by
  unfold smoothIn overIn; split <;> (try split) <;> omega

theorem smoothOut_mod2 (sign : Nat → Bool) {d : Nat} (hd : isInBool sign d = true) :
    smoothOut sign d % 2 ≠ d % 2 := by
  unfold isInBool smoothOut overIn overOut at *
  cases hs : sign (d / 4) <;>
  (have : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega) <;>
  rcases this with h | h | h | h <;> simp [hs, h] at hd ⊢ <;> omega

/-- Undirected reachability on vertices `< n` via `mate` edges. -/
def Reachable (n : Nat) (mate : Nat → Nat) (u v : Nat) : Prop :=
  RTC (fun x y => ∃ d < 4 * n, d / 4 = x ∧ mate d / 4 = y) u v

/-- A connected 4-regular diagram on `n` crossings is spherical iff its face
permutation `faceNext mate` has `n + 2` orbits on `List.range (4 * n)` (Euler formula V - E + F = 2). -/
def Spherical (n : Nat) (mate : Nat → Nat) : Prop :=
  HasOrbits (List.range (4 * n)) (faceNext mate) (n + 2)

/-- A connected oriented alternating spherical link diagram with `n ≥ 1` crossings. -/
structure Diagram where
  n : Nat
  pos : 0 < n
  sign : Nat → Bool
  mate : Nat → Nat
  mate_lt : ∀ d < 4 * n, mate d < 4 * n
  mate_inv : ∀ d < 4 * n, mate (mate d) = d
  mate_ne : ∀ d < 4 * n, mate d ≠ d
  mate_alt : ∀ d < 4 * n,
    (isOutBool sign d = true ↔ isInBool sign (mate d) = true) ∧
    d % 2 ≠ (mate d) % 2
  connected : ∀ u < n, ∀ v < n, Reachable n mate u v
  spherical : Spherical n mate

namespace Diagram

def darts (D : Diagram) : List Nat := List.range (4 * D.n)
def inDarts (D : Diagram) : List Nat := D.darts.filter (isInBool D.sign)
def seifertNext (D : Diagram) (d : Nat) : Nat := D.mate (smoothOut D.sign d)
def seifertPrev (D : Diagram) (d : Nat) : Nat := smoothIn D.sign (D.mate d)
def isTrans (D : Diagram) (d : Nat) : Bool := side D.sign d != side D.sign (D.seifertNext d)

theorem mem_inDarts_iff (D : Diagram) {d : Nat} :
    d ∈ D.inDarts ↔ d < 4 * D.n ∧ isInBool D.sign d = true := by
  simp [inDarts, darts]

theorem seifertNext_mem (D : Diagram) {d : Nat} (hd : d ∈ D.inDarts) :
    D.seifertNext d ∈ D.inDarts := by
  rw [mem_inDarts_iff] at hd ⊢
  have hlt := smoothOut_lt D.sign hd.1
  have hout := smoothOut_isOut D.sign hd.2
  exact ⟨D.mate_lt _ hlt, (D.mate_alt _ hlt).1.mp hout⟩

theorem seifertPrev_mem (D : Diagram) {d : Nat} (hd : d ∈ D.inDarts) :
    D.seifertPrev d ∈ D.inDarts := by
  rw [mem_inDarts_iff] at hd ⊢
  have hlt := D.mate_lt d hd.1
  have hout : isOutBool D.sign (D.mate d) = true := by
    have := (D.mate_alt (D.mate d) hlt).1
    rw [D.mate_inv d hd.1] at this
    exact this.mpr hd.2
  exact ⟨smoothIn_lt D.sign hlt, smoothIn_isIn D.sign hout⟩

theorem seifertPrev_next (D : Diagram) {d : Nat} (hd : d ∈ D.inDarts) :
    D.seifertPrev (D.seifertNext d) = d := by
  rw [mem_inDarts_iff] at hd
  simp only [seifertPrev, seifertNext]
  rw [D.mate_inv _ (smoothOut_lt D.sign hd.1), smoothIn_smoothOut D.sign hd.2]

theorem seifertNext_prev (D : Diagram) {d : Nat} (hd : d ∈ D.inDarts) :
    D.seifertNext (D.seifertPrev d) = d := by
  rw [mem_inDarts_iff] at hd
  have hlt := D.mate_lt d hd.1
  have hout : isOutBool D.sign (D.mate d) = true := by
    have := (D.mate_alt (D.mate d) hlt).1
    rw [D.mate_inv d hd.1] at this
    exact this.mpr hd.2
  simp only [seifertPrev, seifertNext]
  rw [smoothOut_smoothIn D.sign hout, D.mate_inv d hd.1]

/-- All incoming darts along a Seifert circle have the same parity (`d % 2`). -/
theorem seifertNext_mod2 (D : Diagram) {d : Nat} (hd : d ∈ D.inDarts) :
    D.seifertNext d % 2 = d % 2 := by
  rw [mem_inDarts_iff] at hd
  have h1 := smoothOut_mod2 D.sign hd.2
  have h2 := (D.mate_alt _ (smoothOut_lt D.sign hd.1)).2
  show D.mate (smoothOut D.sign d) % 2 = d % 2
  omega

/-- Collect the orbit of `start` under `f` with fuel. -/
def orbitFrom (f : Nat → Nat) : Nat → Nat → Nat → List Nat
  | 0, _, _ => []
  | fuel + 1, start, curr =>
    let next := f curr
    if next == start then [curr] else curr :: orbitFrom f fuel start next

def orbitList (D : Diagram) (d : Nat) : List Nat :=
  orbitFrom D.seifertNext (2 * D.n) d d

def orbitMin (D : Diagram) (d : Nat) : Nat :=
  (D.orbitList d).foldl min d

def circleTrans (D : Diagram) (d : Nat) : Nat :=
  ((D.orbitList d).filter D.isTrans).length

/-- Diagram complexity: sum over all Seifert circles of `max(r - 1, 0)`,
where `2r` is the number of side transitions around the circle. -/
def cpx (D : Diagram) : Nat :=
  ((D.inDarts.filter fun d => d == D.orbitMin d).map fun d => D.circleTrans d / 2 - 1).sum

/-- Orientation-preserving isomorphism of signed rotation systems. -/
def IsIso (D1 D2 : Diagram) : Prop :=
  D1.n = D2.n ∧
  ∃ φ ψ : Nat → Nat,
    (∀ d < 4 * D1.n, φ d < 4 * D2.n) ∧
    (∀ d < 4 * D2.n, ψ d < 4 * D1.n) ∧
    (∀ d < 4 * D1.n, ψ (φ d) = d) ∧
    (∀ d < 4 * D2.n, φ (ψ d) = d) ∧
    (∀ d < 4 * D1.n, φ (D1.mate d) = D2.mate (φ d)) ∧
    (∀ d < 4 * D1.n, φ (turn d 1) = turn (φ d) 1) ∧
    (∀ d < 4 * D1.n, d % 2 = (φ d) % 2) ∧
    (∀ d < 4 * D1.n, isInBool D1.sign d = isInBool D2.sign (φ d))

/-- Dart reflection for a 180-degree rotation of S² in S³ (global turnover):
reverses cyclic rotation at every vertex and switches over/under levels,
preserving strand orientation and crossing signs. -/
def flipDart (sign : Nat → Bool) (d : Nat) : Nat :=
  4 * (d / 4) + if sign (d / 4) then (3 - d % 4) else (5 - d % 4) % 4

theorem flipDart_lt {n : Nat} (sign : Nat → Bool) {d : Nat} (hd : d < 4 * n) :
    flipDart sign d < 4 * n := by
  unfold flipDart; split <;> omega

theorem flipDart_div (sign : Nat → Bool) (d : Nat) :
    flipDart sign d / 4 = d / 4 := by
  unfold flipDart; split <;> omega

theorem flipDart_inv (sign : Nat → Bool) (d : Nat) :
    flipDart sign (flipDart sign d) = d := by
  unfold flipDart
  have hdiv : (4 * (d / 4) + if sign (d / 4) then 3 - d % 4 else (5 - d % 4) % 4) / 4 = d / 4 := by
    split <;> omega
  rw [hdiv]
  cases hs : sign (d / 4) <;>
  (have : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega) <;>
  rcases this with h | h | h | h <;> simp [h] <;> omega

theorem flipDart_turn1 (sign : Nat → Bool) (d : Nat) :
    flipDart sign (turn d 1) = turn (flipDart sign d) 3 := by
  unfold flipDart turn
  have h1 : (4 * (d / 4) + (d + 1) % 4) / 4 = d / 4 := by omega
  have h2 : (4 * (d / 4) + if sign (d / 4) then 3 - d % 4 else (5 - d % 4) % 4) / 4 = d / 4 := by
    split <;> omega
  rw [h1, h2]
  cases hs : sign (d / 4) <;>
  (have : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega) <;>
  rcases this with h | h | h | h <;> simp [h] <;> omega

theorem flipDart_turn3 (sign : Nat → Bool) (d : Nat) :
    flipDart sign (turn d 3) = turn (flipDart sign d) 1 := by
  have := flipDart_turn1 sign (turn d 3)
  rw [turn_3_1] at this
  have := congrArg (fun x => turn x 1) this
  rw [turn_3_1] at this
  exact this.symm

theorem flipDart_mod2 (sign : Nat → Bool) (d : Nat) :
    flipDart sign d % 2 ≠ d % 2 := by
  unfold flipDart
  cases hs : sign (d / 4) <;>
  (have : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega) <;>
  rcases this with h | h | h | h <;> simp [h] <;> omega

theorem flipDart_isIn (sign : Nat → Bool) (d : Nat) :
    isInBool sign (flipDart sign d) = isInBool sign d := by
  unfold isInBool flipDart overIn
  have hdiv : (4 * (d / 4) + if sign (d / 4) then 3 - d % 4 else (5 - d % 4) % 4) / 4 = d / 4 := by
    split <;> omega
  rw [hdiv]
  cases hs : sign (d / 4) <;>
  (have : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega) <;>
  rcases this with h | h | h | h <;> simp [h] <;> omega

theorem flipDart_isOut (sign : Nat → Bool) (d : Nat) :
    isOutBool sign (flipDart sign d) = isOutBool sign d := by
  have h1 := isIn_iff_not_isOut sign (flipDart sign d)
  have h2 := isIn_iff_not_isOut sign d
  rw [flipDart_isIn] at h1
  cases h3 : isOutBool sign (flipDart sign d) <;> cases h4 : isOutBool sign d <;> simp_all

theorem flipDart_smoothOut (sign : Nat → Bool) {d : Nat} (hd : isInBool sign d = true) :
    smoothOut sign (flipDart sign d) = flipDart sign (smoothOut sign d) := by
  have hd0 : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
  have hdv1 : (4 * (d / 4) + 1) / 4 = d / 4 := by omega
  have hdv2 : (4 * (d / 4) + 2) / 4 = d / 4 := by omega
  have hdv3 : (4 * (d / 4) + 3) / 4 = d / 4 := by omega
  unfold isInBool smoothOut flipDart overIn overOut at *
  cases hs : sign (d / 4) <;> rcases hd0 with h | h | h | h <;>
    simp [hs, h, hdv1, hdv2, hdv3] at hd ⊢ <;> omega

theorem flipDart_side (sign : Nat → Bool) {d : Nat} (hd : isInBool sign d = true) :
    side sign (flipDart sign d) = !side sign d := by
  unfold isInBool side flipDart overIn at *
  have hdiv : (4 * (d / 4) + if sign (d / 4) then 3 - d % 4 else (5 - d % 4) % 4) / 4 = d / 4 := by
    split <;> omega
  rw [hdiv]
  cases hs : sign (d / 4) <;>
  (have : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega) <;>
  rcases this with h | h | h | h <;> simp [hs, h] at hd ⊢ <;> omega

/-- Global turnover of a diagram (180-degree rotation of S² in S³). -/
def turnover (D : Diagram) : Diagram where
  n := D.n
  pos := D.pos
  sign := D.sign
  mate := fun d => flipDart D.sign (D.mate (flipDart D.sign d))
  mate_lt := fun d hd => flipDart_lt D.sign (D.mate_lt _ (flipDart_lt D.sign hd))
  mate_inv := fun d hd => by
    rw [flipDart_inv, D.mate_inv _ (flipDart_lt D.sign hd), flipDart_inv]
  mate_ne := fun d hd heq => by
    have := congrArg (flipDart D.sign) heq
    rw [flipDart_inv] at this
    exact D.mate_ne _ (flipDart_lt D.sign hd) this
  mate_alt := fun d hd => by
    have hlt := flipDart_lt D.sign hd
    have halt := D.mate_alt _ hlt
    constructor
    · rw [← flipDart_isOut D.sign d, halt.1, flipDart_isIn D.sign]
    · have h1 := flipDart_mod2 D.sign d
      have h2 := flipDart_mod2 D.sign (D.mate (flipDart D.sign d))
      omega
  connected := fun u hu v hv => by
    have hp := D.connected u hu v hv
    clear hu hv
    induction hp with
    | refl x => exact .refl x
    | @step x y _ hst _ ih =>
      obtain ⟨d, hd, hdx, hmy⟩ := hst
      refine .step ⟨flipDart D.sign d, flipDart_lt D.sign hd, ?_, ?_⟩ ih
      · rw [flipDart_div, hdx]
      · dsimp; rw [flipDart_inv, flipDart_div, hmy]
  spherical := by
    obtain ⟨c, hb, hs, he⟩ := D.spherical
    let f := faceNext D.mate
    let g := facePrev D.mate
    let f' := faceNext (fun d => flipDart D.sign (D.mate (flipDart D.sign d)))
    have hf_mem : ∀ x ∈ List.range (4 * D.n), f x ∈ List.range (4 * D.n) := by
      intro x hx; exact List.mem_range.mpr (turn_lt (D.mate_lt x (List.mem_range.mp hx)))
    have hg_mem : ∀ x ∈ List.range (4 * D.n), g x ∈ List.range (4 * D.n) := by
      intro x hx; exact List.mem_range.mpr (D.mate_lt _ (turn_lt (List.mem_range.mp hx)))
    have hfg : ∀ x ∈ List.range (4 * D.n), g (f x) = x := by
      intro x hx; simp only [f, g, faceNext, facePrev]
      rw [turn_3_1, D.mate_inv x (List.mem_range.mp hx)]
    have hgf : ∀ x ∈ List.range (4 * D.n), f (g x) = x := by
      intro x hx; simp only [f, g, faceNext, facePrev]
      rw [D.mate_inv _ (turn_lt (List.mem_range.mp hx)), turn_1_3]
    -- Conjugate f' to g via α d := D.mate (flipDart D.sign d), with inverse αInv d := flipDart D.sign (D.mate d)
    let α : Nat → Nat := fun d => D.mate (flipDart D.sign d)
    let αInv : Nat → Nat := fun d => flipDart D.sign (D.mate d)
    have hα_lt : ∀ d < 4 * D.n, α d < 4 * D.n := fun d hd => D.mate_lt _ (flipDart_lt D.sign hd)
    have hαInv_lt : ∀ d < 4 * D.n, αInv d < 4 * D.n := fun d hd => flipDart_lt D.sign (D.mate_lt d hd)
    have hα_left : ∀ d < 4 * D.n, αInv (α d) = d := fun d hd => by
      simp only [α, αInv]; rw [D.mate_inv _ (flipDart_lt D.sign hd), flipDart_inv]
    have hα_right : ∀ d < 4 * D.n, α (αInv d) = d := fun d hd => by
      simp only [α, αInv]; rw [flipDart_inv, D.mate_inv d hd]
    have hconj : ∀ d < 4 * D.n, α (f' d) = g (α d) := fun d _ => by
      simp only [α, f', g, faceNext, facePrev]
      rw [← flipDart_turn1, flipDart_inv]
    have hrep_conj : ∀ k d, d < 4 * D.n → α (Nat.repeat f' k d) = Nat.repeat g k (α d) := by
      intro k
      induction k with
      | zero => intro d _; rfl
      | succ k ih =>
        intro d hd
        have hf'_lt : ∀ u < 4 * D.n, f' u < 4 * D.n := fun u hu =>
          turn_lt (flipDart_lt D.sign (D.mate_lt _ (flipDart_lt D.sign hu)))
        have hlt_k : Nat.repeat f' k d < 4 * D.n := by
          have := repeat_mem (S := List.range (4 * D.n))
            (fun x hx => List.mem_range.mpr (hf'_lt x (List.mem_range.mp hx)))
            (List.mem_range.mpr hd) k
          exact List.mem_range.mp this
        show α (f' (Nat.repeat f' k d)) = g (Nat.repeat g k (α d))
        rw [hconj _ hlt_k, ih d hd]
    refine ⟨fun d => c (α d), ?_, ?_, ?_⟩
    · intro d hd; exact hb _ (List.mem_range.mpr (hα_lt d (List.mem_range.mp hd)))
    · intro j hj
      obtain ⟨x, hx, hcx⟩ := hs j hj
      have hxlt := List.mem_range.mp hx
      exact ⟨αInv x, List.mem_range.mpr (hαInv_lt x hxlt), by dsimp; rw [hα_right x hxlt, hcx]⟩
    · intro d1 hd1 d2 hd2
      have h1 := List.mem_range.mp hd1
      have h2 := List.mem_range.mp hd2
      rw [he _ (List.mem_range.mpr (hα_lt d1 h1)) _ (List.mem_range.mpr (hα_lt d2 h2)),
          ← sameOrbit_inv_iff hf_mem hg_mem hfg hgf (List.mem_range.mpr (hα_lt d1 h1)) (List.mem_range.mpr (hα_lt d2 h2))]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k, ?_⟩
        have hlt_k : Nat.repeat f' k d1 < 4 * D.n := by
          have hf'_lt : ∀ u < 4 * D.n, f' u < 4 * D.n := fun u hu =>
            turn_lt (flipDart_lt D.sign (D.mate_lt _ (flipDart_lt D.sign hu)))
          exact List.mem_range.mp (repeat_mem (S := List.range (4 * D.n))
            (fun x hx => List.mem_range.mpr (hf'_lt x (List.mem_range.mp hx))) hd1 k)
        have := congrArg αInv (hrep_conj k d1 h1 |>.trans hk)
        rwa [hα_left _ hlt_k, hα_left d2 h2] at this
      · rintro ⟨k, hk⟩
        exact ⟨k, by rw [← hrep_conj k d1 h1, hk]⟩

/-- Two diagrams are equivalent views if related by spherical isomorphism
and optionally a global turnover (180-degree rotation in S³). -/
def IsView (D1 D2 : Diagram) : Prop :=
  D1.IsIso D2 ∨ D1.turnover.IsIso D2

/-- Reconnect 3 undirected edges along a Seifert circle for a Figure 11 crossing swap. -/
def swapMate (mate : Nat → Nat) (p_out d1 a_out e1 b_out q : Nat) (x : Nat) : Nat :=
  if x == p_out then e1
  else if x == e1 then p_out
  else if x == b_out then d1
  else if x == d1 then b_out
  else if x == a_out then q
  else if x == q then a_out
  else mate x

/-- A Figure 11 crossing swap exchanges two cyclically adjacent maximal runs
of opposite sides on a Seifert circle with at least 4 runs (`circleTrans ≥ 4`). -/
def Fig11Swap (D D' : Diagram) : Prop :=
  D'.n = D.n ∧ (∀ v < D.n, D'.sign v = D.sign v) ∧
  ∃ (d1 d_a e1 e_b : Nat) (s : Bool) (k1 k2 : Nat),
    d1 ∈ D.inDarts ∧
    4 ≤ D.circleTrans d1 ∧
    side D.sign (D.seifertPrev d1) = !s ∧
    Nat.repeat D.seifertNext k1 d1 = d_a ∧
    (∀ i ≤ k1, side D.sign (Nat.repeat D.seifertNext i d1) = s) ∧
    D.seifertNext d_a = e1 ∧
    Nat.repeat D.seifertNext k2 e1 = e_b ∧
    (∀ j ≤ k2, side D.sign (Nat.repeat D.seifertNext j e1) = !s) ∧
    side D.sign (D.seifertNext e_b) = s ∧
    let p_out := smoothOut D.sign (D.seifertPrev d1)
    let a_out := smoothOut D.sign d_a
    let b_out := smoothOut D.sign e_b
    let q := D.seifertNext e_b
    ∀ d < 4 * D.n, D'.mate d = swapMate D.mate p_out d1 a_out e1 b_out q d

/-- A crossing `v` is a curl if one of its two smoothed corners forms a self-loop
(a 1-contact Seifert circle). -/
def IsCurl (D : Diagram) (v : Nat) : Prop :=
  v < D.n ∧ ∃ d ∈ D.inDarts, d / 4 = v ∧ D.seifertNext d = d

/-- Separating opposite corner darts of crossing `v` (their left faces lie in the
two corners separating the two smoothed pairs at `v`). -/
def sepCorner1 (sign : Nat → Bool) (v : Nat) : Nat :=
  if sign v then 4 * v + 1 else 4 * v + 0

def sepCorner2 (sign : Nat → Bool) (v : Nat) : Nat :=
  if sign v then 4 * v + 3 else 4 * v + 2

/-- A crossing `v` is nugatory if `V \ {v}` partitions into two sides `S1, S2`
with no edges between them, each side receiving one smoothed pair of `v`, and
the two opposite separating corners at `v` lie in the same face. -/
def IsNugatory (D : Diagram) (v : Nat) : Prop :=
  v < D.n ∧
  ∃ f : Nat → Bool,
    (∀ d < 4 * D.n, d / 4 ≠ v → D.mate d / 4 ≠ v → f (d / 4) = f (D.mate d / 4)) ∧
    (D.mate (4 * v + 0) / 4 ≠ v → f (D.mate (4 * v + 0) / 4) = false) ∧
    (D.mate (4 * v + overOut D.sign v) / 4 ≠ v → f (D.mate (4 * v + overOut D.sign v) / 4) = false) ∧
    (D.mate (4 * v + overIn D.sign v) / 4 ≠ v → f (D.mate (4 * v + overIn D.sign v) / 4) = true) ∧
    (D.mate (4 * v + 2) / 4 ≠ v → f (D.mate (4 * v + 2) / 4) = true) ∧
    SameOrbit (faceNext D.mate) (sepCorner1 D.sign v) (sepCorner2 D.sign v)

def Reduced (D : Diagram) : Prop := ∀ v < D.n, ¬ D.IsNugatory v

/-- Number of undirected edges (counted as directed darts / 2) crossing a 2-coloring `f`. -/
def edgeCut (D : Diagram) (f : Nat → Bool) : Nat :=
  ((D.darts.filter fun d => f (d / 4) != f (D.mate d / 4)).length) / 2

def IsPrimeDiagram (D : Diagram) : Prop :=
  D.Reduced ∧
  ∀ f : Nat → Bool, D.edgeCut f ≤ 2 → ∃ b : Bool, ∀ u < D.n, f u = b

/-- Join two darts together in an involution `m`. -/
def joinPair (u v : Nat) (m : Nat → Nat) (x : Nat) : Nat :=
  if x == u then v else if x == v then u else m x

/-- Six-join local flype rewiring on the chosen side `inSide` at pivot dart `ur`
and exit darts `a, b` (matching `Collar.result`). -/
def flypeMate (mate : Nat → Nat) (ur a b : Nat) : Nat → Nat :=
  let ul := turn ur 1
  let ll := turn ur 2
  let lr := turn ur 3
  let m1 := joinPair (mate ul) (mate lr) mate
  let m2 := joinPair (mate ll) (mate ur) m1
  let m3 := joinPair b ul m2
  let m4 := joinPair a ll m3
  let m5 := joinPair ur (mate a) m4
  joinPair lr (mate b) m5

/-- Combinatorial flype move (Kindred [K], Definitions 2.9 and 2.11):
either a spherical view (`IsIso`, planar isotopy, or `turnover.IsIso`, an entire flype
viewing the diagram from the opposite side of `S²` in `S³`), or a nontrivial flype across
a flyping circle passing through a crossing `v` and two ordinary edge points separating
`V \ {v}` into two nonempty tangles.
Note on orientations: in the nontrivial branch, `isInBool` is preserved at `v`. When an
oriented flype on side `S` reverses both strand directions at `v` (the anti-parallel case
where `a` is incoming to `S` and `b` is outgoing from `S`), turning the complementary side
`V \ (S ∪ {v})` preserves `isInBool` at `v` and yields a valid nontrivial `IsFlype` step,
and composing with a global turnover (`IsView`, now included in `IsFlype`) recovers the
oriented flype on `S`. Thus `FlypeChain` generates all oriented flypes of Kindred
Definitions 2.9 and 2.11. -/
def IsFlype (D1 D2 : Diagram) : Prop :=
  D1.IsView D2 ∨
  ∃ (v : Nat) (f : Nat → Bool) (p : Bool) (ur a b : Nat),
    v < D1.n ∧
    -- f separates V \ {v} into two nonempty sides with ≤ 2 residual crossing edges
    (∃ u1 < D1.n, u1 ≠ v ∧ f u1 = false) ∧
    (∃ u2 < D1.n, u2 ≠ v ∧ f u2 = true) ∧
    (((D1.darts.filter fun d =>
      d / 4 ≠ v && D1.mate d / 4 ≠ v && (f (d / 4) != f (D1.mate d / 4))).length) / 2 ≤ 2) ∧
    -- Chosen side S := { u ≠ v | f u ^^ p }
    let inS := fun d => d / 4 != v && (f (d / 4) ^^ p)
    -- ur is at v with ur, lr entering S and ul, ll leaving S
    ur / 4 = v ∧
    inS (D1.mate ur) = true ∧ inS (D1.mate (turn ur 3)) = true ∧
    inS (D1.mate (turn ur 1)) = false ∧ inS (D1.mate (turn ur 2)) = false ∧
    -- a, b are the two distinct exit darts from S (not going to v) matching top and bottom faces of v
    a < 4 * D1.n ∧ b < 4 * D1.n ∧ a ≠ b ∧
    inS a = true ∧ D1.mate a / 4 ≠ v ∧ inS (D1.mate a) = false ∧
    inS b = true ∧ D1.mate b / 4 ≠ v ∧ inS (D1.mate b) = false ∧
    SameOrbit (faceNext D1.mate) ur a ∧
    SameOrbit (faceNext D1.mate) (turn ur 2) (D1.mate b) ∧
    -- D2 is isomorphic to the signed rotation system obtained by turning S over
    -- (reversing rotations and switching levels inside S via flipDart) and applying flypeMate
    D1.n = D2.n ∧
    ∃ φ ψ : Nat → Nat,
      (∀ d < 4 * D1.n, φ d < 4 * D2.n) ∧
      (∀ d < 4 * D2.n, ψ d < 4 * D1.n) ∧
      (∀ d < 4 * D1.n, ψ (φ d) = d) ∧
      (∀ d < 4 * D2.n, φ (ψ d) = d) ∧
      (∀ d < 4 * D1.n, φ (flypeMate D1.mate ur a b d) = D2.mate (φ d)) ∧
      (∀ d < 4 * D1.n, φ (turn d (if inS d then 3 else 1)) = turn (φ d) 1) ∧
      (∀ d < 4 * D1.n, (if inS d then 1 - d % 2 else d % 2) = (φ d) % 2) ∧
      (∀ d < 4 * D1.n, isInBool D1.sign d = isInBool D2.sign (φ d))

/-! ### Orbit enumeration and invariance of complexity and swaps under views -/

/-- Sum of weights over two `Nodup` lists linked by a weight-preserving bijection are equal. -/
theorem sum_bijection_eq {L1 L2 : List Nat} (h1 : L1.Nodup) (h2 : L2.Nodup)
    (φ ψ : Nat → Nat) (w1 w2 : Nat → Nat)
    (hφ : ∀ x ∈ L1, φ x ∈ L2) (hψ : ∀ y ∈ L2, ψ y ∈ L1)
    (hφψ : ∀ x ∈ L1, ψ (φ x) = x) (hψφ : ∀ y ∈ L2, φ (ψ y) = y)
    (hw : ∀ x ∈ L1, w2 (φ x) = w1 x) :
    (L1.map w1).sum = (L2.map w2).sum := by
  induction L1 generalizing L2 with
  | nil =>
    cases L2 with
    | nil => rfl
    | cons y _ => exact (List.not_mem_nil (hψ y (List.mem_cons_self ..))).elim
  | cons a rest ih =>
    have ha_nmem : a ∉ rest := (List.nodup_cons.mp h1).1
    have hnd_rest : rest.Nodup := (List.nodup_cons.mp h1).2
    have hφa : φ a ∈ L2 := hφ a (List.mem_cons_self ..)
    let L2' := L2.erase (φ a)
    have hnd2' : L2'.Nodup := h2.erase (φ a)
    have hsum_er : ∀ (M : List Nat) (z : Nat), z ∈ M →
        (M.map w2).sum = w2 z + ((M.erase z).map w2).sum := by
      intro M z hz
      induction M with
      | nil => cases hz
      | cons b bs ihm =>
        by_cases hbz : b = z
        · subst hbz; simp [List.erase_cons_head]
        · have hne : ¬((b == z) = true) := by simp [hbz]
          have hzbs : z ∈ bs := (List.mem_cons.mp hz).resolve_left (Ne.symm hbz)
          rw [List.erase_cons_tail hne, List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, ihm hzbs]
          omega
    rw [List.map_cons, List.sum_cons, hsum_er L2 (φ a) hφa, hw a (List.mem_cons_self ..)]
    have hrest_eq := ih hnd_rest hnd2'
      (fun x hx => by
        have hne : φ x ≠ φ a := fun h => by
          have := congrArg ψ h
          rw [hφψ x (List.mem_cons_of_mem a hx), hφψ a (List.mem_cons_self ..)] at this
          exact ha_nmem (this ▸ hx)
        exact (List.mem_erase_of_ne hne).mpr (hφ x (List.mem_cons_of_mem a hx)))
      (fun y hy => by
        have hy2 : y ∈ L2 := List.mem_of_mem_erase hy
        have hne : y ≠ φ a := fun h => (List.Nodup.not_mem_erase h2) (h ▸ hy)
        have hψy := hψ y hy2
        rcases List.mem_cons.mp hψy with heq | hmem
        · exact (hne (by rw [← hψφ y hy2, heq])).elim
        · exact hmem)
      (fun x hx => hφψ x (List.mem_cons_of_mem a hx))
      (fun y hy => hψφ y (List.mem_of_mem_erase hy))
      (fun x hx => hw x (List.mem_cons_of_mem a hx))
    dsimp [L2'] at hrest_eq
    rw [hrest_eq]

/-- Orbit enumeration of a bijection `f` on `S` produces the exact orbit of `d`
without duplicates when `fuel ≥ S.length`. -/
theorem orbitFrom_exact {S : List Nat} {f g : Nat → Nat}
    (hf : ∀ x ∈ S, f x ∈ S) (hfg : ∀ x ∈ S, g (f x) = x)
    {d : Nat} (hd : d ∈ S) {fuel : Nat} (hfuel : S.length ≤ fuel) :
    (∀ x, x ∈ orbitFrom f fuel d d ↔ SameOrbit f d x) ∧
    (orbitFrom f fuel d d).Nodup := by
  obtain ⟨m0, hm0, hper0⟩ := repeat_periodic hf hfg hd
  obtain ⟨p, ⟨hp_pos, hp_eq⟩, hp_min_raw⟩ :=
    min_nat (P := fun p => 0 < p ∧ Nat.repeat f p d = d) ⟨m0, hm0, hper0⟩
  have hp_min : ∀ j, 0 < j → j < p → Nat.repeat f j d ≠ d := fun j hj1 hj2 h =>
    hp_min_raw j hj2 ⟨hj1, h⟩
  have hp_le : p ≤ S.length := by
    apply Classical.byContradiction
    intro hgt
    let l := (List.range (S.length + 1)).map (fun k => Nat.repeat f k d)
    have hsub : ∀ x ∈ l, x ∈ S := by
      intro x hx; obtain ⟨k, _, rfl⟩ := List.mem_map.mp hx; exact repeat_mem hf hd k
    obtain ⟨i1, i2, hi12, hi2, heqi⟩ := pigeonhole_list hsub (by simp [l])
    have h1lt : i1 < S.length + 1 := by simp [l] at hi2; omega
    have h2lt : i2 < S.length + 1 := by simp [l] at hi2; omega
    have hrep_eq : Nat.repeat f i1 d = Nat.repeat f i2 d := by
      have e1 : l[i1]? = some (Nat.repeat f i1 d) := by simp [l, h1lt]
      have e2 : l[i2]? = some (Nat.repeat f i2 d) := by simp [l, h2lt]
      rw [e1, e2] at heqi; exact Option.some.inj heqi
    have hcancel : ∀ n x y, x ∈ S → y ∈ S → Nat.repeat f n x = Nat.repeat f n y → x = y := by
      intro n
      induction n with
      | zero => intro x y _ _ h; exact h
      | succ n ihn =>
        intro x y hx hy h
        have := congrArg g h
        simp only [Nat.repeat] at this
        rw [hfg _ (repeat_mem hf hx n), hfg _ (repeat_mem hf hy n)] at this
        exact ihn x y hx hy this
    have hper' : Nat.repeat f (i2 - i1) d = d := by
      have hsplit : Nat.repeat f i2 d = Nat.repeat f i1 (Nat.repeat f (i2 - i1) d) := by
        rw [← repeat_add, show i1 + (i2 - i1) = i2 by omega]
      rw [hsplit] at hrep_eq
      exact (hcancel i1 d _ hd (repeat_mem hf hd (i2 - i1)) hrep_eq).symm
    exact hp_min (i2 - i1) (by omega) (by omega) hper'
  have hwalk : ∀ r k fl, r + k = p → 0 < r → r ≤ fl →
      orbitFrom f fl d (Nat.repeat f k d) =
        (List.range r).map (fun j => Nat.repeat f (k + j) d) := by
    intro r
    induction r with
    | zero => intro _ _ _ h; omega
    | succ r ihr =>
      intro k fl hrk _ hfl
      cases fl with
      | zero => omega
      | succ fl' =>
        unfold orbitFrom
        have hstep : f (Nat.repeat f k d) = Nat.repeat f (k + 1) d := rfl
        cases r with
        | zero =>
          have hkp : k + 1 = p := by omega
          rw [hstep, hkp, hp_eq]
          simp [List.range_succ]
        | succ r' =>
          have hne : Nat.repeat f (k + 1) d ≠ d := hp_min (k + 1) (by omega) (by omega)
          have hbf : (f (Nat.repeat f k d) == d) = false := beq_false_of_ne (hstep ▸ hne)
          simp only [hbf, Bool.false_eq_true, ↓reduceIte]
          rw [hstep, ihr (k + 1) fl' (by omega) (by omega) (by omega)]
          have hrange : ∀ n, List.range (n + 1) = 0 :: (List.range n).map (· + 1) := by
            intro n
            induction n with
            | zero => rfl
            | succ n ihn =>
              conv => lhs; rw [List.range_succ, ihn]
              conv => rhs; rw [List.range_succ]
              simp [List.map_append]
          rw [hrange (r' + 1), List.map_cons, List.map_map]
          congr 1
          apply List.map_congr_left
          intro j _
          change Nat.repeat f (k + 1 + j) d = Nat.repeat f (k + (j + 1)) d
          rw [Nat.add_assoc, Nat.add_comm 1 j]
  have hexact : orbitFrom f fuel d d = (List.range p).map (fun j => Nat.repeat f j d) := by
    have h0 := hwalk p 0 fuel (by omega) hp_pos (by omega)
    simpa [Nat.zero_add, Nat.repeat] using h0
  rw [hexact]
  constructor
  · intro x
    simp only [List.mem_map, List.mem_range]
    constructor
    · rintro ⟨j, _, rfl⟩; exact ⟨j, rfl⟩
    · rintro ⟨k, rfl⟩
      refine ⟨k % p, Nat.mod_lt k hp_pos, ?_⟩
      have hmul : ∀ q, Nat.repeat f (q * p) d = d := by
        intro q
        induction q with
        | zero => simp [Nat.repeat]
        | succ q ihq => rw [Nat.succ_mul, Nat.add_comm, repeat_add, ihq, hp_eq]
      have hdiv : k = k % p + (k / p) * p := by
        have := Nat.div_add_mod k p; rw [Nat.mul_comm] at this; omega
      conv => rhs; rw [hdiv, repeat_add, hmul (k / p)]
  · -- Nodup of (List.range p).map (fun j => Nat.repeat f j d)
    have hinj : ∀ i < p, ∀ j < p, Nat.repeat f i d = Nat.repeat f j d → i = j := by
      have hcancel : ∀ n x y, x ∈ S → y ∈ S → Nat.repeat f n x = Nat.repeat f n y → x = y := by
        intro n
        induction n with
        | zero => intro x y _ _ h; exact h
        | succ n ihn =>
          intro x y hx hy h
          have := congrArg g h
          simp only [Nat.repeat] at this
          rw [hfg _ (repeat_mem hf hx n), hfg _ (repeat_mem hf hy n)] at this
          exact ihn x y hx hy this
      intro i hi j hj heq
      by_cases hlt : i < j
      · have hsplit : Nat.repeat f j d = Nat.repeat f i (Nat.repeat f (j - i) d) := by
          rw [← repeat_add, show i + (j - i) = j by omega]
        rw [hsplit] at heq
        have hper' := (hcancel i d _ hd (repeat_mem hf hd (j - i)) heq).symm
        exact (hp_min (j - i) (by omega) (by omega) hper').elim
      · by_cases hgt : j < i
        · have hsplit : Nat.repeat f i d = Nat.repeat f j (Nat.repeat f (i - j) d) := by
            rw [← repeat_add, show j + (i - j) = i by omega]
          rw [hsplit] at heq
          have hper' := hcancel j _ d (repeat_mem hf hd (i - j)) hd heq
          exact (hp_min (i - j) (by omega) (by omega) hper').elim
        · omega
    suffices hnd_r : ∀ k ≤ p, ((List.range k).map (fun j => Nat.repeat f j d)).Nodup from
      hnd_r p (Nat.le_refl p)
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ihk =>
      intro hkp
      rw [List.range_succ, List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨ihk (by omega), List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, ?_⟩
      intro x hx y hy
      rw [List.mem_singleton.mp hy]
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have hjlt : j < k := List.mem_range.mp hj
      intro heq
      have := hinj j (by omega) k (by omega) heq
      omega

theorem inDarts_length (D : Diagram) : D.inDarts.length = 2 * D.n := by
  have hpart : ∀ k, ((List.range (4 * k)).filter (isInBool D.sign)).length = 2 * k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      have h4 : List.range (4 * (k + 1)) = List.range (4 * k) ++ [4 * k, 4 * k + 1, 4 * k + 2, 4 * k + 3] := by
        rw [show 4 * (k + 1) = 4 * k + 4 by omega]
        simp [List.range_succ, List.append_assoc]
      rw [h4, List.filter_append, List.length_append, ih]
      have h0 : (4 * k) / 4 = k := by omega
      have h1 : (4 * k + 1) / 4 = k := by omega
      have h2 : (4 * k + 2) / 4 = k := by omega
      have h3 : (4 * k + 3) / 4 = k := by omega
      have m0 : (4 * k) % 4 = 0 := by omega
      have m1 : (4 * k + 1) % 4 = 1 := by omega
      have m2 : (4 * k + 2) % 4 = 2 := by omega
      have m3 : (4 * k + 3) % 4 = 3 := by omega
      have hfl : ([4 * k, 4 * k + 1, 4 * k + 2, 4 * k + 3].filter (isInBool D.sign)).length = 2 := by
        unfold isInBool overIn
        cases hs : D.sign k <;> simp [List.filter, h0, h1, h2, h3, m0, m1, m2, m3, hs]
      rw [hfl]; omega
  exact hpart D.n

theorem orbitList_exact (D : Diagram) {d : Nat} (hd : d ∈ D.inDarts) :
    (∀ x, x ∈ D.orbitList d ↔ SameOrbit D.seifertNext d x) ∧
    (D.orbitList d).Nodup := by
  apply orbitFrom_exact (fun x hx => D.seifertNext_mem hx) (fun x hx => D.seifertPrev_next hx) hd
  rw [D.inDarts_length]; exact Nat.le_refl _

theorem foldl_min_spec (l : List Nat) (init : Nat) :
    (l.foldl min init ≤ init ∧ ∀ x ∈ l, l.foldl min init ≤ x) ∧
    (l.foldl min init = init ∨ l.foldl min init ∈ l) := by
  induction l generalizing init with
  | nil => simp
  | cons a rest ih =>
    simp only [List.foldl_cons]
    obtain ⟨⟨hle, hall⟩, hor⟩ := ih (min init a)
    refine ⟨⟨by omega, fun x hx => ?_⟩, ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · omega
      · exact hall x hx
    · rcases hor with h | h
      · by_cases hia : init ≤ a
        · left; omega
        · right; rw [h, Nat.min_eq_right (by omega)]; exact List.mem_cons_self ..
      · right; exact List.mem_cons_of_mem a h

theorem orbitMin_spec (D : Diagram) {d : Nat} (hd : d ∈ D.inDarts) :
    SameOrbit D.seifertNext d (D.orbitMin d) ∧
    ∀ x, SameOrbit D.seifertNext d x → D.orbitMin d ≤ x := by
  have ⟨hmem, _⟩ := D.orbitList_exact hd
  obtain ⟨⟨hle, hall⟩, hor⟩ := foldl_min_spec (D.orbitList d) d
  refine ⟨?_, fun x hx => hall x ((hmem x).mpr hx)⟩
  rcases hor with h | h
  · unfold orbitMin; rw [h]; exact sameOrbit_refl _ d
  · exact (hmem _).mp h

theorem orbitMin_eq_of_sameOrbit (D : Diagram) {d1 d2 : Nat}
    (h1 : d1 ∈ D.inDarts) (h2 : d2 ∈ D.inDarts) (h : SameOrbit D.seifertNext d1 d2) :
    D.orbitMin d1 = D.orbitMin d2 := by
  have hsym := sameOrbit_symm (fun x hx => D.seifertNext_mem hx) (fun x hx => D.seifertPrev_next hx) h1 h
  have s1 := D.orbitMin_spec h1
  have s2 := D.orbitMin_spec h2
  have hle : D.orbitMin d1 ≤ D.orbitMin d2 := s1.2 _ (sameOrbit_trans h s2.1)
  have hge : D.orbitMin d2 ≤ D.orbitMin d1 := s2.2 _ (sameOrbit_trans hsym s1.1)
  omega

theorem circleTrans_eq_of_sameOrbit (D : Diagram) {d1 d2 : Nat}
    (h1 : d1 ∈ D.inDarts) (h2 : d2 ∈ D.inDarts) (h : SameOrbit D.seifertNext d1 d2) :
    D.circleTrans d1 = D.circleTrans d2 := by
  have hsym := sameOrbit_symm (fun x hx => D.seifertNext_mem hx) (fun x hx => D.seifertPrev_next hx) h1 h
  have ⟨hm1, hnd1⟩ := D.orbitList_exact h1
  have ⟨hm2, hnd2⟩ := D.orbitList_exact h2
  have hsum := sum_bijection_eq (hnd1.filter D.isTrans) (hnd2.filter D.isTrans)
    id id (fun _ => 1) (fun _ => 1)
    (fun x hx => by
      simp only [List.mem_filter] at hx ⊢
      exact ⟨(hm2 x).mpr (sameOrbit_trans hsym ((hm1 x).mp hx.1)), hx.2⟩)
    (fun y hy => by
      simp only [List.mem_filter] at hy ⊢
      exact ⟨(hm1 y).mpr (sameOrbit_trans h ((hm2 y).mp hy.1)), hy.2⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  have sum_ones : ∀ L : List Nat, (L.map (fun _ => 1)).sum = L.length := by
    intro L; induction L with | nil => rfl | cons _ t iht => simp [iht]; omega
  simpa [circleTrans, sum_ones] using hsum

/-- Complexity is invariant under any bijection of incoming darts conjugating `seifertNext`
and preserving `isTrans`. -/
theorem cpx_eq_of_conj (D1 D2 : Diagram) (φ ψ : Nat → Nat)
    (hφ : ∀ d ∈ D1.inDarts, φ d ∈ D2.inDarts)
    (hψ : ∀ d ∈ D2.inDarts, ψ d ∈ D1.inDarts)
    (hφψ : ∀ d ∈ D1.inDarts, ψ (φ d) = d)
    (hψφ : ∀ d ∈ D2.inDarts, φ (ψ d) = d)
    (hnext : ∀ d ∈ D1.inDarts, φ (D1.seifertNext d) = D2.seifertNext (φ d))
    (htrans : ∀ d ∈ D1.inDarts, D2.isTrans (φ d) = D1.isTrans d) :
    D1.cpx = D2.cpx := by
  have hrep : ∀ k d, d ∈ D1.inDarts → φ (Nat.repeat D1.seifertNext k d) = Nat.repeat D2.seifertNext k (φ d) := by
    intro k
    induction k with
    | zero => intro d _; rfl
    | succ k ihk =>
      intro d hd
      show φ (D1.seifertNext (Nat.repeat D1.seifertNext k d)) = D2.seifertNext (Nat.repeat D2.seifertNext k (φ d))
      rw [hnext _ (repeat_mem (fun x hx => D1.seifertNext_mem hx) hd k), ihk d hd]
  have horb_iff : ∀ a ∈ D1.inDarts, ∀ b ∈ D1.inDarts,
      SameOrbit D2.seifertNext (φ a) (φ b) ↔ SameOrbit D1.seifertNext a b := by
    intro a ha b hb
    constructor
    · rintro ⟨k, hk⟩
      refine ⟨k, ?_⟩
      have := congrArg ψ ((hrep k a ha).trans hk)
      rwa [hφψ _ (repeat_mem (fun x hx => D1.seifertNext_mem hx) ha k), hφψ b hb] at this
    · rintro ⟨k, rfl⟩; exact ⟨k, (hrep k a ha).symm⟩
  have hct : ∀ d ∈ D1.inDarts, D2.circleTrans (φ d) = D1.circleTrans d := by
    intro d hd
    have ⟨hm1, hnd1⟩ := D1.orbitList_exact hd
    have ⟨hm2, hnd2⟩ := D2.orbitList_exact (hφ d hd)
    have hsum := sum_bijection_eq (hnd1.filter D1.isTrans) (hnd2.filter D2.isTrans)
      φ ψ (fun _ => 1) (fun _ => 1)
      (fun x hx => by
        simp only [List.mem_filter] at hx ⊢
        have hx1 : x ∈ D1.inDarts := by
          obtain ⟨k, rfl⟩ := (hm1 x).mp hx.1
          exact repeat_mem (fun u hu => D1.seifertNext_mem hu) hd k
        exact ⟨(hm2 (φ x)).mpr ((horb_iff d hd x hx1).mpr ((hm1 x).mp hx.1)), (htrans x hx1).trans hx.2⟩)
      (fun y hy => by
        simp only [List.mem_filter] at hy ⊢
        have hy2 : y ∈ D2.inDarts := by
          obtain ⟨k, rfl⟩ := (hm2 y).mp hy.1
          exact repeat_mem (fun u hu => D2.seifertNext_mem hu) (hφ d hd) k
        have hψy := hψ y hy2
        have horb1 : SameOrbit D1.seifertNext d (ψ y) :=
          (horb_iff d hd (ψ y) hψy).mp (by rw [hψφ y hy2]; exact (hm2 y).mp hy.1)
        have htr1 : D1.isTrans (ψ y) = true := by
          rw [← htrans (ψ y) hψy, hψφ y hy2]; exact hy.2
        exact ⟨(hm1 (ψ y)).mpr horb1, htr1⟩)
      (fun x hx => by
        have hx1 : x ∈ D1.inDarts := by
          obtain ⟨k, rfl⟩ := (hm1 x).mp (List.mem_filter.mp hx).1
          exact repeat_mem (fun u hu => D1.seifertNext_mem hu) hd k
        exact hφψ x hx1)
      (fun y hy => by
        have hy2 : y ∈ D2.inDarts := by
          obtain ⟨k, rfl⟩ := (hm2 y).mp (List.mem_filter.mp hy).1
          exact repeat_mem (fun u hu => D2.seifertNext_mem hu) (hφ d hd) k
        exact hψφ y hy2)
      (fun _ _ => rfl)
    have sum_ones : ∀ L : List Nat, (L.map (fun _ => 1)).sum = L.length := by
      intro L; induction L with | nil => rfl | cons _ t iht => simp [iht]; omega
    simpa [circleTrans, sum_ones] using hsum.symm
  -- Bijection on canonical orbit representatives
  let R1 := D1.inDarts.filter fun d => d == D1.orbitMin d
  let R2 := D2.inDarts.filter fun d => d == D2.orbitMin d
  have hnd1 : R1.Nodup := (List.nodup_range.filter _).filter _
  have hnd2 : R2.Nodup := (List.nodup_range.filter _).filter _
  let Φ : Nat → Nat := fun d => D2.orbitMin (φ d)
  let Ψ : Nat → Nat := fun e => D1.orbitMin (ψ e)
  have hmin_mem1 : ∀ d ∈ D1.inDarts, D1.orbitMin d ∈ D1.inDarts := by
    intro d hd; obtain ⟨k, hk⟩ := (D1.orbitMin_spec hd).1
    rw [← hk]; exact repeat_mem (fun u hu => D1.seifertNext_mem hu) hd k
  have hmin_mem2 : ∀ e ∈ D2.inDarts, D2.orbitMin e ∈ D2.inDarts := by
    intro e he; obtain ⟨k, hk⟩ := (D2.orbitMin_spec he).1
    rw [← hk]; exact repeat_mem (fun u hu => D2.seifertNext_mem hu) he k
  have hmin_id1 : ∀ d ∈ D1.inDarts, D1.orbitMin (D1.orbitMin d) = D1.orbitMin d := fun d hd =>
    (D1.orbitMin_eq_of_sameOrbit hd (hmin_mem1 d hd) (D1.orbitMin_spec hd).1).symm
  have hmin_id2 : ∀ e ∈ D2.inDarts, D2.orbitMin (D2.orbitMin e) = D2.orbitMin e := fun e he =>
    (D2.orbitMin_eq_of_sameOrbit he (hmin_mem2 e he) (D2.orbitMin_spec he).1).symm
  exact sum_bijection_eq hnd1 hnd2 Φ Ψ
    (fun d => D1.circleTrans d / 2 - 1) (fun e => D2.circleTrans e / 2 - 1)
    (fun d hd => by
      have hd1 := (List.mem_filter.mp hd).1
      have hφd := hφ d hd1
      exact List.mem_filter.mpr ⟨hmin_mem2 (φ d) hφd, beq_iff_eq.mpr (hmin_id2 (φ d) hφd).symm⟩)
    (fun e he => by
      have he2 := (List.mem_filter.mp he).1
      have hψe := hψ e he2
      exact List.mem_filter.mpr ⟨hmin_mem1 (ψ e) hψe, beq_iff_eq.mpr (hmin_id1 (ψ e) hψe).symm⟩)
    (fun d hd => by
      have ⟨hd1, hmin⟩ := List.mem_filter.mp hd
      have hd_eq : d = D1.orbitMin d := beq_iff_eq.mp hmin
      have hφd := hφ d hd1
      have horb2 : SameOrbit D2.seifertNext (φ d) (D2.orbitMin (φ d)) := (D2.orbitMin_spec hφd).1
      have hψm := hψ _ (hmin_mem2 (φ d) hφd)
      have horb1 : SameOrbit D1.seifertNext d (ψ (D2.orbitMin (φ d))) :=
        (horb_iff d hd1 _ hψm).mp (by rw [hψφ _ (hmin_mem2 (φ d) hφd)]; exact horb2)
      show D1.orbitMin (ψ (D2.orbitMin (φ d))) = d
      rw [← D1.orbitMin_eq_of_sameOrbit hd1 hψm horb1, ← hd_eq])
    (fun e he => by
      have ⟨he2, hmin⟩ := List.mem_filter.mp he
      have he_eq : e = D2.orbitMin e := beq_iff_eq.mp hmin
      have hψe := hψ e he2
      have horb1 : SameOrbit D1.seifertNext (ψ e) (D1.orbitMin (ψ e)) := (D1.orbitMin_spec hψe).1
      have hφm := hφ _ (hmin_mem1 (ψ e) hψe)
      have horb2 : SameOrbit D2.seifertNext e (φ (D1.orbitMin (ψ e))) := by
        have h' := (horb_iff _ hψe _ (hmin_mem1 (ψ e) hψe)).mpr horb1
        rwa [hψφ e he2] at h'
      show D2.orbitMin (φ (D1.orbitMin (ψ e))) = e
      rw [← D2.orbitMin_eq_of_sameOrbit he2 hφm horb2, ← he_eq])
    (fun d hd => by
      have hd1 := (List.mem_filter.mp hd).1
      have hφd := hφ d hd1
      show D2.circleTrans (D2.orbitMin (φ d)) / 2 - 1 = D1.circleTrans d / 2 - 1
      rw [← D2.circleTrans_eq_of_sameOrbit hφd (hmin_mem2 (φ d) hφd) (D2.orbitMin_spec hφd).1,
          hct d hd1])

theorem IsIso.refl (D : Diagram) : D.IsIso D :=
  ⟨rfl, id, id, fun _ h => h, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl,
   fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem IsIso.symm {D1 D2 : Diagram} (h : D1.IsIso D2) : D2.IsIso D1 := by
  obtain ⟨hn, φ, ψ, hφ, hψ, hφψ, hψφ, hmate, hrot, hmod, hin⟩ := h
  refine ⟨hn.symm, ψ, φ, hψ, hφ, hψφ, hφψ, ?_, ?_, ?_, ?_⟩
  · intro d hd
    have := congrArg ψ (hmate (ψ d) (hψ d hd))
    rw [hψφ d hd, hφψ _ (D1.mate_lt _ (hψ d hd))] at this
    exact this.symm
  · intro d hd
    have := congrArg ψ (hrot (ψ d) (hψ d hd))
    rw [hψφ d hd, hφψ _ (turn_lt (hψ d hd))] at this
    exact this.symm
  · intro d hd
    have := hmod (ψ d) (hψ d hd)
    rw [hψφ d hd] at this; exact this.symm
  · intro d hd
    have := hin (ψ d) (hψ d hd)
    rw [hψφ d hd] at this; exact this.symm

theorem IsIso.trans {D1 D2 D3 : Diagram} (h1 : D1.IsIso D2) (h2 : D2.IsIso D3) : D1.IsIso D3 := by
  obtain ⟨hn1, φ1, ψ1, hφ1, hψ1, hφψ1, hψφ1, hm1, hr1, hd1, hi1⟩ := h1
  obtain ⟨hn2, φ2, ψ2, hφ2, hψ2, hφψ2, hψφ2, hm2, hr2, hd2, hi2⟩ := h2
  refine ⟨hn1.trans hn2, fun x => φ2 (φ1 x), fun y => ψ1 (ψ2 y),
    fun d hd => hφ2 _ (hφ1 d hd),
    fun d hd => hψ1 _ (hψ2 d hd),
    fun d hd => by dsimp; rw [hφψ2 _ (hφ1 d hd), hφψ1 d hd],
    fun d hd => by dsimp; rw [hψφ1 _ (hψ2 d hd), hψφ2 d hd],
    fun d hd => by dsimp; rw [hm1 d hd, hm2 _ (hφ1 d hd)],
    fun d hd => by dsimp; rw [hr1 d hd, hr2 _ (hφ1 d hd)],
    fun d hd => (hd1 d hd).trans (hd2 _ (hφ1 d hd)),
    fun d hd => (hi1 d hd).trans (hi2 _ (hφ1 d hd))⟩

/-- An isomorphism maps `4*v + r` to `4*w + r` with the exact same local index `r` and crossing sign. -/
theorem IsIso.local_eq {D1 D2 : Diagram} {φ : Nat → Nat}
    (hrot : ∀ d < 4 * D1.n, φ (turn d 1) = turn (φ d) 1)
    (hmod : ∀ d < 4 * D1.n, d % 2 = (φ d) % 2)
    (hin : ∀ d < 4 * D1.n, isInBool D1.sign d = isInBool D2.sign (φ d))
    {d : Nat} (hd : d < 4 * D1.n) :
    φ d % 4 = d % 4 ∧ D2.sign (φ d / 4) = D1.sign (d / 4) := by
  have hv : d / 4 < D1.n := by omega
  have h0_lt : 4 * (d / 4) < 4 * D1.n := by omega
  have h1_lt : 4 * (d / 4) + 1 < 4 * D1.n := by omega
  have h2_lt : 4 * (d / 4) + 2 < 4 * D1.n := by omega
  have h3_lt : 4 * (d / 4) + 3 < 4 * D1.n := by omega
  have hφ0_even : φ (4 * (d / 4)) % 2 = 0 := by
    have := hmod (4 * (d / 4)) h0_lt; omega
  have hφ0_in : isInBool D2.sign (φ (4 * (d / 4))) = true := by
    rw [← hin (4 * (d / 4)) h0_lt]; simp [isInBool]
  have hφ0_mod4 : φ (4 * (d / 4)) % 4 = 0 := by
    unfold isInBool overIn at hφ0_in
    have hcases0 : φ (4 * (d / 4)) % 4 = 0 ∨ φ (4 * (d / 4)) % 4 = 2 := by omega
    cases hs : D2.sign (φ (4 * (d / 4)) / 4) <;> rcases hcases0 with h | h <;> simp [hs, h] at hφ0_in ⊢
  have hstep1 : φ (4 * (d / 4) + 1) = turn (φ (4 * (d / 4))) 1 := by
    have := hrot (4 * (d / 4)) h0_lt
    rwa [show turn (4 * (d / 4)) 1 = 4 * (d / 4) + 1 by unfold turn; omega] at this
  have hstep2 : φ (4 * (d / 4) + 2) = turn (φ (4 * (d / 4))) 2 := by
    have := hrot (4 * (d / 4) + 1) h1_lt
    rw [show turn (4 * (d / 4) + 1) 1 = 4 * (d / 4) + 2 by unfold turn; omega, hstep1, turn_add] at this
    exact this
  have hstep3 : φ (4 * (d / 4) + 3) = turn (φ (4 * (d / 4))) 3 := by
    have := hrot (4 * (d / 4) + 2) h2_lt
    rw [show turn (4 * (d / 4) + 2) 1 = 4 * (d / 4) + 3 by unfold turn; omega, hstep2, turn_add] at this
    exact this
  have hsign : D2.sign (φ (4 * (d / 4)) / 4) = D1.sign (d / 4) := by
    have h3in := hin (4 * (d / 4) + 3) h3_lt
    rw [hstep3] at h3in
    have hdiv1 : (4 * (d / 4) + 3) / 4 = d / 4 := by omega
    have hmod1 : (4 * (d / 4) + 3) % 4 = 3 := by omega
    have hdiv2 : turn (φ (4 * (d / 4))) 3 / 4 = φ (4 * (d / 4)) / 4 := turn_div
    have hmod2 : turn (φ (4 * (d / 4))) 3 % 4 = 3 := by unfold turn; omega
    unfold isInBool overIn at h3in
    rw [hdiv1, hmod1, hdiv2, hmod2] at h3in
    cases hs1 : D1.sign (d / 4) <;> cases hs2 : D2.sign (φ (4 * (d / 4)) / 4) <;>
      simp [hs1, hs2] at h3in ⊢
  have hcases : d = 4 * (d / 4) ∨ d = 4 * (d / 4) + 1 ∨ d = 4 * (d / 4) + 2 ∨ d = 4 * (d / 4) + 3 := by omega
  rcases hcases with heq | heq | heq | heq
  · have hdiv : d / 4 = (4 * (d / 4)) / 4 := by omega
    conv => lhs; rw [heq]
    refine ⟨by omega, ?_⟩
    conv => lhs; rw [heq]
    exact hsign
  · have h1 : φ d = turn (φ (4 * (d / 4))) 1 := by
      conv => lhs; rw [heq]
      exact hstep1
    rw [h1, turn_div]
    exact ⟨by unfold turn; omega, hsign⟩
  · have h2 : φ d = turn (φ (4 * (d / 4))) 2 := by
      conv => lhs; rw [heq]
      exact hstep2
    rw [h2, turn_div]
    exact ⟨by unfold turn; omega, hsign⟩
  · have h3 : φ d = turn (φ (4 * (d / 4))) 3 := by
      conv => lhs; rw [heq]
      exact hstep3
    rw [h3, turn_div]
    exact ⟨by unfold turn; omega, hsign⟩

theorem IsIso.cpx_eq {D1 D2 : Diagram} (h : D1.IsIso D2) : D1.cpx = D2.cpx := by
  obtain ⟨hn, φ, ψ, hφ, hψ, hφψ, hψφ, hmate, hrot, hmod, hin⟩ := h
  have hloc := fun {d} (hd : d < 4 * D1.n) => IsIso.local_eq hrot hmod hin hd
  have hsm : ∀ d < 4 * D1.n, φ (smoothOut D1.sign d) = smoothOut D2.sign (φ d) := by
    intro d hd
    have h1 := hloc hd
    have h2 := hloc (smoothOut_lt D1.sign hd)
    -- Both smoothOut D1.sign d and d are on the same vertex d/4
    have hsame_v : φ (smoothOut D1.sign d) / 4 = φ d / 4 := by
      have h0 : 4 * (d / 4) < 4 * D1.n := by omega
      have step_div : ∀ r < 4, φ (4 * (d / 4) + r) / 4 = φ (4 * (d / 4)) / 4 := by
        intro r hr
        have hstep1 : φ (4 * (d / 4) + 1) = turn (φ (4 * (d / 4))) 1 := by
          have := hrot (4 * (d / 4)) h0
          rwa [show turn (4 * (d / 4)) 1 = 4 * (d / 4) + 1 by unfold turn; omega] at this
        have hstep2 : φ (4 * (d / 4) + 2) = turn (φ (4 * (d / 4))) 2 := by
          have := hrot (4 * (d / 4) + 1) (by omega)
          rw [show turn (4 * (d / 4) + 1) 1 = 4 * (d / 4) + 2 by unfold turn; omega, hstep1, turn_add] at this
          exact this
        have hstep3 : φ (4 * (d / 4) + 3) = turn (φ (4 * (d / 4))) 3 := by
          have := hrot (4 * (d / 4) + 2) (by omega)
          rw [show turn (4 * (d / 4) + 2) 1 = 4 * (d / 4) + 3 by unfold turn; omega, hstep2, turn_add] at this
          exact this
        have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · rfl
        · rw [hstep1, turn_div]
        · rw [hstep2, turn_div]
        · rw [hstep3, turn_div]
      have hsm_d : smoothOut D1.sign d = 4 * (d / 4) + smoothOut D1.sign d % 4 := by
        have := smoothOut_div D1.sign d; omega
      have hd_eq : d = 4 * (d / 4) + d % 4 := by omega
      rw [hsm_d, step_div _ (by omega)]
      conv => rhs; rw [hd_eq]
      rw [step_div _ (by omega)]
    have hsm_mod : smoothOut D2.sign (φ d) % 4 = smoothOut D1.sign d % 4 := by
      unfold smoothOut overOut
      rw [h1.1, h1.2]
      split <;> (try split) <;> omega
    have hsm_div2 : smoothOut D2.sign (φ d) / 4 = φ d / 4 := smoothOut_div D2.sign (φ d)
    omega
  apply cpx_eq_of_conj D1 D2 φ ψ
  · intro d hd; rw [mem_inDarts_iff] at hd ⊢; exact ⟨hφ d hd.1, (hin d hd.1).symm.trans hd.2⟩
  · intro d hd; rw [mem_inDarts_iff] at hd ⊢
    have hlt := hψ d hd.1
    refine ⟨hlt, ?_⟩
    have := hin (ψ d) hlt; rw [hψφ d hd.1] at this; exact this.trans hd.2
  · intro d hd; exact hφψ d (mem_inDarts_iff D1 |>.mp hd).1
  · intro d hd; exact hψφ d (mem_inDarts_iff D2 |>.mp hd).1
  · intro d hd
    have hlt := (mem_inDarts_iff D1 |>.mp hd).1
    show φ (D1.mate (smoothOut D1.sign d)) = D2.mate (smoothOut D2.sign (φ d))
    rw [hmate _ (smoothOut_lt D1.sign hlt), hsm d hlt]
  · intro d hd
    have hd1 := (mem_inDarts_iff D1 |>.mp hd).1
    have hn1 := (mem_inDarts_iff D1 |>.mp (D1.seifertNext_mem hd)).1
    have h1 := hloc hd1
    have h2 := hloc hn1
    have hnx : D2.seifertNext (φ d) = φ (D1.seifertNext d) := by
      show D2.mate (smoothOut D2.sign (φ d)) = φ (D1.mate (smoothOut D1.sign d))
      rw [hmate _ (smoothOut_lt D1.sign hd1), hsm d hd1]
    show (side D2.sign (φ d) != side D2.sign (D2.seifertNext (φ d))) =
         (side D1.sign d != side D1.sign (D1.seifertNext d))
    rw [hnx]
    unfold side
    rw [h1.1, h1.2, h2.1, h2.2]

theorem turnover_cpx (D : Diagram) : D.turnover.cpx = D.cpx := by
  symm
  apply cpx_eq_of_conj D D.turnover (flipDart D.sign) (flipDart D.sign)
  · intro d hd; rw [mem_inDarts_iff] at hd ⊢
    exact ⟨flipDart_lt D.sign hd.1, (flipDart_isIn D.sign d).trans hd.2⟩
  · intro d hd; rw [mem_inDarts_iff] at hd ⊢
    exact ⟨flipDart_lt D.sign hd.1, (flipDart_isIn D.sign d).trans hd.2⟩
  · intro d _; exact flipDart_inv D.sign d
  · intro d _; exact flipDart_inv D.sign d
  · intro d hd
    have hd_in := (mem_inDarts_iff D |>.mp hd).2
    show flipDart D.sign (D.mate (smoothOut D.sign d)) =
         flipDart D.sign (D.mate (flipDart D.sign (smoothOut D.sign (flipDart D.sign d))))
    rw [flipDart_smoothOut D.sign hd_in, flipDart_inv]
  · intro d hd
    have hd_in := (mem_inDarts_iff D |>.mp hd).2
    have hnx_in := (mem_inDarts_iff D |>.mp (D.seifertNext_mem hd)).2
    have hnx : D.turnover.seifertNext (flipDart D.sign d) = flipDart D.sign (D.seifertNext d) := by
      show flipDart D.sign (D.mate (flipDart D.sign (smoothOut D.sign (flipDart D.sign d)))) =
           flipDart D.sign (D.mate (smoothOut D.sign d))
      rw [flipDart_smoothOut D.sign hd_in, flipDart_inv]
    show (side D.sign (flipDart D.sign d) != side D.sign (D.turnover.seifertNext (flipDart D.sign d))) =
         (side D.sign d != side D.sign (D.seifertNext d))
    rw [hnx, flipDart_side D.sign hd_in, flipDart_side D.sign hnx_in]
    cases side D.sign d <;> cases side D.sign (D.seifertNext d) <;> rfl

theorem IsIso.turnover {D1 D2 : Diagram} (h : D1.IsIso D2) : D1.turnover.IsIso D2.turnover := by
  obtain ⟨hn, φ, ψ, hφ, hψ, hφψ, hψφ, hmate, hrot, hmod, hin⟩ := h
  have hloc1 := fun {d} (hd : d < 4 * D1.n) => IsIso.local_eq hrot hmod hin hd
  have hflip_comm : ∀ d < 4 * D1.n, φ (flipDart D1.sign d) = flipDart D2.sign (φ d) := by
    intro d hd
    have h1 := hloc1 hd
    have h2 := hloc1 (flipDart_lt D1.sign hd)
    have hsame_v : φ (flipDart D1.sign d) / 4 = φ d / 4 := by
      have h0 : 4 * (d / 4) < 4 * D1.n := by omega
      have step_div : ∀ r < 4, φ (4 * (d / 4) + r) / 4 = φ (4 * (d / 4)) / 4 := by
        intro r hr
        have hstep1 : φ (4 * (d / 4) + 1) = turn (φ (4 * (d / 4))) 1 := by
          have := hrot (4 * (d / 4)) h0
          rwa [show turn (4 * (d / 4)) 1 = 4 * (d / 4) + 1 by unfold turn; omega] at this
        have hstep2 : φ (4 * (d / 4) + 2) = turn (φ (4 * (d / 4))) 2 := by
          have := hrot (4 * (d / 4) + 1) (by omega)
          rw [show turn (4 * (d / 4) + 1) 1 = 4 * (d / 4) + 2 by unfold turn; omega, hstep1, turn_add] at this
          exact this
        have hstep3 : φ (4 * (d / 4) + 3) = turn (φ (4 * (d / 4))) 3 := by
          have := hrot (4 * (d / 4) + 2) (by omega)
          rw [show turn (4 * (d / 4) + 2) 1 = 4 * (d / 4) + 3 by unfold turn; omega, hstep2, turn_add] at this
          exact this
        have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 := by omega
        rcases this with rfl | rfl | rfl | rfl
        · rfl
        · rw [hstep1, turn_div]
        · rw [hstep2, turn_div]
        · rw [hstep3, turn_div]
      have hf_eq : flipDart D1.sign d = 4 * (d / 4) + flipDart D1.sign d % 4 := by
        have := flipDart_div D1.sign d; omega
      have hd_eq : d = 4 * (d / 4) + d % 4 := by omega
      rw [hf_eq, step_div _ (by omega)]
      conv => rhs; rw [hd_eq]
      rw [step_div _ (by omega)]
    have hmod_eq : flipDart D2.sign (φ d) % 4 = flipDart D1.sign d % 4 := by
      unfold flipDart; rw [h1.1, h1.2]; split <;> omega
    have hdiv2 : flipDart D2.sign (φ d) / 4 = φ d / 4 := flipDart_div D2.sign (φ d)
    omega
  refine ⟨hn, φ, ψ, hφ, hψ, hφψ, hψφ, ?_, hrot, hmod, hin⟩
  intro d hd
  show φ (flipDart D1.sign (D1.mate (flipDart D1.sign d))) =
       flipDart D2.sign (D2.mate (flipDart D2.sign (φ d)))
  rw [hflip_comm _ (D1.mate_lt _ (flipDart_lt D1.sign hd)),
      hmate _ (flipDart_lt D1.sign hd), hflip_comm d hd]

theorem turnover_turnover_iso (D : Diagram) : D.turnover.turnover.IsIso D := by
  refine ⟨rfl, id, id, fun _ h => h, fun _ h => h, fun _ _ => rfl, fun _ _ => rfl, ?_,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  intro d _
  show flipDart D.sign (flipDart D.sign (D.mate (flipDart D.sign (flipDart D.sign d)))) = D.mate d
  rw [flipDart_inv, flipDart_inv]

theorem IsView.refl (D : Diagram) : D.IsView D := .inl (IsIso.refl D)

theorem IsView.symm {D1 D2 : Diagram} (h : D1.IsView D2) : D2.IsView D1 := by
  rcases h with h | h
  · exact .inl h.symm
  · exact .inr (h.symm.turnover.trans (turnover_turnover_iso D1))

theorem IsView.trans {D1 D2 D3 : Diagram} (h1 : D1.IsView D2) (h2 : D2.IsView D3) : D1.IsView D3 := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact .inl (h1.trans h2)
  · exact .inr (h1.turnover.trans h2)
  · exact .inr (h1.trans h2)
  · exact .inl ((turnover_turnover_iso D1).symm.trans (h1.turnover.trans h2))

theorem IsView.cpx_eq {D1 D2 : Diagram} (h : D1.IsView D2) : D1.cpx = D2.cpx := by
  rcases h with h | h
  · exact h.cpx_eq
  · rw [← D1.turnover_cpx]; exact h.cpx_eq

theorem IsIso.fig11Swap_transport {D1 D2 D1' : Diagram}
    (hiso : D1.IsIso D2) (hsw : D1.Fig11Swap D1') :
    ∃ D2', D2.Fig11Swap D2' ∧ D1'.IsIso D2' := by
  obtain ⟨hn, φ, ψ, hφ, hψ, hφψ, hψφ, hmate, hrot, hmod, hin⟩ := hiso
  obtain ⟨hn', hsign', d1, d_a, e1, e_b, s, k1, k2, hd1, htr, hprev, hk1, hall1, he1, hk2, hall2, hq, hmate'⟩ := hsw
  have hloc := fun {d} (hd : d < 4 * D1.n) => IsIso.local_eq hrot hmod hin hd
  -- Build D2' by pushing D1' forward through φ / ψ
  let m2' : Nat → Nat := fun d => φ (D1'.mate (ψ d))
  have hm2'_lt : ∀ d < 4 * D2.n, m2' d < 4 * D2.n := fun d hd => by
    have hlt := hψ d hd; rw [← hn'] at hlt
    exact hφ _ (hn' ▸ D1'.mate_lt _ hlt)
  have hm2'_inv : ∀ d < 4 * D2.n, m2' (m2' d) = d := fun d hd => by
    have hlt := hψ d hd; rw [← hn'] at hlt
    simp only [m2']
    rw [hφψ _ (hn' ▸ D1'.mate_lt _ hlt), D1'.mate_inv _ hlt, hψφ d hd]
  have hm2'_ne : ∀ d < 4 * D2.n, m2' d ≠ d := fun d hd heq => by
    have hlt := hψ d hd; rw [← hn'] at hlt
    have := congrArg ψ heq
    rw [hφψ _ (hn' ▸ D1'.mate_lt _ hlt)] at this
    exact D1'.mate_ne _ hlt this
  have hsign_eq : ∀ d < 4 * D1.n, isInBool D1'.sign d = isInBool D1.sign d := fun d hd => by
    unfold isInBool overIn; rw [hsign' (d / 4) (by omega)]
  have hsign_out : ∀ d < 4 * D1.n, isOutBool D1'.sign d = isOutBool D1.sign d := fun d hd => by
    unfold isOutBool overOut; rw [hsign' (d / 4) (by omega)]
  have hm2'_alt : ∀ d < 4 * D2.n,
      (isOutBool D2.sign d = true ↔ isInBool D2.sign (m2' d) = true) ∧ d % 2 ≠ (m2' d) % 2 := by
    intro d hd
    have hψd := hψ d hd
    have hψd' : ψ d < 4 * D1'.n := hn'.symm ▸ hψd
    have halt := D1'.mate_alt (ψ d) hψd'
    have hm1lt : D1'.mate (ψ d) < 4 * D1.n := hn' ▸ D1'.mate_lt (ψ d) hψd'
    constructor
    · have ho1 : isOutBool D2.sign d = isOutBool D1'.sign (ψ d) := by
        have h1 := isIn_iff_not_isOut D2.sign d
        have h2 := isIn_iff_not_isOut D1'.sign (ψ d)
        have hi := hin (ψ d) hψd
        rw [hψφ d hd] at hi
        rw [hsign_eq (ψ d) hψd] at h2
        cases ho : isOutBool D2.sign d <;> cases ho' : isOutBool D1'.sign (ψ d) <;> simp_all
      have hi2 : isInBool D2.sign (m2' d) = isInBool D1'.sign (D1'.mate (ψ d)) := by
        show isInBool D2.sign (φ (D1'.mate (ψ d))) = _
        rw [← hin _ hm1lt, hsign_eq _ hm1lt]
      rw [ho1, hi2]; exact halt.1
    · have h1 := hmod (ψ d) hψd; rw [hψφ d hd] at h1
      have h2 := hmod (D1'.mate (ψ d)) hm1lt
      show d % 2 ≠ φ (D1'.mate (ψ d)) % 2
      have := halt.2; omega
  have hφ_div : ∀ d < 4 * D1.n, φ d / 4 = φ (4 * (d / 4)) / 4 := by
    intro d hd
    have h0 : 4 * (d / 4) < 4 * D1.n := by omega
    have hstep1 : φ (4 * (d / 4) + 1) = turn (φ (4 * (d / 4))) 1 := by
      have := hrot (4 * (d / 4)) h0
      rwa [show turn (4 * (d / 4)) 1 = 4 * (d / 4) + 1 by unfold turn; omega] at this
    have hstep2 : φ (4 * (d / 4) + 2) = turn (φ (4 * (d / 4))) 2 := by
      have := hrot (4 * (d / 4) + 1) (by omega)
      rw [show turn (4 * (d / 4) + 1) 1 = 4 * (d / 4) + 2 by unfold turn; omega, hstep1, turn_add] at this
      exact this
    have hstep3 : φ (4 * (d / 4) + 3) = turn (φ (4 * (d / 4))) 3 := by
      have := hrot (4 * (d / 4) + 2) (by omega)
      rw [show turn (4 * (d / 4) + 2) 1 = 4 * (d / 4) + 3 by unfold turn; omega, hstep2, turn_add] at this
      exact this
    have : d = 4 * (d / 4) ∨ d = 4 * (d / 4) + 1 ∨ d = 4 * (d / 4) + 2 ∨ d = 4 * (d / 4) + 3 := by omega
    rcases this with heq | heq | heq | heq
    · conv => lhs; rw [heq]
    · have h1 : φ d = turn (φ (4 * (d / 4))) 1 := by
        conv => lhs; rw [heq]
        exact hstep1
      rw [h1, turn_div]
    · have h2 : φ d = turn (φ (4 * (d / 4))) 2 := by
        conv => lhs; rw [heq]
        exact hstep2
      rw [h2, turn_div]
    · have h3 : φ d = turn (φ (4 * (d / 4))) 3 := by
        conv => lhs; rw [heq]
        exact hstep3
      rw [h3, turn_div]
  have hψ_div : ∀ d < 4 * D2.n, ψ d / 4 = ψ (4 * (d / 4)) / 4 := by
    have hiso_sym := IsIso.symm ⟨hn, φ, ψ, hφ, hψ, hφψ, hψφ, hmate, hrot, hmod, hin⟩
    obtain ⟨_, ψ', φ', _, _, _, _, _, hrot', _, _⟩ := hiso_sym
    -- Actually prove directly from hφ_div using hψφ
    intro d hd
    have hlt := hψ d hd
    have h0 := hψ (4 * (d / 4)) (by omega)
    have hloc1 := hloc hlt
    have hφ_eq : φ (4 * (ψ d / 4)) = 4 * (d / 4) := by
      have h1 := hφ_div (ψ d) hlt
      rw [hψφ d hd] at h1
      have h2 := (hloc (show 4 * (ψ d / 4) < 4 * D1.n by omega)).1
      omega
    have := congrArg ψ hφ_eq
    rw [hφψ _ (by omega)] at this
    rw [← this]; omega
  let D2' : Diagram := {
    n := D2.n
    pos := D2.pos
    sign := D2.sign
    mate := m2'
    mate_lt := hm2'_lt
    mate_inv := hm2'_inv
    mate_ne := hm2'_ne
    mate_alt := hm2'_alt
    connected := fun u hu v hv => by
      have hu1 : ψ (4 * u) / 4 < D1'.n := by have := hψ (4 * u) (by omega); omega
      have hv1 : ψ (4 * v) / 4 < D1'.n := by have := hψ (4 * v) (by omega); omega
      have hp := D1'.connected _ hu1 _ hv1
      have hstart : φ (4 * (ψ (4 * u) / 4)) / 4 = u := by
        have h1 := hφ_div (ψ (4 * u)) (hψ (4 * u) (by omega))
        rw [hψφ (4 * u) (by omega)] at h1; omega
      have hend : φ (4 * (ψ (4 * v) / 4)) / 4 = v := by
        have h1 := hφ_div (ψ (4 * v)) (hψ (4 * v) (by omega))
        rw [hψφ (4 * v) (by omega)] at h1; omega
      have hlift : ∀ a b, Reachable D1'.n D1'.mate a b →
          Reachable D2.n m2' (φ (4 * a) / 4) (φ (4 * b) / 4) := by
        intro a b hp
        induction hp with
        | refl x => exact .refl _
        | @step x y _ hst _ ih =>
          obtain ⟨d, hd, hdx, hmy⟩ := hst
          have hd1 : d < 4 * D1.n := hn' ▸ hd
          have hm1 : D1'.mate d < 4 * D1.n := hn' ▸ D1'.mate_lt d hd
          refine .step ⟨φ d, hφ d hd1, ?_, ?_⟩ ih
          · rw [hφ_div d hd1, hdx]
          · show φ (D1'.mate (ψ (φ d))) / 4 = φ (4 * y) / 4
            rw [hφψ d hd1, hφ_div _ hm1, hmy]
      rw [← hstart, ← hend]
      exact hlift _ _ hp
    spherical := by
      obtain ⟨c, hb, hs, he⟩ := D1'.spherical
      have hf'_conj : ∀ d < 4 * D1'.n, φ (faceNext D1'.mate d) = faceNext m2' (φ d) := by
        intro d hd
        have hd1 : d < 4 * D1.n := hn' ▸ hd
        have hm1 : D1'.mate d < 4 * D1.n := hn' ▸ D1'.mate_lt d hd
        have hrot3 : ∀ u < 4 * D1.n, φ (turn u 3) = turn (φ u) 3 := by
          intro u hu
          have := hrot (turn u 3) (turn_lt hu)
          rw [turn_3_1] at this
          have := congrArg (fun x => turn x 3) this
          rw [turn_1_3] at this
          exact this.symm
        show φ (turn (D1'.mate d) 3) = turn (φ (D1'.mate (ψ (φ d)))) 3
        rw [hφψ d hd1, hrot3 _ hm1]
      have hrep : ∀ k d, d < 4 * D1'.n → φ (Nat.repeat (faceNext D1'.mate) k d) =
          Nat.repeat (faceNext m2') k (φ d) := by
        intro k
        induction k with
        | zero => intro d _; rfl
        | succ k ihk =>
          intro d hd
          have hlt_k : Nat.repeat (faceNext D1'.mate) k d < 4 * D1'.n :=
            List.mem_range.mp (repeat_mem (S := List.range (4 * D1'.n))
              (fun x hx => List.mem_range.mpr (turn_lt (D1'.mate_lt x (List.mem_range.mp hx))))
              (List.mem_range.mpr hd) k)
          show φ (faceNext D1'.mate (Nat.repeat (faceNext D1'.mate) k d)) =
               faceNext m2' (Nat.repeat (faceNext m2') k (φ d))
          rw [hf'_conj _ hlt_k, ihk d hd]
      refine ⟨fun d => c (ψ d), ?_, ?_, ?_⟩
      · intro d hd
        have hlt := hψ d (List.mem_range.mp hd)
        have hb' := hb (ψ d) (List.mem_range.mpr (hn'.symm ▸ hlt))
        dsimp; omega
      · intro j hj
        obtain ⟨x, hx, hcx⟩ := hs j (by omega)
        have hx1 : x < 4 * D1.n := hn' ▸ List.mem_range.mp hx
        exact ⟨φ x, List.mem_range.mpr (hφ x hx1), by dsimp; rw [hφψ x hx1, hcx]⟩
      · intro x hx y hy
        have hx2 := List.mem_range.mp hx
        have hy2 := List.mem_range.mp hy
        have hψx : ψ x < 4 * D1'.n := hn'.symm ▸ hψ x hx2
        have hψy : ψ y < 4 * D1'.n := hn'.symm ▸ hψ y hy2
        rw [he (ψ x) (List.mem_range.mpr hψx) (ψ y) (List.mem_range.mpr hψy)]
        constructor
        · rintro ⟨k, hk⟩
          refine ⟨k, ?_⟩
          rw [← hψφ x hx2, ← hrep k (ψ x) hψx, hk, hψφ y hy2]
        · rintro ⟨k, hk⟩
          refine ⟨k, ?_⟩
          have hlt_k : Nat.repeat (faceNext D1'.mate) k (ψ x) < 4 * D1.n :=
            hn' ▸ List.mem_range.mp (repeat_mem (S := List.range (4 * D1'.n))
              (fun u hu => List.mem_range.mpr (turn_lt (D1'.mate_lt u (List.mem_range.mp hu))))
              (List.mem_range.mpr hψx) k)
          have h1 : φ (Nat.repeat (faceNext D1'.mate) k (ψ x)) = y := by
            rw [hrep k (ψ x) hψx, hψφ x hx2]; exact hk
          have h2 := congrArg ψ h1
          rwa [hφψ _ hlt_k] at h2
  }
  have hiso' : D1'.IsIso D2' := by
    refine ⟨hn'.trans hn, φ, ψ, fun d hd => hφ d (hn' ▸ hd), fun d hd => hn'.symm ▸ hψ d hd,
      fun d hd => hφψ d (hn' ▸ hd), hψφ, ?_, fun d hd => hrot d (hn' ▸ hd),
      fun d hd => hmod d (hn' ▸ hd), fun d hd => by rw [hsign_eq d (hn' ▸ hd)]; exact hin d (hn' ▸ hd)⟩
    intro d hd
    show φ (D1'.mate d) = φ (D1'.mate (ψ (φ d)))
    rw [hφψ d (hn' ▸ hd)]
  -- Show D2.Fig11Swap D2'
  have hsm : ∀ d < 4 * D1.n, φ (smoothOut D1.sign d) = smoothOut D2.sign (φ d) := by
    intro d hd
    have h1 := hloc hd
    have h2 := hloc (smoothOut_lt D1.sign hd)
    have hdv : φ (smoothOut D1.sign d) / 4 = φ d / 4 := by
      rw [hφ_div _ (smoothOut_lt D1.sign hd), smoothOut_div, ← hφ_div d hd]
    have hmd : smoothOut D2.sign (φ d) % 4 = smoothOut D1.sign d % 4 := by
      unfold smoothOut overOut; rw [h1.1, h1.2]; split <;> (try split) <;> omega
    have hdv2 := smoothOut_div D2.sign (φ d)
    omega
  have hsn : ∀ d ∈ D1.inDarts, φ (D1.seifertNext d) = D2.seifertNext (φ d) := fun d hd => by
    have hd1 := (mem_inDarts_iff D1 |>.mp hd).1
    show φ (D1.mate (smoothOut D1.sign d)) = D2.mate (smoothOut D2.sign (φ d))
    rw [hmate _ (smoothOut_lt D1.sign hd1), hsm d hd1]
  have hrep_sn : ∀ k d, d ∈ D1.inDarts → φ (Nat.repeat D1.seifertNext k d) = Nat.repeat D2.seifertNext k (φ d) := by
    intro k; induction k with
    | zero => intro d _; rfl
    | succ k ihk =>
      intro d hd
      show φ (D1.seifertNext (Nat.repeat D1.seifertNext k d)) = D2.seifertNext (Nat.repeat D2.seifertNext k (φ d))
      rw [hsn _ (repeat_mem (fun x hx => D1.seifertNext_mem hx) hd k), ihk d hd]
  have hφ_in : ∀ d ∈ D1.inDarts, φ d ∈ D2.inDarts := fun d hd => by
    rw [mem_inDarts_iff] at hd ⊢; exact ⟨hφ d hd.1, (hin d hd.1).symm.trans hd.2⟩
  have hsp : ∀ d ∈ D1.inDarts, φ (D1.seifertPrev d) = D2.seifertPrev (φ d) := fun d hd => by
    have hp := D1.seifertPrev_mem hd
    have := congrArg D2.seifertPrev (hsn _ hp)
    rw [D1.seifertNext_prev hd, D2.seifertPrev_next (hφ_in _ hp)] at this
    exact this.symm
  have hside : ∀ d < 4 * D1.n, side D2.sign (φ d) = side D1.sign d := fun d hd => by
    have h1 := hloc hd; unfold side; rw [h1.1, h1.2]
  have hct : D2.circleTrans (φ d1) = D1.circleTrans d1 := by
    have ⟨hm1, hnd1⟩ := D1.orbitList_exact hd1
    have ⟨hm2, hnd2⟩ := D2.orbitList_exact (hφ_in d1 hd1)
    have hψ_in : ∀ d ∈ D2.inDarts, ψ d ∈ D1.inDarts := fun d hd => by
      rw [mem_inDarts_iff] at hd ⊢
      have hlt := hψ d hd.1
      have hi := hin (ψ d) hlt; rw [hψφ d hd.1] at hi
      exact ⟨hlt, hi.trans hd.2⟩
    have horb_iff : ∀ x ∈ D1.inDarts, SameOrbit D2.seifertNext (φ d1) (φ x) ↔ SameOrbit D1.seifertNext d1 x := by
      intro x hx; constructor
      · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
        have := congrArg ψ ((hrep_sn k d1 hd1).trans hk)
        rwa [hφψ _ (mem_inDarts_iff D1 |>.mp (repeat_mem (fun u hu => D1.seifertNext_mem hu) hd1 k)).1,
             hφψ x (mem_inDarts_iff D1 |>.mp hx).1] at this
      · rintro ⟨k, rfl⟩; exact ⟨k, (hrep_sn k d1 hd1).symm⟩
    have htr_eq : ∀ x ∈ D1.inDarts, D2.isTrans (φ x) = D1.isTrans x := fun x hx => by
      show (side D2.sign (φ x) != side D2.sign (D2.seifertNext (φ x))) =
           (side D1.sign x != side D1.sign (D1.seifertNext x))
      rw [← hsn x hx, hside x (mem_inDarts_iff D1 |>.mp hx).1,
          hside _ (mem_inDarts_iff D1 |>.mp (D1.seifertNext_mem hx)).1]
    have hsum := sum_bijection_eq (hnd1.filter D1.isTrans) (hnd2.filter D2.isTrans)
      φ ψ (fun _ => 1) (fun _ => 1)
      (fun x hx => by
        simp only [List.mem_filter] at hx ⊢
        have hx1 : x ∈ D1.inDarts := by
          obtain ⟨k, rfl⟩ := (hm1 x).mp hx.1
          exact repeat_mem (fun u hu => D1.seifertNext_mem hu) hd1 k
        exact ⟨(hm2 (φ x)).mpr ((horb_iff x hx1).mpr ((hm1 x).mp hx.1)), (htr_eq x hx1).trans hx.2⟩)
      (fun y hy => by
        simp only [List.mem_filter] at hy ⊢
        have hy2 : y ∈ D2.inDarts := by
          obtain ⟨k, rfl⟩ := (hm2 y).mp hy.1
          exact repeat_mem (fun u hu => D2.seifertNext_mem hu) (hφ_in d1 hd1) k
        have hψy := hψ_in y hy2
        have horb1 : SameOrbit D1.seifertNext d1 (ψ y) :=
          (horb_iff (ψ y) hψy).mp (by rw [hψφ y (mem_inDarts_iff D2 |>.mp hy2).1]; exact (hm2 y).mp hy.1)
        have htr1 : D1.isTrans (ψ y) = true := by
          rw [← htr_eq (ψ y) hψy, hψφ y (mem_inDarts_iff D2 |>.mp hy2).1]; exact hy.2
        exact ⟨(hm1 (ψ y)).mpr horb1, htr1⟩)
      (fun x hx => hφψ x (mem_inDarts_iff D1 |>.mp (by
        obtain ⟨k, rfl⟩ := (hm1 x).mp (List.mem_filter.mp hx).1
        exact repeat_mem (fun u hu => D1.seifertNext_mem hu) hd1 k)).1)
      (fun y hy => hψφ y (mem_inDarts_iff D2 |>.mp (by
        obtain ⟨k, rfl⟩ := (hm2 y).mp (List.mem_filter.mp hy).1
        exact repeat_mem (fun u hu => D2.seifertNext_mem hu) (hφ_in d1 hd1) k)).1)
      (fun _ _ => rfl)
    have sum_ones : ∀ L : List Nat, (L.map (fun _ => 1)).sum = L.length := by
      intro L; induction L with | nil => rfl | cons _ t iht => simp [iht]; omega
    simpa [circleTrans, sum_ones] using hsum.symm
  refine ⟨D2', ⟨rfl, fun _ _ => rfl, φ d1, φ d_a, φ e1, φ e_b, s, k1, k2,
    hφ_in d1 hd1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hiso'⟩
  · rw [← hsp d1 hd1, hside _ (mem_inDarts_iff D1 |>.mp (D1.seifertPrev_mem hd1)).1]; exact hprev
  · rw [← hrep_sn k1 d1 hd1, hk1]
  · intro i hi
    rw [← hrep_sn i d1 hd1, hside _ (mem_inDarts_iff D1 |>.mp (repeat_mem (fun u hu => D1.seifertNext_mem hu) hd1 i)).1]
    exact hall1 i hi
  · have hda : d_a ∈ D1.inDarts := hk1 ▸ repeat_mem (fun u hu => D1.seifertNext_mem hu) hd1 k1
    rw [← hsn d_a hda, he1]
  · have he1_in : e1 ∈ D1.inDarts := he1 ▸ D1.seifertNext_mem (hk1 ▸ repeat_mem (fun u hu => D1.seifertNext_mem hu) hd1 k1)
    rw [← hrep_sn k2 e1 he1_in, hk2]
  · intro j hj
    have he1_in : e1 ∈ D1.inDarts := he1 ▸ D1.seifertNext_mem (hk1 ▸ repeat_mem (fun u hu => D1.seifertNext_mem hu) hd1 k1)
    rw [← hrep_sn j e1 he1_in, hside _ (mem_inDarts_iff D1 |>.mp (repeat_mem (fun u hu => D1.seifertNext_mem hu) he1_in j)).1]
    exact hall2 j hj
  · have heb_in : e_b ∈ D1.inDarts :=
      hk2 ▸ repeat_mem (fun u hu => D1.seifertNext_mem hu)
        (he1 ▸ D1.seifertNext_mem (hk1 ▸ repeat_mem (fun u hu => D1.seifertNext_mem hu) hd1 k1)) k2
    rw [← hsn e_b heb_in, hside _ (mem_inDarts_iff D1 |>.mp (D1.seifertNext_mem heb_in)).1]; exact hq
  · dsimp only
    intro d hd
    have hψd := hψ d hd
    have hda_in : d_a ∈ D1.inDarts := hk1 ▸ repeat_mem (fun u hu => D1.seifertNext_mem hu) hd1 k1
    have he1_in : e1 ∈ D1.inDarts := he1 ▸ D1.seifertNext_mem hda_in
    have heb_in : e_b ∈ D1.inDarts := hk2 ▸ repeat_mem (fun u hu => D1.seifertNext_mem hu) he1_in k2
    have hpre_in := D1.seifertPrev_mem hd1
    have hq_in := D1.seifertNext_mem heb_in
    have hda_lt := (mem_inDarts_iff D1 |>.mp hda_in).1
    have he1_lt := (mem_inDarts_iff D1 |>.mp he1_in).1
    have heb_lt := (mem_inDarts_iff D1 |>.mp heb_in).1
    have hd1_lt := (mem_inDarts_iff D1 |>.mp hd1).1
    have hpre_lt := (mem_inDarts_iff D1 |>.mp hpre_in).1
    have hq_lt := (mem_inDarts_iff D1 |>.mp hq_in).1
    change φ (D1'.mate (ψ d)) = swapMate D2.mate (smoothOut D2.sign (D2.seifertPrev (φ d1))) (φ d1)
      (smoothOut D2.sign (φ d_a)) (φ e1) (smoothOut D2.sign (φ e_b)) (D2.seifertNext (φ e_b)) d
    rw [hmate' (ψ d) hψd, ← hsp d1 hd1, ← hsm _ hpre_lt, ← hsm _ hda_lt, ← hsm _ heb_lt, ← hsn _ heb_in]
    have hbeq : ∀ u < 4 * D1.n, (ψ d == u) = (d == φ u) := by
      intro u hu
      by_cases heq : ψ d = u
      · rw [heq, beq_self_eq_true, ← heq, hψφ d hd, beq_self_eq_true]
      · have hne : d ≠ φ u := fun h => heq (by rw [h, hφψ u hu])
        rw [beq_false_of_ne heq, beq_false_of_ne hne]
    unfold swapMate
    rw [hbeq _ (smoothOut_lt D1.sign hpre_lt), hbeq _ he1_lt,
        hbeq _ (smoothOut_lt D1.sign heb_lt), hbeq _ hd1_lt,
        hbeq _ (smoothOut_lt D1.sign hda_lt), hbeq _ hq_lt]
    split; rfl
    split; rfl
    split; rfl
    split; rfl
    split; rfl
    split; rfl
    rw [hmate (ψ d) hψd, hψφ d hd]

theorem turnover_fig11Swap {D D' : Diagram} (hsw : D.Fig11Swap D') :
    D.turnover.Fig11Swap D'.turnover := by
  obtain ⟨hn', hsign', d1, d_a, e1, e_b, s, k1, k2, hd1, htr, hprev, hk1, hall1, he1, hk2, hall2, hq, hmate'⟩ := hsw
  let f := flipDart D.sign
  have hsn : ∀ d ∈ D.inDarts, f (D.seifertNext d) = D.turnover.seifertNext (f d) := fun d hd => by
    have hd_in := (mem_inDarts_iff D |>.mp hd).2
    show flipDart D.sign (D.mate (smoothOut D.sign d)) =
         flipDart D.sign (D.mate (flipDart D.sign (smoothOut D.sign (flipDart D.sign d))))
    rw [flipDart_smoothOut D.sign hd_in, flipDart_inv]
  have hf_in : ∀ d ∈ D.inDarts, f d ∈ D.turnover.inDarts := fun d hd => by
    rw [mem_inDarts_iff] at hd ⊢
    exact ⟨flipDart_lt D.sign hd.1, (flipDart_isIn D.sign d).trans hd.2⟩
  have hrep : ∀ k d, d ∈ D.inDarts → f (Nat.repeat D.seifertNext k d) =
      Nat.repeat D.turnover.seifertNext k (f d) := by
    intro k; induction k with
    | zero => intro d _; rfl
    | succ k ihk =>
      intro d hd
      show f (D.seifertNext (Nat.repeat D.seifertNext k d)) =
           D.turnover.seifertNext (Nat.repeat D.turnover.seifertNext k (f d))
      rw [hsn _ (repeat_mem (fun u hu => D.seifertNext_mem hu) hd k), ihk d hd]
  have hsp : ∀ d ∈ D.inDarts, f (D.seifertPrev d) = D.turnover.seifertPrev (f d) := fun d hd => by
    have hp := D.seifertPrev_mem hd
    have := congrArg D.turnover.seifertPrev (hsn _ hp)
    rw [D.seifertNext_prev hd, D.turnover.seifertPrev_next (hf_in _ hp)] at this
    exact this.symm
  have hct : D.turnover.circleTrans (f d1) = D.circleTrans d1 := by
    have ⟨hm1, hnd1⟩ := D.orbitList_exact hd1
    have ⟨hm2, hnd2⟩ := D.turnover.orbitList_exact (hf_in d1 hd1)
    have hf_in2 : ∀ d ∈ D.turnover.inDarts, f d ∈ D.inDarts := fun d hd => by
      rw [mem_inDarts_iff] at hd ⊢
      exact ⟨flipDart_lt D.sign hd.1, (flipDart_isIn D.sign d).trans hd.2⟩
    have horb_iff : ∀ x ∈ D.inDarts, SameOrbit D.turnover.seifertNext (f d1) (f x) ↔ SameOrbit D.seifertNext d1 x := by
      intro x _; constructor
      · rintro ⟨k, hk⟩; refine ⟨k, ?_⟩
        have := congrArg f ((hrep k d1 hd1).trans hk)
        simp only [f] at this
        rwa [flipDart_inv, flipDart_inv] at this
      · rintro ⟨k, rfl⟩; exact ⟨k, (hrep k d1 hd1).symm⟩
    have htr_eq : ∀ x ∈ D.inDarts, D.turnover.isTrans (f x) = D.isTrans x := fun x hx => by
      have hx_in := (mem_inDarts_iff D |>.mp hx).2
      have hnx_in := (mem_inDarts_iff D |>.mp (D.seifertNext_mem hx)).2
      show (side D.sign (f x) != side D.sign (D.turnover.seifertNext (f x))) =
           (side D.sign x != side D.sign (D.seifertNext x))
      rw [← hsn x hx, flipDart_side D.sign hx_in, flipDart_side D.sign hnx_in]
      cases side D.sign x <;> cases side D.sign (D.seifertNext x) <;> rfl
    have hsum := sum_bijection_eq (hnd1.filter D.isTrans) (hnd2.filter D.turnover.isTrans)
      f f (fun _ => 1) (fun _ => 1)
      (fun x hx => by
        simp only [List.mem_filter] at hx ⊢
        have hx1 : x ∈ D.inDarts := by
          obtain ⟨k, rfl⟩ := (hm1 x).mp hx.1
          exact repeat_mem (fun u hu => D.seifertNext_mem hu) hd1 k
        exact ⟨(hm2 (f x)).mpr ((horb_iff x hx1).mpr ((hm1 x).mp hx.1)), (htr_eq x hx1).trans hx.2⟩)
      (fun y hy => by
        simp only [List.mem_filter] at hy ⊢
        have hy2 : y ∈ D.turnover.inDarts := by
          obtain ⟨k, rfl⟩ := (hm2 y).mp hy.1
          exact repeat_mem (fun u hu => D.turnover.seifertNext_mem hu) (hf_in d1 hd1) k
        have hfy := hf_in2 y hy2
        have hff : f (f y) = y := flipDart_inv D.sign y
        have horb1 : SameOrbit D.seifertNext d1 (f y) :=
          (horb_iff (f y) hfy).mp (by rw [hff]; exact (hm2 y).mp hy.1)
        have htr1 : D.isTrans (f y) = true := by
          rw [← htr_eq (f y) hfy, hff]; exact hy.2
        exact ⟨(hm1 (f y)).mpr horb1, htr1⟩)
      (fun x _ => flipDart_inv D.sign x) (fun y _ => flipDart_inv D.sign y) (fun _ _ => rfl)
    have sum_ones : ∀ L : List Nat, (L.map (fun _ => 1)).sum = L.length := by
      intro L; induction L with | nil => rfl | cons _ t iht => simp [iht]; omega
    simpa [circleTrans, sum_ones] using hsum.symm
  have hda_in : d_a ∈ D.inDarts := hk1 ▸ repeat_mem (fun u hu => D.seifertNext_mem hu) hd1 k1
  have he1_in : e1 ∈ D.inDarts := he1 ▸ D.seifertNext_mem hda_in
  have heb_in : e_b ∈ D.inDarts := hk2 ▸ repeat_mem (fun u hu => D.seifertNext_mem hu) he1_in k2
  have hpre_in := D.seifertPrev_mem hd1
  refine ⟨hn', hsign', f d1, f d_a, f e1, f e_b, !s, k1, k2,
    hf_in d1 hd1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change side D.sign (D.turnover.seifertPrev (f d1)) = !(!s)
    rw [← hsp d1 hd1, flipDart_side D.sign (mem_inDarts_iff D |>.mp hpre_in).2, hprev]
  · rw [← hrep k1 d1 hd1, hk1]
  · intro i hi
    have hi_in := repeat_mem (fun u hu => D.seifertNext_mem hu) hd1 i
    change side D.sign (Nat.repeat D.turnover.seifertNext i (f d1)) = !s
    rw [← hrep i d1 hd1, flipDart_side D.sign (mem_inDarts_iff D |>.mp hi_in).2, hall1 i hi]
  · rw [← hsn d_a hda_in, he1]
  · rw [← hrep k2 e1 he1_in, hk2]
  · intro j hj
    have hj_in := repeat_mem (fun u hu => D.seifertNext_mem hu) he1_in j
    change side D.sign (Nat.repeat D.turnover.seifertNext j (f e1)) = !(!s)
    rw [← hrep j e1 he1_in, flipDart_side D.sign (mem_inDarts_iff D |>.mp hj_in).2, hall2 j hj]
  · change side D.sign (D.turnover.seifertNext (f e_b)) = !s
    rw [← hsn e_b heb_in, flipDart_side D.sign (mem_inDarts_iff D |>.mp (D.seifertNext_mem heb_in)).2, hq]
  · dsimp only
    intro d hd
    have hfl_eq : ∀ u < 4 * D.n, flipDart D'.sign u = f u := fun u hu => by
      unfold f flipDart; rw [hsign' (u / 4) (by omega)]
    have hfd := flipDart_lt D.sign hd
    show flipDart D'.sign (D'.mate (flipDart D'.sign d)) =
         swapMate D.turnover.mate (smoothOut D.sign (D.turnover.seifertPrev (f d1))) (f d1)
           (smoothOut D.sign (f d_a)) (f e1) (smoothOut D.sign (f e_b)) (D.turnover.seifertNext (f e_b)) d
    rw [hfl_eq d hd, hmate' (f d) hfd, ← hsp d1 hd1,
        flipDart_smoothOut D.sign (mem_inDarts_iff D |>.mp hpre_in).2,
        flipDart_smoothOut D.sign (mem_inDarts_iff D |>.mp hda_in).2,
        flipDart_smoothOut D.sign (mem_inDarts_iff D |>.mp heb_in).2,
        ← hsn e_b heb_in]
    have hbeq : ∀ u, (f d == u) = (d == f u) := fun u => by
      by_cases heq : f d = u
      · rw [heq, beq_self_eq_true, ← heq]; simp only [f, flipDart_inv, beq_self_eq_true]
      · have hne : d ≠ f u := fun h => heq (by rw [h]; exact flipDart_inv D.sign u)
        rw [beq_false_of_ne heq, beq_false_of_ne hne]
    have hlt_sw : swapMate D.mate (smoothOut D.sign (D.seifertPrev d1)) d1
        (smoothOut D.sign d_a) e1 (smoothOut D.sign e_b) (D.seifertNext e_b) (f d) < 4 * D.n := by
      rw [← hmate' (f d) hfd]; exact hn' ▸ D'.mate_lt _ (hn'.symm ▸ hfd)
    rw [hfl_eq _ hlt_sw]
    unfold swapMate
    rw [hbeq, hbeq, hbeq, hbeq, hbeq, hbeq]
    split; rfl
    split; rfl
    split; rfl
    split; rfl
    split; rfl
    split; rfl
    rfl

theorem IsView.fig11Swap_transport {D1 D2 D1' : Diagram}
    (hv : D1.IsView D2) (hsw : D1.Fig11Swap D1') :
    ∃ D2', D2.Fig11Swap D2' ∧ D1'.IsView D2' := by
  rcases hv with h | h
  · obtain ⟨D2', hsw2, hiso2⟩ := h.fig11Swap_transport hsw
    exact ⟨D2', hsw2, .inl hiso2⟩
  · obtain ⟨D2', hsw2, hiso2⟩ := h.fig11Swap_transport (turnover_fig11Swap hsw)
    exact ⟨D2', hsw2, .inr hiso2⟩

end Diagram
end Diag

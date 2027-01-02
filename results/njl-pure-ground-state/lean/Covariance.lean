import Selection

/-!
For the tensor order flavour ⊗ Dirac block ⊗ spin, the Dirac-block
matrices of γ₀ and γ₅ are Z and X. The kinetic matrices have Dirac
block X and flavour I. The spin factor is never rotated. The following
two-by-two computations use i² = -1, c = cos(π/8), s = sin(π/8),
and k = cos(π/4) = sin(π/4). For real c,s and Hermitian T,
rot i c (-s) T is the adjoint of rot i c s T.
-/
namespace NJL.Pauli
open Lean.Grind
set_option maxHeartbeats 900000
variable {C : Type} [CommRing C]
structure Mat (C : Type) where
  a : C
  b : C
  c : C
  d : C

def I : Mat C := ⟨1,0,0,1⟩
def X : Mat C := ⟨0,1,1,0⟩
def Y (i : C) : Mat C := ⟨0,-i,i,0⟩
def Z : Mat C := ⟨1,0,0,-1⟩
def scale (s : C) (A : Mat C) : Mat C :=
  ⟨s*A.a, s*A.b, s*A.c, s*A.d⟩
def add (A B : Mat C) : Mat C :=
  ⟨A.a+B.a, A.b+B.b, A.c+B.c, A.d+B.d⟩
def mul (A B : Mat C) : Mat C :=
  ⟨A.a*B.a+A.b*B.c, A.a*B.b+A.b*B.d,
   A.c*B.a+A.d*B.c, A.c*B.b+A.d*B.d⟩
def scalar : Mat C := Z
def pseudo (i : C) : Mat C := scale i (mul Z X)
def rot (i c s : C) (T : Mat C) := add (scale c I) (scale (i*s) T)
def act (i c s : C) (T A : Mat C) := mul (mul (rot i c (-s) T) A) (rot i c s T)

theorem axial (i c s k : C) (hi : i*i = -1)
    (h : c*c+s*s=1) (hk : c*c-s*s=k) (hcs : 2*c*s=k) :
    pseudo i = scale (-1) (Y i) ∧
    act i c s X I = I ∧ act i c s X X = X ∧
    act i c s X scalar = scale k (add scalar (pseudo i)) ∧
    act i c s X (pseudo i) = scale k (add (pseudo i) (scale (-1) scalar)) := by
  simp only [act, rot, scalar, pseudo, X, I, Y, Z, scale, add, mul, Mat.mk.injEq]
  grind

theorem flavour (i c s k : C) (hi : i*i = -1)
    (h : c*c+s*s=1) (hk : c*c-s*s=k) (hcs : 2*c*s=k) :
    act i c s Z I = I ∧ act i c s Z Z = Z ∧
    act i c s Z X = scale k (add X (Y i)) ∧
    act i c s Z (Y i) = scale k (add (Y i) (scale (-1) X)) ∧
    act i c (-s) Z I = I ∧ act i c (-s) Z Z = Z ∧
    act i c (-s) Z X = scale k (add X (scale (-1) (Y i))) ∧
    act i c (-s) Z (Y i) = scale k (add (Y i) X) := by
  simp only [act, rot, X, I, Y, Z, scale, add, mul, Mat.mk.injEq]
  grind

theorem signs (i : C) (hi : i*i = -1) :
    act i 0 1 X I = I ∧ act i 0 1 X X = X ∧
    act i 0 1 X (Y i) = scale (-1) (Y i) ∧ act i 0 1 X Z = scale (-1) Z ∧
    act i 0 1 (Y i) I = I ∧ act i 0 1 (Y i) X = scale (-1) X ∧
    act i 0 1 (Y i) (Y i) = Y i ∧ act i 0 1 (Y i) Z = scale (-1) Z ∧
    act i 0 1 Z I = I ∧ act i 0 1 Z X = scale (-1) X ∧
    act i 0 1 Z (Y i) = scale (-1) (Y i) ∧ act i 0 1 Z Z = Z ∧
    mul (mul (Z : Mat C) scalar) Z = scalar ∧ mul (mul Z (pseudo i)) Z = scale (-1) (pseudo i) ∧
    mul (mul (Z : Mat C) X) Z = scale (-1) X := by
  simp only [act, rot, scalar, pseudo, X, I, Y, Z, scale, add, mul, Mat.mk.injEq]
  grind

/-- Orthogonality on an interaction pair at the two ends of a bond. -/
theorem dot (k a b x y : C) (hk : 2*k*k=1) :
    (k*(a+b))*(k*(x+y)) + (k*(b-a))*(k*(y-x)) = a*x+b*y ∧
    (k*(a-b))*(k*(x-y)) + (k*(b+a))*(k*(y+x)) = a*x+b*y := by
  grind

end NJL.Pauli

namespace NJL
open Lean.Grind Std Channel Pauli
variable {R C S : Type} [Field R] [LE R] [LT R] [IsLinearOrder R] [LawfulOrderLT R]
  [OrderedRing R] [CommRing C]
variable {f g : Nat → R} {a b k : R}

theorem Lim.neg (hf : Lim f a) : Lim (fun n => -f n) (-a) := by
  intro ε he
  obtain ⟨N,hN⟩ := hf _ he
  refine ⟨N, ?_⟩
  intro n hn
  have := hN n hn
  grind

theorem Lim.add (hf : Lim f a) (hg : Lim g b) :
    Lim (fun n => f n + g n) (a+b) := by
  intro ε he
  have half : 0 < ε/2 := by grind
  obtain ⟨N,hN⟩ := hf _ half
  obtain ⟨M,hM⟩ := hg _ half
  refine ⟨N+M, ?_⟩
  intro n hn
  have := hN n (by omega)
  have := hM n (by omega)
  grind

theorem Lim.shrink (hf : Lim f a) (kp : 0 < k) (ku : k ≤ 1) :
    Lim (fun n => k * f n) (k*a) := by
  intro ε he
  obtain ⟨N,hN⟩ := hf _ he
  refine ⟨N, ?_⟩
  intro n hn
  have h1 := OrderedRing.mul_pos kp (show 0 < f n - (a-ε) from by have := hN n hn; grind)
  have h2 := OrderedRing.mul_pos kp (show 0 < a+ε-f n from by have := hN n hn; grind)
  have h3 := OrderedRing.mul_nonneg (show 0 ≤ 1-k by grind) (show 0 ≤ ε by grind)
  grind

/-- For each state and cube, the real part of the mean of the bilinear
with the indicated Dirac block and flavour matrices. Spin is passive.
C and R denote the complex and real scalars, l and k the same real
number 1/√2 in the respective rings. -/
abbrev Readout (S C R : Type) := S → Nat → Mat C → Mat C → R

structure Covariance (G : S → Prop) (m : LocalMeans S R) (B : Readout S C R)
    (i c s l : C) (k : R) : Prop where
  hi : i*i = -1
  norm : c*c + s*s = 1
  cos : c*c - s*s = l
  sin : 2*c*s = l
  pos : 0 < k
  le : k ≤ 1
  scalarOne : ∀ n t, m sOne n t = B t n scalar X
  scalarTwo : ∀ n t, m sTwo n t = B t n scalar (Y i)
  pseudoOne : ∀ n t, m pOne n t = B t n (pseudo i) X
  pseudoTwo : ∀ n t, m pTwo n t = B t n (pseudo i) (Y i)
  leftAdd : ∀ t n x y z, B t n (Pauli.add x y) z = B t n x z + B t n y z
  rightAdd : ∀ t n x y z, B t n x (Pauli.add y z) = B t n x y + B t n x z
  leftNeg : ∀ t n x y, B t n (scale (-1) x) y = - B t n x y
  rightNeg : ∀ t n x y, B t n x (scale (-1) y) = - B t n x y
  leftScale : ∀ t n x y, B t n (scale l x) y = k * B t n x y
  rightScale : ∀ t n x y, B t n x (scale l y) = k * B t n x y
  dirac : ∀ t, G t → ∃ w, G w ∧ ∀ n x y, B w n x y = B t n (act i c s X x) y
  flavour : ∀ t, G t → ∀ F : Mat C → Mat C,
    F = act i c s Z ∨ F = act i c (-s) Z ∨ F = act i 0 1 X →
    ∃ w, G w ∧ ∀ n x y, B w n x y = B t n x (F y)

theorem symmetries_of_covariance {G : S → Prop} {m : LocalMeans S R} {B : Readout S C R}
    {i c s l : C} (h : Covariance G m B i c s l k) :
    Symmetries (Realizes G m) k := by
  obtain ⟨_, _, _, ax1, ax2⟩ := Pauli.axial i c s l h.hi h.norm h.cos h.sin
  obtain ⟨_, _, p1, p2, _, _, m1, m2⟩ := Pauli.flavour i c s l h.hi h.norm h.cos h.sin
  obtain ⟨_, t1, t2, _⟩ := Pauli.signs i h.hi
  refine ⟨h.pos, ?_, ?_, ?_, ?_⟩
  all_goals
    rintro v ⟨t, ht, ha, hb, hc, hd⟩
    simp only [h.scalarOne, h.scalarTwo, h.pseudoOne, h.pseudoTwo] at ha hb hc hd
  · obtain ⟨w, hw, move⟩ := h.dirac t ht
    refine ⟨w, hw, ?_⟩
    simp only [h.scalarOne, h.scalarTwo, h.pseudoOne, h.pseudoTwo, move,
      ax1, ax2, h.leftScale, h.leftAdd, h.leftNeg,
      axial, Ring.sub_eq_add_neg]
    exact ⟨(ha.add hc).shrink h.pos h.le, (hb.add hd).shrink h.pos h.le,
      (hc.add ha.neg).shrink h.pos h.le, (hd.add hb.neg).shrink h.pos h.le⟩
  · obtain ⟨w, hw, move⟩ := h.flavour t ht _ (Or.inl rfl)
    refine ⟨w, hw, ?_⟩
    simp only [h.scalarOne, h.scalarTwo, h.pseudoOne, h.pseudoTwo, move,
      p1, p2, h.rightScale, h.rightAdd, h.rightNeg,
      plus, Ring.sub_eq_add_neg]
    exact ⟨(ha.add hb).shrink h.pos h.le, (hb.add ha.neg).shrink h.pos h.le,
      (hc.add hd).shrink h.pos h.le, (hd.add hc.neg).shrink h.pos h.le⟩
  · obtain ⟨w, hw, move⟩ := h.flavour t ht _ (Or.inr (Or.inl rfl))
    refine ⟨w, hw, ?_⟩
    simp only [h.scalarOne, h.scalarTwo, h.pseudoOne, h.pseudoTwo, move,
      m1, m2, h.rightScale, h.rightAdd, h.rightNeg,
      minus, Ring.sub_eq_add_neg]
    exact ⟨(ha.add hb.neg).shrink h.pos h.le, (hb.add ha).shrink h.pos h.le,
      (hc.add hd.neg).shrink h.pos h.le, (hd.add hc).shrink h.pos h.le⟩
  · obtain ⟨w, hw, move⟩ := h.flavour t ht _ (Or.inr (Or.inr rfl))
    refine ⟨w, hw, ?_⟩
    simp only [h.scalarOne, h.scalarTwo, h.pseudoOne, h.pseudoTwo, move,
      t1, t2, h.rightNeg, turn]
    exact ⟨ha, hb.neg, hc, hd.neg⟩

/-- For a nonnegative integrable function, an integral of zero implies
vanishing almost everywhere. The integrability and nonnegativity are
required only for the specific functions to which this is applied. -/
def ZeroIntegral {T : Type} (L : Law T R) : Prop :=
  ∀ f, L.good f → (∀ t, 0 ≤ f t) → L.avg f = 0 → L.full (fun t => f t = 0)

open Classical in
noncomputable def miss {K : Type} (E : K → Prop) (z : K) : R :=
  if E z then 0 else 1

variable {K : Type} {μ : Law S R} {ν : Channel → Law K R}
  {cond : Channel → S → Law K R} {borel : (K → Prop) → Prop}

/-- The barycentre formula (2) on Borel indicators, and elementary
integrability and positivity facts. -/
structure Barycentre (μ : Law S R) (ν : Channel → Law K R)
    (cond : Channel → S → Law K R) (borel : (K → Prop) → Prop) : Prop where
  outerZero : ZeroIntegral μ
  innerZero : ∀ i t, ZeroIntegral (cond i t)
  bounded : ∀ i E, borel E → μ.good (fun t => (cond i t).avg (miss E))
  indicator : ∀ i E, borel E → ∀ t, (cond i t).good (miss E)
  nonnegative : ∀ i E, borel E → ∀ t, 0 ≤ (cond i t).avg (miss E)
  complement : ∀ i E, borel E → (ν i).full E → (ν i).avg (miss E) = 0
  identity : ∀ i E, borel E → (ν i).avg (miss E) =
    μ.avg (fun t => (cond i t).avg (miss E))

theorem transfer (b : Barycentre μ ν cond borel) (j : Channel) (E : K → Prop)
    (hE : borel E) (h : (ν j).full E) :
    μ.full (fun t => (cond j t).full E) := by
  have hz := b.complement j E hE h
  rw [b.identity _ _ hE] at hz
  apply μ.mono (b.outerZero _ (b.bounded _ _ hE) (b.nonnegative _ _ hE) hz)
  intro t ht
  have nn (z : K) : 0 ≤ (miss E z : R) := by
    unfold miss
    split <;> grind
  apply (cond j t).mono (b.innerZero j t _ (b.indicator _ _ hE t) nn ht)
  intro z hz
  unfold miss at hz
  split at hz <;> grind

/-- Version of main_of_inputs with finite-cube bilinear covariance in
place of closure under rotations of limits, and the integral identity
in place of transfer of full-measure events. -/
theorem selection_of_covariance {G : S → Prop} {m : LocalMeans S R} {B : Readout S C R}
    {i c s l : C} {u : Channel → Nat → K → R} {p : R}
    (cov : Covariance G m B i c s l k)
    (b : Barycentre μ ν cond borel)
    (pure : μ.full G) (first : ∀ n, μ.avg (m sOne n) = p) (positive : 0 < p)
    (outer : μ.test (m sOne))
    (spectral : ∀ j t n, m j n t = (cond j t).avg (u j n))
    (inner : ∀ j t, (cond j t).test (u j))
    (measurable : ∀ j, borel (Converges (u j)))
    (ergodicTheorem : ∀ j, (ν j).full (Converges (u j))) :
    Claim G m :=
  main_of_inputs (μ := μ) (ν := ν) (cond := cond) (u := u) (borel := borel)
    (p := p) (k := k)
    ⟨pure, first, positive, outer, spectral, inner, transfer b, measurable,
      ergodicTheorem, symmetries_of_covariance cov⟩

#print axioms Pauli.dot
#print axioms symmetries_of_covariance
#print axioms transfer
#print axioms selection_of_covariance
end NJL

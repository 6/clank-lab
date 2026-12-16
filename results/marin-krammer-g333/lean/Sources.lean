import Transfer
import Mathlib.LinearAlgebra.Determinant
import Mathlib.RingTheory.PowerSeries.Inverse

/- Source coordinates and specializations in Sources.md.
   All literature statements are predicates, never axioms. -/
namespace Marin.Rigidity
open Module Slot Explicit
noncomputable section

variable {G F K : Type} [Group G] [Field F] [CharZero F] [Field K]
abbrev Vec (k : Type) := Ix → k
abbrev Rep (G F : Type) [Group G] [Field F] := G →* Mat (PowerSeries F)

def idx : Slot → Ix
  | v => 0
  | X i => ⟨1+i.val, by omega⟩
  | A i => ⟨4+i.val, by omega⟩
  | Slot.P => 7
  | Q => 8

def numbering : Ix ≃ Slot where
  toFun := slot
  invFun := idx
  left_inv := by intro i; revert i; decide
  right_inv := by rintro (_|i|i|_|_) <;> first | rfl | revert i; decide

def e {k : Type} [CommRing k] (j : Slot) : Vec k := Pi.single (idx j) 1

def act {k : Type} [CommRing k] (f : PowerSeries F →+* k) (R : Rep G F) :
    G →* Module.End k (Vec k) where
  toFun g := Matrix.toLin' (f.mapMatrix (R g))
  map_one' := by rw [map_one, map_one, Matrix.toLin'_one]; rfl
  map_mul' x y := by rw [map_mul, map_mul, Matrix.toLin'_mul]; rfl

omit [CharZero F] in
lemma act_e {k : Type} [CommRing k] (f : PowerSeries F →+* k) (R : Rep G F)
    (g : G) (j : Slot) (i : Ix) : act f R g (e j) i = f (R g i (idx j)) := by
  change (Matrix.toLin' (f.mapMatrix (R g)) (Pi.single (idx j) 1)) i = _
  rw [Matrix.toLin'_apply, Matrix.mulVec_single, show MulOpposite.op (1 : k) = 1 from rfl,
      one_smul]
  rfl

def CorranPicantin21 (p : Braid ≃ G) (g : Fin 4 → G) : Prop :=
  p Braid.one = 1 ∧ (∀ x y, p (Braid.mul x y) = p x * p y) ∧
  ∀ i, p (Braid.ofWord [(i,true)]) = g i

/-- 'braid x p' includes the identification of the projected reflection. -/
def CorranLeeLee221 (braid : G → Mirror → Prop) (g : Fin 4 → G) : Prop :=
  ∀ i, braid (g i) (gen i)

def Marin22 (R : Rep G F) (braid : G → Mirror → Prop) : Prop :=
  ∀ x p, braid x p → ∀ a b, conj p (mirror a) = mirror b →
    act (PowerSeries.constantCoeff F) R x (e a) = e b

def HalfTurn (braid meridian : G → Mirror → Prop) : Prop :=
  ∀ x p, braid x p → meridian (x*x) p

/-- Statement of Proposition 2.1, for reference only. The two sets are the
    image of the holonomy Lie algebra and the Lie algebra of the Zariski
    closure of the pure image. The coefficient embedding and the inclusion
    into an algebraic closure are explicit. -/
def irreducible {k : Type} [Field k] (U : Set (Mat k)) : Prop :=
  ∀ W : Submodule k (Vec k), (∀ A ∈ U, ∀ x ∈ W, Matrix.toLin' A x ∈ W) →
    W = ⊥ ∨ W = ⊤

def Marin21 {kbar : Type} [Field kbar] (ι : F →+* K) (j : K →+* kbar)
    (rho : Set (Mat F)) (pureImage : Set (Mat K)) (lieClosure : Submodule K (Mat K)) : Prop :=
  (irreducible rho ↔ irreducible pureImage) ∧
  (irreducible pureImage → irreducible (j.mapMatrix '' pureImage)) ∧
  Submodule.span K (ι.mapMatrix '' rho) ≤ lieClosure

/-- First jet from the proof, restricted to the mirror's own column. -/
def Marin21Proof (R : Rep G F) (meridian : G → Mirror → Prop) (m : F) : Prop :=
  ∀ x a, meridian x (mirror a) → ∀ i,
    PowerSeries.coeff F 1 (R x i (idx a)) = 2*m * (e a : Vec F) i

def eigen (L q r : K) (i : Ix) := if i = 0 then L else if i.val < 5 then -r else q

def Spectrum (S : Module.End K (Vec K)) (L q r : K) : Prop :=
  ∃ b : Basis Ix K (Vec K), ∀ i, S (b i) = eigen L q r i • b i

def interacts (p : Mirror) : Prop :=
  ∃ x, conj p x ≠ x ∧ ∃ y, conj y x = p

def kc (p : Mirror) : ℕ :=
  (Finset.univ.filter (fun x : Mirror => conj p x ≠ x)).card / 2

lemma countS : kc (gen 0) = 4 := by decide +kernel

def Marin61iv (f : PowerSeries F →+* K) (R : Rep G F) (braid : G → Mirror → Prop)
    (m : F) : Prop :=
  ∀ x p, braid x p → interacts p → kc p = 4 → m ≠ 1 →
    Spectrum (act f R x) (f (exponential m)) (f (exponential 1)) (f (exponential (-1)))

/- Alternative inputs subsumed by 6.1(4). J and H denote ρ(s) and ρ(t_H)
   in mirror coordinates. These two predicates are NOT needed below. -/
def Marin23 (f : PowerSeries F →+* K) (R : Rep G F) (braid : G → Mirror → Prop)
    (J H : Mirror → Mat F) : Prop :=
  ∀ x p, braid x p → ∃ U : (Mat K)ˣ,
    f.mapMatrix (R x) = U.val * f.mapMatrix
      (Matrix.of fun i j => PowerSeries.mk fun n =>
        (J p * (H p)^n) i j / (n.factorial : F)) * (U⁻¹).val

def eig (T : Module.End F (Vec F)) (a : F) : Submodule F (Vec F) :=
  LinearMap.ker (T - a • (1 : Module.End F (Vec F)))

/-- Prop. 4.5 in the split setting. The kernel comparisons are recorded
    only off the collision m = -1 (see Sources.md). -/
def Marin45 (m : F) (J H : Mirror → Module.End F (Vec F)) : Prop :=
  ∀ p, interacts p →
    ((∃ (b : Basis Ix F (Vec F)) (a : Ix → F), ∀ i, H p (b i) = a i • b i) ↔ m ≠ 1) ∧
    (m ≠ 1 →
      (∀ a, eig (H p) a ≠ ⊥ ↔ a = m ∨ a = 1 ∨ a = -1) ∧
      (m ≠ -1 → eig (J p) 1 = eig (H p) m ⊔ eig (H p) 1 ∧
        Disjoint (eig (H p) m) (eig (H p) 1) ∧
        eig (J p) (-1) = eig (H p) (-1)))

lemma witnessS : interacts (gen 0) := ⟨(1,0), by decide, (2,0), by decide⟩

def D (g : Fin 4 → G) := g 2 * g 1
def delta (g : Fin 4 → G) := D g * g 0 * D g * g 0
def word (g : Fin 4 → G) : Slot → G
  | v => 1
  | X i => g i.succ
  | A i => g 0 * g i.succ
  | Slot.P => D g
  | Q => (D g)⁻¹

structure Laws (g : Fin 4 → G) : Prop where
  braid : ∀ i : Fin 3, g 0 * g i.succ * g 0 = g i.succ * g 0 * g i.succ
  pair : ∀ i : Fin 3, g i.succ * g (i-1).succ = D g

open Braid in
lemma laws {p : Braid ≃ G} {g : Fin 4 → G} (cp : CorranPicantin21 p g) : Laws g := by
    have prod (i j : Fin 4) : p (ofWord [(i,true),(j,true)]) = g i * g j :=
      (cp.2.1 (ofWord [(i,true)]) (ofWord [(j,true)])).trans
        (by rw [cp.2.2, cp.2.2])
    constructor
    · intro i
      have tr (a b : Fin 4) :
          p (ofWord [(a,true),(b,true),(a,true)]) = g a * g b * g a :=
        (cp.2.1 (ofWord [(a,true),(b,true)]) (ofWord [(a,true)])).trans
          (by rw [prod, cp.2.2])
      rw [← tr, ← tr, ofWord_rel (.braid _ (Fin.succ_ne_zero i))]
    · intro i
      unfold D
      rw [← prod, ← prod]
      fin_cases i
      · exact congrArg p (ofWord_rel .eqTV).symm
      · rfl
      · exact congrArg p (ofWord_rel .eqVU).symm
end
end Marin.Rigidity

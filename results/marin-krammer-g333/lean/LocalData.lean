import Labels
import Blocks

/- The lifted S-line fixes the sign and
   normalization of the square jet without a based-meridian convention. -/
namespace Marin.Rigidity
open Module Slot Labels
open Explicit (Ix exponential Mat)
noncomputable section
set_option maxHeartbeats 1200000
variable {G F K : Type} [Group G] [Field F] [CharZero F] [Field K]
local notation "cc" => PowerSeries.constantCoeff F
local notation "A₀" => PowerSeries F
local notation "id₀" => RingHom.id (PowerSeries F)

def onGenerators (g : Fin 4 → G) (x : G) (p : Mirror) :=
  ∃ i, x = g i ∧ p = gen i
def squares (g : Fin 4 → G) (x : G) (p : Mirror) :=
  ∃ i, x = g i * g i ∧ p = gen i

structure LocalData (R : Rep G F) (g : Fin 4 → G) (m : F) (f : A₀ →+* K) : Prop where
  reduction : ∀ i a, act cc R (g i) (e a) = e (permute i a)
  line : ∃ w : Vec A₀, cc ∘ w = e v ∧
    act f R (g 0) (f ∘ w) = f (exponential m) • (f ∘ w) ∧
    ∀ z, ∃ c : K, defect (act f R (g 0)) (f (exponential 1 - exponential (-1))) z =
      c • (f ∘ w)

variable {R : Rep G F} {g : Fin 4 → G} {m : F} {f : PowerSeries F →+* K}

omit [CharZero F] in
lemma baseChange {k : Type} [CommRing k] (l : A₀ →+* k) (R : Rep G F)
    (x : G) (w : Vec A₀) : l ∘ act id₀ R x w = act l R x (l ∘ w) := by
  funext i
  exact l.map_mulVec (R x) w i

omit [CharZero F] in
lemma map_e {k : Type} [CommRing k] (l : A₀ →+* k) (a) :
    l ∘ (e a : Vec A₀) = e a := by
  funext i
  simp [e, Pi.single_apply, apply_ite l]

lemma columnJet (hf : Function.Injective f) {x : G} {a : Slot} {w : Vec A₀}
    (hw : cc ∘ w = e a) (ev : act f R x (f ∘ w) = f (exponential m) • (f ∘ w))
    (sq : ∀ b, act cc R (x*x) (e b) = e b) (i : Ix) :
    PowerSeries.coeff F 1 (R (x*x) i (idx a)) = 2*m * (e a : Vec F) i := by
  have eig : act id₀ R (x*x) w = (exponential m * exponential m) • w := by
    funext j
    apply hf
    rw [← Function.comp_apply (f := f), baseChange, map_mul, End.mul_apply, ev,
        map_smul, ev, smul_smul]
    simp [Function.comp_apply]
  have c (j) : cc (w j) = (e a : Vec F) j := congrFun hw j
  have row (j : Ix) : cc (R (x*x) i j) = if j = i then 1 else 0 := by
    have h := congrFun (sq (slot j)) i
    rw [act_e, show idx (slot j) = j from numbering.left_inv j] at h
    simpa [e, Pi.single_apply, numbering.left_inv, show idx (slot j) = j from numbering.left_inv j,
      eq_comm] using h
  have t := congrArg (PowerSeries.coeff F 1) (congrFun eig i)
  change PowerSeries.coeff F 1 (∑ j, R (x*x) i j * w j) =
    PowerSeries.coeff F 1 (exponential m * exponential m * w i) at t
  simp only [map_sum, PowerSeries.coeff_one_mul, row, c, exp0, exp1, Finset.sum_add_distrib] at t
  simp [e, Pi.single_apply, ite_mul, mul_ite] at t
  simp only [e, Pi.single_apply]
  rw [map_mul]
  simp only [exp0, mul_one, add_left_inj] at t
  rw [t]; split <;> ring

lemma localSpectrum (hf : Function.Injective f) (hm : m ≠ 1)
    (d : LocalData R g m f) :
    Spectrum (act f R (g 0)) (f (exponential m)) (f (exponential 1)) (f (exponential (-1))) := by
  obtain ⟨w, hw, ev, ran⟩ := d.line
  let y : Slot → Vec A₀ := fun j => match j with
    | v => w
    | A i => act id₀ R (g 0) (e (X i))
    | Q => act id₀ R (g 0) (e Slot.P)
    | j => e j
  have red (j : Slot) : cc ∘ y j = e j := by
    cases j with
    | v => exact hw
    | X i => exact map_e cc _
    | P => exact map_e cc _
    | A i =>
      simp only [y, baseChange, map_e, d.reduction]
      rw [show permute 0 (X i) = A i by revert i; decide +kernel]
    | Q =>
      simp only [y, baseChange, map_e, d.reduction]
      rfl
  let N : Mat A₀ := Matrix.of fun i j => y (slot j) i
  have un : IsUnit N := by
    apply unitLift (F := F) one_ne_zero
    ext i j
    change cc (y (slot j) i) = _
    rw [← Function.comp_apply (f := cc), red, one_smul]
    simp [e, Pi.single_apply, Matrix.one_apply, show idx (slot j) = j from numbering.left_inv j]
  obtain ⟨B,hB⟩ := unitBasis _ (un.map f.mapMatrix)
  have be (j) : B j = f ∘ y j := by
    funext i
    rw [hB]
    change f (y (slot (idx j)) i) = _
    rw [show slot (idx j) = j from numbering.right_inv j]; rfl
  have bv : B v = f ∘ w := be v
  obtain ⟨qr,_,nd⟩ := phases m hm f hf
  have sep : f (exponential 1) + f (exponential (-1)) ≠ 0 := by
    rw [← map_add, ← map_zero f]
    apply hf.ne
    intro h
    have := congrArg cc h
    norm_num [exp0] at this
  rw [← bv] at ev ran
  rw [map_sub] at ran
  refine blocks _ _ _ _ qr sep nd B ev ?_ ran
  intro i
  have pair : y (right i) = act id₀ R (g 0) (y (left i)) := by fin_cases i <;> rfl
  rw [be, be, pair, baseChange]

end
end Marin.Rigidity

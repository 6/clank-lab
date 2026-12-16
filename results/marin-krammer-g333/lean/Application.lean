import Slide

/- The complex and Laurent series specialization. -/
namespace Marin.Paths
open CategoryTheory Rigidity
open Explicit (Mat)
noncomputable section
set_option maxHeartbeats 1300000

def cubic : Root where
  ω := (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2
  cube := by
    have e : (Real.sqrt 3 : ℂ)^2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
    generalize hx : (Real.sqrt 3 : ℂ) * Complex.I = x
    have q : x^2 = -3 := by rw [← hx,mul_pow,e,Complex.I_sq]; ring
    linear_combination ((x-3)/8) * q
  prim := by
    intro h
    have k := congrArg Complex.re h
    norm_num [Complex.div_re] at k

attribute [local instance] Path.Homotopic.setoid
variable {r : Root}

lemma positive (r : Root) : PositiveS (generator r 0) := by
  let d : good r := ⟨std,standard r⟩
  obtain ⟨p,hp⟩ := slide d
  let P := FundamentalGroupoid.fromPath (X := TopCat.of (Y r)) ⟦p⟧
  let A := FundamentalGroupoid.fromPath (X := TopCat.of (Y r)) ⟦circle d⟧
  have sq : A ≫ P = P ≫ (generator r 0).hom := Quotient.sound hp
  refine ⟨d,p.symm,?_⟩
  change (generator r 0).hom ≫ Groupoid.inv P = Groupoid.inv P ≫ A
  apply (cancel_mono P).mp
  rw [Category.assoc,Groupoid.inv_comp,Category.comp_id,Category.assoc,sq,← Category.assoc,
    Groupoid.inv_comp,Category.id_comp]

def series := algebraMap (PowerSeries ℂ) (LaurentSeries ℂ)

def transport (T : Flat r ℂ) : Rep (B r) ℂ := (monodromy T).exists.choose

lemma transport_spec (T : Flat r ℂ) : Realizes T (transport T) :=
  (monodromy T).exists.choose_spec

def J (p : Mirror) : Mat ℂ := Matrix.of fun i j =>
  e (Labels.lookup (conj p (mirror (slot j)))) i

lemma J_zero : J (gen 0) = permutation ℂ 0 := by
  ext i j
  change e _ _ = e (Labels.permute 0 (slot j)) i
  rw [← Labels.action]
  rw [show ∀ a, Labels.lookup (mirror a) = a from Labels.labels.left_inv]

def local23 (T : Flat r ℂ) (m : ℂ) :=
  Marin23 series (transport T) (fun x p => p = gen 0 ∧ PositiveS x) J (residues m)

lemma atS_of_local23 {T : Flat r ℂ} {m : ℂ} (h : local23 T m) : AtS T m series := by
  have loc := h (generator r 0) (gen 0) ⟨rfl,positive r⟩
  rw [J_zero,at_zero,generator,transport_spec T,Flat.value,closing,closing,one_mul] at loc
  exact loc

theorem application {m : ℂ} (hm : ∀ z : ℚ, m ≠ z)
    (q : Braid →* B cubic) (sur : Function.Surjective q) (s : PositiveS (q (generators 0)))
    (T : Flat cubic ℂ) (loc : local23 T m) (ode : OnCircle cubic T (residues m)) :
    Function.Injective (fun b => series.mapMatrix (transport T b)) :=
  faithful (of_positive q sur s) (transport_spec T) hm
    (show Function.Injective series from IsFractionRing.injective _ _)
    (atS_of_local23 loc) ode (at_zero m)

#print axioms positive
#print axioms atS_of_local23
#print axioms application
end
end Marin.Paths

import Polygon
import Covariance
import Application

/- The remaining path hypothesis is that the
   products of ArcFlow agree under relative homotopy. -/
namespace Marin.Paths
open Rigidity
open Explicit (Mat)
noncomputable section
set_option maxHeartbeats 1200000
local notation "A₀" => PowerSeries ℂ

variable {r : Root} {m : ℂ} {x y : X} {p : Path x y} {M : Mat A₀}

def Independent (r : Root) (m : ℂ) : Prop :=
  ∀ {x y : X} {p : Path x y} {M N}, Travel r (residues m) p M →
    Travel r (residues m) p N → M = N

lemma Travel.zero {H} (h : Travel r H p M) :
    (PowerSeries.constantCoeff ℂ).mapMatrix M = 1 := by
  induction h with
  | refl => exact map_one _
  | arc => exact reduction_flow _ _
  | join _ _ a b => rw [map_mul,b,a,mul_one]
  | hom _ _ a => exact a

lemma Travel.reflects (i) (h : Travel r (residues m) p M) :
    ∃ N, Travel r (residues m) (p.map (reflect r i).continuous) N ∧
      M * permutation _ i = permutation _ i * N := by
  induction h with
  | refl => exact ⟨1,.refl _,by simp⟩
  | arc a => exact ⟨_,.arc (arc_reflect r a i),flow_equiv r m a i⟩
  | join _ _ a b =>
    obtain ⟨U,hU,e⟩ := a
    obtain ⟨V,hV,f⟩ := b
    rw [Path.map_trans]
    exact ⟨V*U,.join hU hV,by rw [mul_assoc,e,← mul_assoc,f,mul_assoc]⟩
  | hom _ h a =>
    obtain ⟨U,hU,e⟩ := a
    exact ⟨U,.hom hU (h.map (reflect r i)),e⟩

def openValue (r : Root) (m : ℂ) (p : Path x y) := (travel_total r (residues m) p).choose

lemma computed (r : Root) (m : ℂ) (p : Path x y) :
    Travel r (residues m) p (openValue r m p) :=
  (travel_total r (residues m) p).choose_spec

def canonical (h : Independent r m) : Flat r ℂ where
  τ := openValue r m
  refl := h (computed _ _ _) (.refl _)
  trans p q := h (computed _ _ _) (.join (computed _ _ p) (computed _ _ q))
  hom e := h (.hom (computed _ _ _) e) (computed _ _ _)
  zero p := (computed _ _ p).zero
  equivariant i _ _ p := by
    obtain ⟨N,k,e⟩ := (computed r m p).reflects i
    rw [e,h k (computed _ _ _)]

theorem canonical_circle (h : Independent r m) : OnCircle r (canonical h) (residues m) :=
  circle_of_endpoint r _ _ (h (computed r m _) (.arc (full_arc r)))

theorem canonical_jet (h : Independent r m) :
    jetOne ((canonical h).τ (full r 0)) = (2:ℂ) • residueS m := by
  rw [first r (canonical_circle h),at_zero]

def halfFlow (r : Root) (m : ℂ) := flow (rate (residues m) (halfVelocity r)) 1

theorem canonical_half (h : Independent r m) : (canonical h).τ (half r 0) = halfFlow r m :=
  h (computed r m _) (.arc (half_arc r))

def HalfConjugate (r : Root) (m : ℂ) : Prop :=
  ∃ V : (Mat (LaurentSeries ℂ))ˣ,
    series.mapMatrix (permutation A₀ 0 * halfFlow r m) =
      V.val * series.mapMatrix (localS m) * (V⁻¹).val

theorem via_recursion (mark : Marked cubic) (hm : ∀ z : ℚ, m ≠ z)
    (h : Independent cubic m) (loc : HalfConjugate cubic m) :
    Function.Injective (fun b => series.mapMatrix (transport (canonical h) b)) := by
  have u : AtS (canonical h) m series := by
    rw [AtS,canonical_half]
    exact loc
  exact faithful mark (transport_spec _) hm
    (show Function.Injective series from IsFractionRing.injective _ _)
    u (canonical_circle h) (at_zero m)

#print axioms canonical_circle
#print axioms canonical_jet
#print axioms canonical_half
#print axioms via_recursion
end
end Marin.Paths

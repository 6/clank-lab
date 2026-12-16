import Application

/- BMR's punctured quotient and the two maps out of it. -/
namespace Marin.Paths
open CategoryTheory
noncomputable section
set_option maxHeartbeats 1200000

def NonzeroCoords (x : V) := x.1 ≠ 0 ∧ x.2.1 ≠ 0 ∧ x.2.2 ≠ 0
abbrev Sharp := {x : X // NonzeroCoords x.val}

variable (r : Root)
def sharpOrbit := Setoid.ker (fun x : Sharp => proj r x.val)
def Z := Quotient (sharpOrbit r)
instance : TopologicalSpace (Z r) := by unfold Z; infer_instance
def project : C(Sharp,Z r) := ⟨Quotient.mk (sharpOrbit r),continuous_quotient_mk'⟩
def fill : C(Z r,Y r) :=
  ⟨Quotient.lift (fun x : Sharp => proj r x.val) (fun _ _ h => h),
    ((proj r).continuous.comp continuous_subtype_val).quotient_lift _⟩

def fourDistinct (p : ℂ × V) : Prop :=
  p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2.1 ∧ p.1 ≠ p.2.2.2 ∧
  p.2.1 ≠ p.2.2.1 ∧ p.2.1 ≠ p.2.2.2 ∧ p.2.2.1 ≠ p.2.2.2
abbrev Conf := {p // fourDistinct p}
def forgetOrder (v : ℂ × V) : Set ℂ := {v.1,v.2.1,v.2.2.1,v.2.2.2}
def unordered := Setoid.ker (fun p : Conf => forgetOrder p.val)
def UConf := Quotient unordered
instance : TopologicalSpace UConf := by unfold UConf; infer_instance
def unorderedMap : C(Conf,UConf) := ⟨Quotient.mk unordered,continuous_quotient_mk'⟩

def cubes (x : V) : ℂ × V := (0,-x.1^3,-x.2.1^3,-x.2.2^3)
lemma cubes_ok (x : Sharp) : fourDistinct (cubes x.val.val) := by
  obtain ⟨⟨p,h⟩,h'⟩ := x
  rcases h' with ⟨a,b,c⟩
  simpa [fourDistinct,cubes,Regular,a,b,c] using h

def cubesSharp : C(Sharp,Conf) :=
  ⟨fun x => ⟨cubes x.val.val,cubes_ok x⟩,by unfold cubes; fun_prop⟩

lemma cubes_move (w : DeckWord) (x : X) :
    forgetOrder (cubes (move r w x).val) = forgetOrder (cubes x.val) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    refine Eq.trans ?_ ih
    change forgetOrder (cubes (actV r i (move r w x).val)) = _
    ext z
    cases i using Fin.cases <;>
      simp [actV,forgetOrder,cubes,mul_pow,inv_pow,phase_cube] <;> tauto

def cubeMap : C(Z r,UConf) := by
  let f := unorderedMap.comp cubesSharp
  have ok (x y : Sharp) (e : sharpOrbit r x y) : f x = f y := by
    apply Quotient.sound
    change forgetOrder (cubes x.val.val) = forgetOrder (cubes y.val.val)
    obtain ⟨w,hw⟩ := (fiber r x.val y.val).mp e
    rw [← hw,cubes_move]
  exact ⟨Quotient.lift f ok,f.continuous.quotient_lift ok⟩

def induced {M N : Type} [TopologicalSpace M] [TopologicalSpace N] (f : C(M,N)) (x : M) :
    FundamentalGroup M x →* FundamentalGroup N (f x) :=
  (FundamentalGroupoid.fundamentalGroupoidFunctor.map (TopCat.ofHom f)).mapAut _

end
end Marin.Paths

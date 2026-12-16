import Straighten

/- Identify the sharp half-halfExp by its image in B₄. -/
namespace Marin.Paths
open CategoryTheory
open Complex hiding I
open scoped unitInterval
noncomputable section
set_option maxHeartbeats 1600000

def halfExp (t : I) := exp (((t.val*Real.pi : ℝ) : ℂ) * Complex.I)
lemma halfExp_norm (t) : ‖halfExp t‖ = 1 := norm_exp_ofReal_mul_I _

def sharpAt (t : I) : Sharp := by
  have h := pair_ok 0 (halfExp_norm t)
  rw [initial_pair] at h
  refine ⟨⟨normal before (halfExp t),safe_normal cubic (before_good cubic)
    (halfExp_norm t).le (exp_ne_zero _)⟩,?_⟩
  simpa [cubes,NonzeroCoords] using And.intro h.1 (And.intro h.2.1 h.2.2.1)

def sharpBase := project cubic (sharpAt 0)
def sharpPath : Path sharpBase sharpBase :=
  ⟨⟨fun t => project cubic (sharpAt t),by
    apply (project cubic).continuous.comp
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    change Continuous (fun t => normal before (halfExp t))
    unfold normal halfExp
    fun_prop⟩,rfl,Quotient.sound (loop_end (⟨before,before_good cubic⟩ : good cubic))⟩

def fourBase := cubeMap cubic sharpBase

def sweep : C(I × I,UConf) :=
  ⟨fun u => unorderedMap ⟨pairAt u.1 (halfExp u.2),pair_ok _ (halfExp_norm _)⟩,by
    apply unorderedMap.continuous.comp
    unfold pairAt wing blendSq halfExp
    fun_prop⟩

lemma start_sweep (t : I) : sweep (0,t) = cubeMap cubic (sharpPath t) := by
  apply congrArg unorderedMap
  exact Subtype.ext (initial_pair _)

lemma fixed_edges (s t : I) (h : t ∈ ({0,1} : Set I)) :
    sweep (s,t) = cubeMap cubic (sharpPath t) := by
  rw [← start_sweep]
  apply congrArg unorderedMap
  apply Subtype.ext
  apply endpoints
  rcases h with h|h
  · rw [h]; simp [halfExp]
  · rw [show t = 1 from h]; simp [halfExp,exp_pi_mul_I]

def artinPath : Path fourBase fourBase :=
  ⟨⟨fun t => sweep (1,t),by fun_prop⟩,fixed_edges _ _ (by simp),
    (fixed_edges _ 1 (by simp)).trans (congrArg (cubeMap cubic) sharpPath.target)⟩

/-- The last two real points exchange by the positive adjacent Artin path. -/
theorem artin_formula (t : I) :
    ∃ p : Conf, unorderedMap p = artinPath t ∧
      p.val = (0,1,140-76*exp (((t.val*Real.pi : ℝ) : ℂ) * Complex.I),
        140+76*exp (((t.val*Real.pi : ℝ) : ℂ) * Complex.I)) :=
  ⟨⟨pairAt 1 (halfExp t),pair_ok _ (halfExp_norm _)⟩,rfl,final_pair _⟩

attribute [local instance] Path.Homotopic.setoid

def sharpS : FundamentalGroup (Z cubic) sharpBase :=
  FundamentalGroup.fromPath (X := TopCat.of (Z cubic)) ⟦sharpPath⟧
def xiThree : FundamentalGroup UConf fourBase :=
  FundamentalGroup.fromPath (X := TopCat.of UConf) ⟦artinPath⟧

theorem trace_three : induced (cubeMap cubic) sharpBase sharpS = xiThree := by
  have h : (sharpPath.map (cubeMap cubic).continuous).Homotopic artinPath :=
    ⟨{ toContinuousMap := sweep
       map_zero_left := start_sweep
       map_one_left := fun _ => rfl
       prop' := fixed_edges }⟩
  apply CategoryTheory.Aut.ext
  exact Quotient.sound h

#print axioms artin_formula
#print axioms trace_three
end
end Marin.Paths

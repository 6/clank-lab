import Artin

/- A particular path from the filled BMR base
   to the common base. The moving pair stays one unit from its centre. -/
namespace Marin.Paths
open CategoryTheory
open Complex hiding I
open scoped unitInterval
noncomputable section
set_option maxHeartbeats 1200000

def centre (s : I) : ℂ := ((5-3*s.val : ℝ) : ℂ)
def route (s : I) : V :=
  ((s.val : ℂ)-1,-halfExp s * centre s,-halfExp s)

lemma route_ok (s t : I) : Regular (normal (route s) (halfExp t)) := by
  let z := halfExp t
  let a := centre s
  let u := -halfExp s
  have hn : ‖z‖ = 1 := halfExp_norm _
  have hu : ‖u‖ = 1 := by rw [norm_neg,halfExp_norm]
  have ha : ‖a‖ = 5-3*s.val := by
    unfold a centre
    rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith [s.2.2])]
  have f : ‖(s.val : ℂ)-1‖ = 1-s.val := by
    rw [norm_sub_rev,← ofReal_one,← ofReal_sub,norm_real,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr s.2.2)]
  change Regular ((s.val : ℂ)-1,u*a-u*z,u*a+u*z)
  rw [← mul_sub,← mul_add]
  refine ⟨sep ?_,sep ?_,?_⟩
  · rw [norm_mul,hu,one_mul,f]
    linarith [norm_sub_norm_le a z,s.2.2]
  · rw [norm_mul,hu,one_mul,f,← sub_neg_eq_add]
    have h := norm_sub_norm_le a (-z)
    rw [norm_neg] at h
    linarith [s.2.2]
  · rw [mul_pow,mul_pow]
    exact (mul_right_inj' (pow_ne_zero 3 (show u ≠ 0 by intro e; simp [e] at hu))).not.mpr
      (apart hn.le (exp_ne_zero _) a (by linarith [s.2.2]))

def tube : C(I × I,Y cubic) :=
  ⟨fun x => proj cubic ⟨normal (route x.1) (halfExp x.2),route_ok _ _⟩,by
    apply (proj cubic).continuous.comp
    unfold normal route centre halfExp
    fun_prop⟩

lemma tube_zero (t) : tube (0,t) = fill cubic (sharpPath t) := by
  apply congrArg (proj cubic)
  apply Subtype.ext
  change normal (route 0) (halfExp t) = normal before (halfExp t)
  simp [route,before,centre,halfExp]

lemma tube_one (t) : tube (1,t) = down cubic (half cubic 0) (invariant cubic [0] base) t := by
  rw [← std_eq]
  apply congrArg (proj cubic)
  apply Subtype.ext
  change normal (route 1) (halfExp t) = normal std (halfExp t)
  norm_num [route,std,centre,halfExp,exp_pi_mul_I]

def access : Path (fill cubic sharpBase) (proj cubic base) :=
  ⟨⟨fun s => tube (s,0),by fun_prop⟩,tube_zero 0,(tube_one 0).trans (Path.source _)⟩

lemma access_slide :
    ((sharpPath.map (fill cubic).continuous).trans access).Homotopic
      (access.trans (down cubic (half cubic 0) (invariant cubic [0] base))) := by
  refine edges _ _ _ tube tube_zero tube_one (fun _ => rfl) ?_
  intro t
  symm
  apply (fiber cubic _ _).mpr
  refine ⟨[0],Subtype.ext ?_⟩
  change actV cubic 0 (normal (route t) (halfExp 0)) = normal (route t) (halfExp 1)
  simp [normal,actV,halfExp,exp_pi_mul_I,sub_eq_add_neg]

end
end Marin.Paths

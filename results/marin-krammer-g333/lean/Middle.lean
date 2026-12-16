import TurnLift

/- The middle exchange in the open right half-plane.
   Put the same phase on one root throughout the exchange. -/
namespace Marin.Paths
open CategoryTheory
open Complex hiding I
open scoped unitInterval
noncomputable section
attribute [local instance] Path.Homotopic.setoid

def middle (z : ℂ) := (65+63*z)/2
def branch (z : ℂ) := exp (log (middle z)/3)

lemma middle_bounds {z : ℂ} (h : ‖z‖ = 1) :
    0 < (middle z).re ∧ (middle z).re < 216 := by
  have e : (middle z).re = (65 + 63*z.re)/2 := by norm_num [middle,div_re]
  have a := abs_re_le_norm z
  rw [h,abs_le] at a
  rw [e]
  constructor <;> linarith

lemma branch_cube {z : ℂ} (hz : ‖z‖ = 1) : branch z ^ 3 = middle z := by
  have hn : middle z ≠ 0 := by
    intro h
    have a := (middle_bounds hz).1
    simp [h] at a
  rw [branch,← exp_nat_mul,show ((3:ℕ):ℂ)*(log (middle z)/3) = log (middle z) by push_cast; ring,
    exp_log hn]

lemma branch_ends : branch (-1) = 1 ∧ branch 1 = 4 := by
  constructor
  · rw [branch,show middle (-1) = 1 by norm_num [middle],log_one,zero_div,exp_zero]
  · have e : log (middle 1) = 3*log 4 := by
      rw [show middle 1 = (((4:ℝ)^3:ℝ):ℂ) by norm_num [middle],← ofReal_log (by positivity),
        Real.log_pow,ofReal_mul,ofReal_log (by norm_num)]
      norm_num
    rw [branch,e,show 3*log 4/3 = log 4 by ring,exp_log (by norm_num)]

lemma branch_cont (f : I → ℂ) (cont : Continuous f) (norm : ∀ t, ‖f t‖ = 1) :
    Continuous (fun t => branch (f t)) := by
  have a : Continuous (fun t => middle (f t)) := by unfold middle; fun_prop
  exact ((a.clog (fun t => Or.inl (middle_bounds (norm t)).1)).div_const _).cexp

def exchange (d z : ℂ) : V := (-d*branch (-z),-branch z,-6)

lemma exchange_cubes {d z : ℂ} (hd : d^3 = 1) (hz : ‖z‖ = 1) :
    cubes (exchange d z) = (0,middle (-z),middle z,216) := by
  norm_num [exchange,cubes,mul_pow,neg_pow,hd,branch_cube hz,branch_cube (show ‖-z‖ = 1 by simpa)]

lemma exchange_ok {d z : ℂ} (hd : d^3 = 1) (hz : ‖z‖ = 1) :
    Regular (exchange d z) ∧ NonzeroCoords (exchange d z) := by
  apply recoverSharp
  rw [exchange_cubes hd hz]
  have ok (w : ℂ) (hw : ‖w‖ = 1) : 0 ≠ middle w ∧ middle w ≠ 216 := by
    obtain ⟨a,b⟩ := middle_bounds hw
    constructor
    · intro e; simp [← e] at a
    · intro e; norm_num [e] at b
  obtain ⟨a,b⟩ := ok (-z) (by simpa)
  obtain ⟨c,e⟩ := ok z hz
  refine ⟨a,c,by norm_num,?_,b,e⟩
  intro h
  unfold middle at h
  have : z = 0 := by linear_combination -h / 63
  simp [this] at hz

def midLift {d : ℂ} (hd : d^3 = 1) : C(I,Sharp) :=
  ⟨fun t => ⟨⟨_,(exchange_ok hd (halfExp_norm t)).1⟩,(exchange_ok hd (halfExp_norm t)).2⟩,by
    have a := branch_cont halfExp (by unfold halfExp; fun_prop) halfExp_norm
    have b := branch_cont (fun t => -halfExp t) (by unfold halfExp; fun_prop)
      (fun t => by simp [halfExp_norm])
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    change Continuous (fun t => exchange d (halfExp t))
    exact (continuous_const.mul b).prodMk (a.neg.prodMk continuous_const)⟩

lemma mid_start {d : ℂ} (hd : d^3 = 1) : (midLift hd 0).val.val = (-d,-4,-6) := by
  change exchange d (halfExp 0) = _
  simp [exchange,halfExp,branch_ends.1,branch_ends.2]

lemma mid_end {d : ℂ} (hd : d^3 = 1) :
    project cubic (midLift hd 1) = project cubic (midLift hd 0) := by
  have k : (midLift hd 1).val.val = (-d*4,-1,-6) := by
    change exchange d (halfExp 1) = _
    simp [exchange,halfExp,exp_pi_mul_I,branch_ends.1,branch_ends.2]
  obtain ⟨i,hi⟩ := (roots cubic 1 d⁻¹).mp (by rw [inv_pow,hd,inv_one,one_pow])
  rw [mul_one] at hi
  symm
  apply Quotient.sound
  apply (fiber cubic _ _).mpr
  refine ⟨[i.succ],Subtype.ext ?_⟩
  change actV cubic i.succ (midLift hd 0).val.val = (midLift hd 1).val.val
  have nz : d ≠ 0 := by intro e; simp [e] at hd
  rw [mid_start,k]
  simp [actV,← hi,nz]

def middleLoop {d : ℂ} (hd : d^3 = 1) {y : Z cubic} (e : project cubic (midLift hd 0) = y) :
    Path y y :=
  ⟨(project cubic).comp (midLift hd),e,(mid_end hd).trans e⟩

lemma standard_mid : project cubic (midLift (one_pow 3 : (1:ℂ)^3 = 1) 0) = sharpBase := by
  apply congrArg (project cubic)
  exact Subtype.ext (Subtype.ext ((mid_start _).trans sharp_start.symm))

def xiTwoPath : Path fourBase fourBase := (middleLoop _ standard_mid).map (cubeMap cubic).continuous
def xiTwo := fourCls xiTwoPath

theorem xiTwo_formula (t : I) :
    ∃ p : Conf, unorderedMap p = xiTwoPath t ∧
      p.val = (0,(65-63*halfExp t)/2,(65+63*halfExp t)/2,216) := by
  refine ⟨cubesSharp (midLift (one_pow 3 : (1:ℂ)^3 = 1) t),rfl,?_⟩
  change cubes (exchange 1 (halfExp t)) = _
  rw [exchange_cubes (one_pow 3) (halfExp_norm t)]
  simp [middle,sub_eq_add_neg]

lemma midTrack : Track xiTwo 1 64 := by
  have h := fromFormula xiTwoPath 1 (fun t =>
    (0,(65-63*halfExp t)/2,(65+63*halfExp t)/2,216)) (by unfold halfExp; fun_prop) xiTwo_formula
  norm_num [halfExp,exp_pi_mul_I] at h
  exact h

lemma xiTwo_mem : xiTwo ∈ compareFour.range :=
  ⟨sharpCls (middleLoop _ standard_mid),rfl⟩

/-- Traverse the turn, exchange on the new sheet and return along the turn. -/
lemma back_conjugate_mem : turnA⁻¹*xiTwo*turnA ∈ compareFour.range := by
  let y := project cubic (turnLift 1)
  let a : Path sharpBase y :=
    ⟨(project cubic).comp turnLift,congrArg (project cubic) turn_start,rfl⟩
  have e : project cubic (midLift zeta_end 0) = y := by
    apply congrArg (project cubic)
    exact Subtype.ext (Subtype.ext (mid_start zeta_end))
  let b := middleLoop zeta_end e
  have h (t : I) : cubeMap cubic (b t) = xiTwoPath t := by
    obtain ⟨p,hp,g⟩ := xiTwo_formula t
    rw [← hp]
    apply congrArg unorderedMap
    apply Subtype.ext
    change cubes (exchange (zeta 1) (halfExp t)) = p.val
    rw [exchange_cubes zeta_end (halfExp_norm t),g]
    simp [middle,sub_eq_add_neg]
  refine ⟨sharpCls (a.trans (b.trans a.symm)),?_⟩
  have eq : (a.trans (b.trans a.symm)).map (cubeMap cubic).continuous =
      turnAPath.trans (xiTwoPath.trans turnAPath.symm) := by
    apply Path.ext
    funext t
    rw [Path.map_trans,Path.map_trans,← Path.map_symm,Path.trans_apply,Path.trans_apply]
    split
    · exact turn_image _
    · rw [Path.trans_apply,Path.trans_apply]
      split
      · exact h _
      · exact turn_image _
  change fourCls ((a.trans (b.trans a.symm)).map (cubeMap cubic).continuous) = _
  rw [eq]
  exact CategoryTheory.Aut.ext rfl

lemma conjugate_mem (ab : turnA*xiTwo*turnA*xiTwo = xiTwo*turnA*xiTwo*turnA) :
    turnA*xiTwo*turnA⁻¹ ∈ compareFour.range := by
  have eq : xiTwo⁻¹*(turnA⁻¹*xiTwo*turnA)*xiTwo = turnA*xiTwo*turnA⁻¹ := by
    calc
      _ = xiTwo⁻¹*turnA⁻¹*(xiTwo*turnA*xiTwo*turnA)*turnA⁻¹ := by group
      _ = _ := by rw [← ab]; group
  rw [← eq]
  exact compareFour.range.mul_mem
    (compareFour.range.mul_mem (compareFour.range.inv_mem xiTwo_mem) back_conjugate_mem) xiTwo_mem

#print axioms xiTwo_formula
#print axioms midTrack
#print axioms conjugate_mem
end
end Marin.Paths

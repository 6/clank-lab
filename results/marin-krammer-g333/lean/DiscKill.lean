import BMR

/-!
# The filled meridian and its marking

At the sharp basepoint represented by `(-1,-4,-6)`, the loop represented by
`(-exp(2πit),-4,-6)` becomes null after filling. Its image under the cubing
map is the cube of the loop `{0,exp(2πit),64,216}`.

In the convention of BMR.md, the adjacent positive half twist at the first
two real points has centre `1/2` and angle `πt`. Its square is that same
once-around loop. Thus the image of the filled meridian is `a^3` for
`a = ξ₁²` in the BMR translation.
-/

namespace Marin.Paths

open CategoryTheory
open Complex hiding I
open scoped unitInterval
noncomputable section
set_option maxHeartbeats 1200000

attribute [local instance] Path.Homotopic.setoid

private def loopClass {T : Type} [TopologicalSpace T] {b : T} (p : Path b b) :
    FundamentalGroup T b :=
  FundamentalGroup.fromPath (X := TopCat.of T) ⟦p⟧

private lemma class_eq {T : Type} [TopologicalSpace T] {b : T}
    {p q : Path b b} (h : p.Homotopic q) : loopClass p = loopClass q := by
  apply Aut.ext
  exact Quotient.sound h

private lemma induced_loopClass {T U : Type} [TopologicalSpace T] [TopologicalSpace U]
    (f : C(T,U)) {b : T} (p : Path b b) :
    induced f b (loopClass p) = loopClass (p.map f.continuous) := by
  apply Aut.ext
  rfl

private def clockPath (a b : ℝ) : Path a b :=
  ⟨⟨fun t => (1-t.val)*a+t.val*b, by fun_prop⟩, by simp, by simp⟩

private lemma shift_period {T : Type} {f : ℝ → T} (h : Function.Periodic f 1)
    (n : ℕ) (t : ℝ) : f (t+n) = f t := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, ← add_assoc, h, ih]

private def timedLoop {T : Type} [TopologicalSpace T] (f : C(ℝ,T)) {b : T}
    (h0 : f 0 = b) (h : Function.Periodic f 1) (n : ℕ) : Path b b :=
  ⟨⟨fun t => f (t.val*n), by fun_prop⟩, by simpa using h0, by
    simpa using (shift_period h n 0).trans h0⟩

private lemma timedLoop_add_one {T : Type} [TopologicalSpace T] (f : C(ℝ,T)) {b : T}
    (h0 : f 0 = b) (h : Function.Periodic f 1) (n : ℕ) :
    loopClass (timedLoop f h0 h (n+1)) =
      loopClass (timedLoop f h0 h 1) * loopClass (timedLoop f h0 h n) := by
  let p : Path (0 : ℝ) (↑(n+1) : ℝ) :=
    (clockPath 0 n).trans (clockPath n (↑(n+1) : ℝ))
  have hsplit (t : I) : f (p t) = ((timedLoop f h0 h n).trans (timedLoop f h0 h 1)) t := by
    unfold p
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs
    · change f ((1-2*t.val)*0 + (2*t.val)*n) = f ((2*t.val)*n)
      simp
    · change f ((1-(2*t.val-1))*n + (2*t.val-1)*(↑(n+1) : ℝ)) =
        f ((2*t.val-1)*(1 : ℕ))
      rw [Nat.cast_succ, show (1-(2*t.val-1))*(n : ℝ) +
        (2*t.val-1)*((n : ℝ)+1) = (2*t.val-1)+n by ring, shift_period h]
      simp
  rw [← show loopClass ((timedLoop f h0 h n).trans (timedLoop f h0 h 1)) =
      loopClass (timedLoop f h0 h 1) * loopClass (timedLoop f h0 h n) by
    apply Aut.ext
    rfl]
  apply class_eq
  refine ⟨{
    toContinuousMap := ⟨fun u => f ((1-u.1.val)*(u.2.val*(↑(n+1) : ℝ)) +
      u.1.val*p u.2), by fun_prop⟩
    map_zero_left := fun t => by simp [timedLoop]
    map_one_left := fun t => by simpa only [show (1 : I).val = (1 : ℝ) from rfl, sub_self, zero_mul,
      one_mul, zero_add] using hsplit t
    prop' := ?_ }⟩
  intro s t ht
  rcases ht with ht | ht
  · change t = 0 at ht
    subst t
    simp [timedLoop, Path.source p]
  · change t = 1 at ht
    subst t
    change f ((1-s.val)*(1*(↑(n+1) : ℝ))+s.val*p 1) = f (1*(↑(n+1) : ℝ))
    simp only [one_mul, Path.target p]
    congr 1
    ring

private lemma timedLoop_pow {T : Type} [TopologicalSpace T] (f : C(ℝ,T)) {b : T}
    (h0 : f 0 = b) (h : Function.Periodic f 1) (n : ℕ) :
    loopClass (timedLoop f h0 h n) = loopClass (timedLoop f h0 h 1)^n := by
  induction n with
  | zero =>
    rw [pow_zero]
    congr 1
    ext t
    simpa [timedLoop] using h0
  | succ n ih => rw [timedLoop_add_one, ih, pow_succ']

private def rotation (t : ℝ) : ℂ := exp (((2*Real.pi*t : ℝ) : ℂ) * Complex.I)

private lemma rotation_norm (t : ℝ) : ‖rotation t‖ = 1 := norm_exp_ofReal_mul_I _
private lemma rotation_zero : rotation 0 = 1 := by simp [rotation]

private lemma rotation_period : Function.Periodic rotation 1 := by
  intro t
  rw [rotation, show ((2*Real.pi*(t+1) : ℝ) : ℂ)*Complex.I =
    ((2*Real.pi*t : ℝ) : ℂ)*Complex.I + 2*↑Real.pi*Complex.I by push_cast; ring]
  rw [exp_add, exp_two_pi_mul_I, mul_one, rotation]

private lemma rotation_cube (t : ℝ) : rotation t ^ 3 = rotation (t*3) := by
  rw [rotation, ← exp_nat_mul, rotation]
  congr 1
  push_cast
  ring

private lemma disk_regular {z : ℂ} (hz : ‖z‖ ≤ 1) : Regular (-z,-4,-6) := by
  refine ⟨sep ?_,sep ?_,sep ?_⟩
  · change ‖-z‖ < ‖(-4 : ℂ)‖
    norm_num
    linarith
  · change ‖-z‖ < ‖(-6 : ℂ)‖
    norm_num
    linarith
  · norm_num

private def filledDisk : C({z : ℂ // ‖z‖ ≤ 1},Y cubic) :=
  ⟨fun z => proj cubic ⟨(-z.val,-4,-6),disk_regular z.property⟩, by
    apply (proj cubic).continuous.comp
    fun_prop⟩

private def sharpCircle (t : ℝ) : Sharp :=
  ⟨⟨(-rotation t,-4,-6), disk_regular (rotation_norm t).le⟩,
    by exact ⟨neg_ne_zero.mpr (exp_ne_zero _), by norm_num, by norm_num⟩⟩

private lemma sharpCircle_zero : sharpCircle 0 = sharpAt 0 := by
  apply Subtype.ext
  apply Subtype.ext
  change (-rotation 0,-4,-6) = normal before (halfExp 0)
  norm_num [rotation_zero, normal, before, halfExp]

private def meridianPath : Path sharpBase sharpBase :=
  ⟨⟨fun t => project cubic (sharpCircle t.val), by
    apply (project cubic).continuous.comp
    unfold sharpCircle rotation
    fun_prop⟩,
    by change project cubic (sharpCircle 0) = project cubic (sharpAt 0)
       rw [sharpCircle_zero],
    by change project cubic (sharpCircle 1) = project cubic (sharpAt 0)
       have h : sharpCircle 1 = sharpCircle 0 := by
         apply Subtype.ext
         apply Subtype.ext
         change (-rotation 1,-4,-6) = (-rotation 0,-4,-6)
         rw [show rotation 1 = rotation 0 by simpa using rotation_period 0]
       rw [h, sharpCircle_zero]⟩

private def meridianSweep (s : I) (z : ℂ) : ℂ := (1-(s.val : ℂ))*z+s.val

private lemma sweep_norm (s : I) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖meridianSweep s z‖ ≤ 1 := by
  have h : ‖1-(s.val : ℂ)‖ = 1-s.val := by
    rw [← ofReal_one, ← ofReal_sub, norm_real, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr s.property.2)]
  apply (norm_add_le _ _).trans
  rw [norm_mul, h, norm_real, Real.norm_eq_abs, abs_of_nonneg s.property.1]
  linarith [mul_le_of_le_one_right (sub_nonneg.mpr s.property.2) hz]

private lemma meridian_fills :
    (meridianPath.map (fill cubic).continuous).Homotopic (Path.refl _) := by
  refine ⟨{
    toContinuousMap :=
      ⟨fun u => filledDisk ⟨meridianSweep u.1 (rotation u.2.val),
        sweep_norm _ (rotation_norm _).le⟩, by
          apply filledDisk.continuous.comp
          unfold meridianSweep rotation
          fun_prop⟩
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    change filledDisk ⟨meridianSweep 0 (rotation t.val), sweep_norm _ (rotation_norm _).le⟩ =
      filledDisk ⟨rotation t.val, (rotation_norm _).le⟩
    exact congrArg filledDisk (Subtype.ext (by simp [meridianSweep]))
  · intro t
    change filledDisk ⟨meridianSweep 1 (rotation t.val), sweep_norm _ (rotation_norm _).le⟩ =
      fill cubic (project cubic (sharpAt 0))
    rw [← sharpCircle_zero]
    change filledDisk ⟨meridianSweep 1 (rotation t.val), sweep_norm _ (rotation_norm _).le⟩ =
      filledDisk ⟨rotation 0, (rotation_norm _).le⟩
    exact congrArg filledDisk (Subtype.ext (by simp [meridianSweep, rotation_zero]))
  · intro s t ht
    change filledDisk ⟨meridianSweep s (rotation t.val), sweep_norm _ (rotation_norm _).le⟩ =
      filledDisk ⟨rotation t.val, (rotation_norm _).le⟩
    apply congrArg filledDisk
    apply Subtype.ext
    have e : rotation t.val = 1 := by
      rcases ht with ht | ht
      · change t = 0 at ht
        subst t
        exact rotation_zero
      · change t = 1 at ht
        subst t
        simpa [rotation_zero] using rotation_period 0
    simp [e, meridianSweep]

private def twoPoints (s : I) (z : ℂ) : ℂ × V :=
  ((s.val : ℂ)*(1-z)/2, (s.val : ℂ)*(1-z)/2+z, 64, 216)

private lemma twoPoints_ok (s : I) {z : ℂ} (hz : ‖z‖ = 1) :
    fourDistinct (twoPoints s z) := by
  let a : ℂ := (s.val : ℂ)*(1-z)/2
  have ha : ‖a‖ ≤ 1 := by
    have hs : ‖(s.val : ℂ)‖ ≤ 1 := by
      simpa [Real.norm_eq_abs, abs_of_nonneg s.property.1] using s.property.2
    have hz' : ‖1-z‖ ≤ 2 := by
      have h := norm_sub_le (1 : ℂ) z
      norm_num [hz] at h
      exact h
    calc
      ‖a‖ = (‖(s.val : ℂ)‖*‖1-z‖)/2 := by norm_num [a, norm_div, norm_mul]
      _ ≤ 1*2/2 := div_le_div_of_nonneg_right
        (mul_le_mul hs hz' (norm_nonneg _) zero_le_one) (by norm_num)
      _ = 1 := by norm_num
  have hb : ‖a+z‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
  have hn : z ≠ 0 := by
    intro e
    simp [e] at hz
  change a ≠ a+z ∧ a ≠ 64 ∧ a ≠ 216 ∧ a+z ≠ 64 ∧ a+z ≠ 216 ∧ (64:ℂ) ≠ 216
  refine ⟨?_, ?_, ?_, ?_, ?_, by norm_num⟩
  · intro e
    exact hn (by linear_combination -e)
  · intro e; rw [e] at ha; norm_num at ha
  · intro e; rw [e] at ha; norm_num at ha
  · intro e; rw [e] at hb; norm_num at hb
  · intro e; rw [e] at hb; norm_num at hb

private def around : C(ℝ,UConf) :=
  ⟨fun t => unorderedMap ⟨twoPoints 0 (rotation t), twoPoints_ok 0 (rotation_norm t)⟩, by
    apply unorderedMap.continuous.comp
    unfold twoPoints rotation
    fun_prop⟩

private lemma around_period : Function.Periodic around 1 := by
  intro t
  apply congrArg unorderedMap
  exact Subtype.ext (congrArg (twoPoints 0) (rotation_period t))

private lemma around_base : around 0 = fourBase := by
  apply congrArg unorderedMap
  apply Subtype.ext
  change twoPoints 0 (rotation 0) = cubes (normal before (halfExp 0))
  norm_num [twoPoints, rotation_zero, cubes, normal, before, halfExp]

/-- One positive full turn of the second point about the fixed first point. -/
def turnAPath : Path fourBase fourBase := timedLoop around around_base around_period 1

/-- The based class of the once-around loop. -/
def turnA : FundamentalGroup UConf fourBase := loopClass turnAPath

/-- An ordered representative of the loop defining `turnA`. -/
theorem turnA_formula (t : I) :
    ∃ p : Conf,
      unorderedMap p = turnAPath t ∧
      p.val = (0, exp (((2*Real.pi*t.val : ℝ) : ℂ)*Complex.I),64,216) := by
  refine ⟨⟨twoPoints 0 (rotation (t.val*(↑(1 : ℕ) : ℝ))), twoPoints_ok 0 (rotation_norm _)⟩, rfl, ?_⟩
  simp [twoPoints, rotation]

/-- A loop killed by filling whose cubed configuration winds three positive turns. -/
theorem discKill : ∃ k,
    induced (cubeMap cubic) sharpBase k = turnA^3 ∧ induced (fill cubic) sharpBase k = 1 := by
  refine ⟨loopClass meridianPath, ?_, ?_⟩
  · unfold turnA turnAPath
    rw [← timedLoop_pow around around_base around_period]
    rw [induced_loopClass]
    congr 1
    ext t
    apply congrArg unorderedMap
    apply Subtype.ext
    change cubes (-rotation t.val,-4,-6) = twoPoints 0 (rotation (t.val*(↑(3 : ℕ) : ℝ)))
    simp [cubes, twoPoints]
    norm_num
    rw [← rotation_cube]
    ring
  · rw [induced_loopClass, class_eq meridian_fills]
    apply Aut.ext
    rfl

private def halfSpin (t : ℝ) : ℂ := exp (((t*Real.pi : ℝ) : ℂ)*Complex.I)

private lemma halfSpin_norm (t : ℝ) : ‖halfSpin t‖ = 1 := norm_exp_ofReal_mul_I _

private lemma halfSpin_zero : halfSpin 0 = 1 := by simp [halfSpin]

private lemma halfSpin_shift (t : ℝ) : halfSpin (t+1) = -halfSpin t := by
  rw [halfSpin, show (((t+1)*Real.pi : ℝ) : ℂ)*Complex.I =
    ((t*Real.pi : ℝ) : ℂ)*Complex.I + ↑Real.pi*Complex.I by push_cast; ring]
  rw [exp_add, exp_pi_mul_I, mul_neg_one, halfSpin]

private lemma halfSpin_double (t : ℝ) : halfSpin (t*2) = rotation t := by
  unfold halfSpin rotation
  congr 1
  push_cast
  ring

private def between : C(ℝ,UConf) :=
  ⟨fun t => unorderedMap ⟨twoPoints 1 (halfSpin t), twoPoints_ok 1 (halfSpin_norm t)⟩, by
    apply unorderedMap.continuous.comp
    unfold twoPoints halfSpin
    fun_prop⟩

private lemma twoPoints_one (z : ℂ) :
    twoPoints 1 z = ((1-z)/2, (1+z)/2,64,216) := by
  simp only [twoPoints, show (1 : I).val = (1 : ℝ) from rfl, ofReal_one, one_mul]
  congr 1
  congr 1
  ring

private lemma swap_pair (z : ℂ) :
    forgetOrder (twoPoints 1 (-z)) = forgetOrder (twoPoints 1 z) := by
  rw [twoPoints_one, twoPoints_one]
  rw [show (1 - -z)/2 = (1+z)/2 by ring, show (1 + -z)/2 = (1-z)/2 by ring]
  ext x
  simp [forgetOrder]
  tauto

private lemma between_period : Function.Periodic between 1 := by
  intro t
  apply Quotient.sound
  change forgetOrder (twoPoints 1 (halfSpin (t+1))) = forgetOrder (twoPoints 1 (halfSpin t))
  rw [halfSpin_shift, swap_pair]

private lemma between_base : between 0 = fourBase := by
  rw [← around_base]
  apply congrArg unorderedMap
  exact Subtype.ext (by simp [twoPoints, halfSpin_zero, rotation_zero])

/-- The positive adjacent half twist at `0,1` with the other points fixed. -/
def xiOnePath : Path fourBase fourBase := timedLoop between between_base between_period 1

/-- The class of the first positive adjacent Artin path. -/
def xiOne : FundamentalGroup UConf fourBase := loopClass xiOnePath

/-- An ordered representative exhibiting the centre and the sign of the exchange. -/
theorem xiOne_formula (t : I) :
    ∃ p : Conf, unorderedMap p = xiOnePath t ∧
      p.val = ((1-exp (((t.val*Real.pi : ℝ) : ℂ)*Complex.I))/2,
        (1+exp (((t.val*Real.pi : ℝ) : ℂ)*Complex.I))/2,64,216) := by
  refine ⟨⟨twoPoints 1 (halfSpin (t.val*(↑(1 : ℕ) : ℝ))), twoPoints_ok 1 (halfSpin_norm _)⟩, rfl, ?_⟩
  simpa only [Nat.cast_one, mul_one, halfSpin] using twoPoints_one (halfSpin t.val)

/-- The full turn around the fixed first point is the square of the positive half twist. -/
theorem turnA_eq_xiOne_sq : turnA = xiOne^2 := by
  unfold xiOne xiOnePath
  rw [← timedLoop_pow between between_base between_period]
  apply class_eq
  refine ⟨{
    toContinuousMap :=
      ⟨fun u => unorderedMap ⟨twoPoints u.1 (rotation u.2.val),
        twoPoints_ok _ (rotation_norm _)⟩, by
          apply unorderedMap.continuous.comp
          unfold twoPoints rotation
          fun_prop⟩
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · intro t
    apply congrArg unorderedMap
    apply Subtype.ext
    change twoPoints 0 (rotation t.val) = twoPoints 0 (rotation (t.val*(↑(1 : ℕ) : ℝ)))
    simp only [Nat.cast_one, mul_one]
  · intro t
    apply congrArg unorderedMap
    exact Subtype.ext (congrArg (twoPoints 1) (by simpa using (halfSpin_double t.val).symm))
  · intro s t ht
    apply congrArg unorderedMap
    apply Subtype.ext
    change twoPoints s (rotation t.val) = twoPoints 0 (rotation (t.val*(↑(1 : ℕ) : ℝ)))
    simp only [Nat.cast_one, mul_one]
    have e : rotation t.val = 1 := by
      rcases ht with ht | ht
      · change t = 0 at ht
        subst t
        exact rotation_zero
      · change t = 1 at ht
        subst t
        simpa [rotation_zero] using rotation_period 0
    simp [e, twoPoints]

#print axioms turnA_formula
#print axioms discKill
#print axioms xiOne_formula
#print axioms turnA_eq_xiOne_sq

end
end Marin.Paths

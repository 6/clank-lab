import Germs
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
We use √|Re d| in the tilted tangent and absorb the remaining vertical
displacement in the other chord. No division by a small component. -/
open Filter Complex Topology Graham.Axes
open scoped ComplexConjugate
noncomputable section
namespace Graham.Germs
variable {E : Subfield ℂ}

/-- The only field closure properties the chord constructions use. -/
structure Closed (E : Subfield ℂ) : Prop where
  i : I ∈ E
  star : ∀ {z}, z ∈ E → conj z ∈ E
  root : ∀ {x : ℝ}, (x : ℂ) ∈ E → (Real.sqrt x : ℂ) ∈ E

lemma Closed.real (e : Closed E) {z : ℂ} (h : z ∈ E) : (z.re : ℂ) ∈ E := by
  rw [show (z.re : ℂ) = (z + conj z)/2 by rw [add_conj]; push_cast; ring]
  exact E.div_mem (E.add_mem h (e.star h)) (by exact_mod_cast natCast_mem E 2)

lemma Closed.imag (e : Closed E) {z : ℂ} (h : z ∈ E) : (z.im : ℂ) ∈ E := by
  simpa using e.real (E.mul_mem h (E.neg_mem e.i))

def tip (b : ℝ) : ℂ := Real.sqrt (1-b^2) + b * I

lemma tip_limit {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun n => tip (f n)) atTop (𝓝 1) := by
  have t : Continuous tip := by unfold tip; fun_prop
  simpa [tip,Function.comp_def] using (t.tendsto 0).comp hf

lemma tip_unit (e : Closed E) {b : ℝ} (hb : (b:ℂ) ∈ E) (h : |b| < 1) :
    UnitIn E (tip b) := by
  constructor
  · refine E.add_mem (e.root ?_) (E.mul_mem hb e.i)
    push_cast
    exact E.sub_mem E.one_mem (pow_mem hb _)
  · have a := abs_lt.mp h
    have b2 : 0 ≤ 1-b^2 := by nlinarith
    have t : ‖tip b‖ ^ 2 = 1 := by
      rw [Complex.sq_norm,normSq_apply]
      simp [tip,← sq,Real.sq_sqrt b2]
    nlinarith [norm_nonneg (tip b)]

lemma chord (e : Closed E) (t : U E) (f : ℕ → ℝ)
    (hf : ∀ᶠ n in atTop, (f n : ℂ) ∈ E) (lf : Tendsto f atTop (𝓝 0)) :
    ∃ a b : U E, (p a - p b).val = val t * rep (fun n => f n * I) := by
  have small := (lf.div_const 2).abs.eventually
    (gt_mem_nhds (show |(0:ℝ)/2| < 1 by norm_num))
  have step : ∀ᶠ n in atTop, UnitIn E (tip (f n/2)) ∧ UnitIn E (tip (-(f n/2))) := by
    filter_upwards [small,hf] with n h k
    have m : ((f n/2:ℝ):ℂ) ∈ E := by
      push_cast
      exact E.div_mem k (by exact_mod_cast natCast_mem E 2)
    exact ⟨tip_unit e m h,tip_unit e (by rw [ofReal_neg]; exact E.neg_mem m) (by rwa [abs_neg])⟩
  have l : Tendsto (fun n => f n/2) atTop (𝓝 0) := by simpa using lf.div_const 2
  obtain ⟨a,ha⟩ := liftUnit _ (step.mono fun _ x => x.1) (tip_limit l)
  obtain ⟨b,hb⟩ := liftUnit _ (step.mono fun _ x => x.2) (tip_limit (by simpa using l.neg))
  refine ⟨t*a,t*b,?_⟩
  change val t * val a - 1 - (val t * val b - 1) = _
  rw [sub_sub_sub_cancel_right,← mul_sub,ha,hb]
  congr 1
  exact Germ.coe_eq.mpr (Eventually.of_forall fun n => by
    change tip (f n/2) - tip (-(f n/2)) = (f n:ℂ) * I
    simp only [tip,neg_sq]; push_cast; ring)

theorem generate (e : Closed E) (d : G E) :
    ∃ t s v u : U E, d = p t - p s + (p v - p u) := by
  obtain ⟨f,h,l,rfl'⟩ := d.property
  let a (n : ℕ) := Real.sqrt (f n).re
  let b (n : ℕ) := Real.sqrt (-(f n).re)
  let g (n : ℕ) := a n + b n
  let j (n : ℕ) := b n - a n
  let k (n : ℕ) := (f n).im - j n * Real.sqrt (1 - g n ^ 2)
  have lr : Tendsto (fun n => (f n).re) atTop (𝓝 0) := (continuous_re.tendsto _).comp l
  have li : Tendsto (fun n => (f n).im) atTop (𝓝 0) := (continuous_im.tendsto _).comp l
  have la : Tendsto a atTop (𝓝 0) := by simpa [a] using lr.sqrt
  have lb : Tendsto b atTop (𝓝 0) := by simpa [b] using lr.neg.sqrt
  have lg : Tendsto g atTop (𝓝 0) := by simpa [g] using la.add lb
  have lj : Tendsto j atTop (𝓝 0) := by simpa [j] using lb.sub la
  have lk : Tendsto k atTop (𝓝 0) := by
    simpa [k] using li.sub (lj.mul ((tendsto_const_nhds (x := (1:ℝ))).sub (lg.pow 2)).sqrt)
  have hjg : ∀ᶠ n in atTop, (j n:ℂ) ∈ E ∧ (g n:ℂ) ∈ E := by
    filter_upwards [h] with n hn
    have ha : (a n:ℂ) ∈ E := e.root (e.real hn)
    have hb : (b n:ℂ) ∈ E := e.root (by rw [ofReal_neg]; exact E.neg_mem (e.real hn))
    unfold j g
    push_cast
    exact ⟨E.sub_mem hb ha,E.add_mem ha hb⟩
  have hk : ∀ᶠ n in atTop, (k n:ℂ) ∈ E := by
    filter_upwards [h,hjg] with n hn x
    unfold k
    push_cast
    exact E.sub_mem (e.imag hn) (E.mul_mem x.1 (e.root (by
      push_cast; exact E.sub_mem E.one_mem (pow_mem x.2 2))))
  obtain ⟨r,hr⟩ := liftUnit (fun n => tip (g n)) (by
    filter_upwards [hjg,lg.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by simp))]
      with n x y
    exact tip_unit e x.2 y) (tip_limit lg)
  obtain ⟨t,s,ts⟩ := chord e r j (hjg.mono fun _ x => x.1) lj
  obtain ⟨v,u,vu⟩ := chord e 1 k hk lk
  refine ⟨t,s,v,u,Subtype.ext ?_⟩
  change d.val = (p t - p s).val + (p v - p u).val
  rw [ts,vu,hr,← rfl',show val (1 : U E) = 1 from rfl,one_mul]
  apply Germ.coe_eq.mpr
  refine Eventually.of_forall fun n => ?_
  change f n = tip (g n) * ((j n:ℂ)*I) + (k n:ℂ)*I
  have re : (f n).re = -(g n * j n) := by
    unfold g j a b
    rcases le_total 0 (f n).re with h'|h'
    · rw [Real.sqrt_eq_zero_of_nonpos (neg_nonpos.mpr h')]
      nlinarith [Real.sq_sqrt h']
    · rw [Real.sqrt_eq_zero_of_nonpos h']
      nlinarith [Real.sq_sqrt (neg_nonneg.mpr h')]
  apply Complex.ext <;> simp [tip,k] <;> linarith

#print axioms generate
end Graham.Germs

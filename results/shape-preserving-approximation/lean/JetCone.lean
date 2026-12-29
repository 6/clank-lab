import ErrorDistance
import LocalStage

/- Concrete normalized function space. Record all derivatives, including the first q
   primitives, in a countable product of uniform spaces. The compatibility equations
   are closed because they use integrals. -/
noncomputable section
open Set MeasureTheory TopologicalSpace
namespace KLPS

abbrev Tower := ℕ → CI

def extI (u : CI) : Fn := fun x => u (projIcc _ _ ends x)

lemma extI_cont (u : CI) : Continuous (extI u) := u.continuous.comp continuous_projIcc

@[simp] lemma extI_apply (u : CI) (x : ↥I) : extI u x = u x := by
  simp [extI, projIcc_of_mem ends x.property]

lemma extI_coord (j : ℕ) (x : ℝ) : Continuous fun a : Tower => extI (a j) x :=
  (continuous_eval_const (projIcc _ _ ends x)).comp (continuous_apply j)

def J (f : Fn) : Fn := fun x => ∫ t in (-1 : ℝ)..x, f t

lemma hasDeriv_J {f : Fn} (hf : Continuous f) (x : ℝ) : HasDerivAt (J f) (f x) x :=
  intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
    (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt

lemma J_coord (x : ℝ) : Continuous fun u : CI => J (extI u) x := by
  apply LipschitzWith.continuous (K := ⟨|x - (-1)|, abs_nonneg _⟩)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro u v
  rw [Real.dist_eq, J, J, ← intervalIntegral.integral_sub
    ((extI_cont u).intervalIntegrable _ _) ((extI_cont v).intervalIntegrable _ _)]
  rw [← Real.norm_eq_abs]
  apply (intervalIntegral.norm_integral_le_of_norm_le_const (C := dist u v) ?_).trans
  · change dist u v * |x - (-1)| ≤ |x - (-1)| * dist u v
    exact le_of_eq (mul_comm _ _)
  intro t _
  rw [← dist_eq_norm]
  exact ContinuousMap.dist_apply_le_dist (projIcc _ _ ends t)

def radius : ℝ := 1/32

def cone (q : ℕ) : Set Tower :=
  {a | (∀ (j : ℕ) (x : ↥I),
        extI (a j) x = extI (a j) (-1) + J (extI (a (j+1))) x) ∧
    (∀ j : ℕ, j < q → extI (a j) (-1) = 0) ∧
    (∀ x : ↥I, 0 ≤ extI (a q) x) ∧
    (∀ x : ↥I, |(x : ℝ)| ≤ radius → extI (a q) x = 0)}

lemma cone_closed (q : ℕ) : IsClosed (cone q) := by
  simp only [cone, ofPred_and, ofPred_forall]
  refine IsClosed.inter (isClosed_iInter fun j => isClosed_iInter fun x =>
    isClosed_eq (extI_coord j x) ((extI_coord j (-1)).add ((J_coord x).comp
      (continuous_apply (j+1))))) ?_
  refine IsClosed.inter (isClosed_iInter fun j => isClosed_iInter fun _ =>
    isClosed_eq (extI_coord j (-1)) continuous_const) ?_
  exact IsClosed.inter (isClosed_iInter fun x => isClosed_le continuous_const (extI_coord q x))
    (isClosed_iInter fun x => isClosed_iInter fun _ =>
      isClosed_eq (extI_coord q x) continuous_const)

abbrev Space (q : ℕ) := ↥(cone q)

instance (q : ℕ) : Nonempty (Space q) := ⟨⟨0, by simp [cone, J, extI]⟩⟩

instance (q : ℕ) : IsCompletelyMetrizableSpace (Space q) :=
  (cone_closed q).isCompletelyMetrizableSpace

variable {q : ℕ}

def curve (a : Space q) := extI (a.val 0)

lemma Space.step (a : Space q) (j : ℕ) (x : ℝ) (hx : x ∈ I) :
    HasDerivWithinAt (extI (a.val j)) (extI (a.val (j+1)) x) I x := by
  have h := (hasDeriv_J (extI_cont (a.val (j+1))) x).const_add (extI (a.val j) (-1))
  exact h.hasDerivWithinAt.congr (fun t ht => a.property.1 j ⟨t,ht⟩) (a.property.1 j ⟨x,hx⟩)

lemma Space.jet (a : Space q) (j : ℕ) : EqOn (D j (curve a)) (extI (a.val j)) I := by
  induction j with
  | zero => intro x _; simp [D, curve]
  | succ j ih =>
    intro x hx
    rw [D, iteratedDerivWithin_succ]
    exact ((a.step j x hx).congr ih (ih hx)).derivWithin (uniqueI _ hx)

lemma Space.smooth (a : Space q) : Smooth (curve a) := by
  intro n
  apply (contDiffOn_iff_continuousOn_differentiableOn_deriv (n := (n : ℕ∞)) uniqueI).mpr
  constructor
  · exact fun j _ => (extI_cont _).continuousOn.congr (a.jet j)
  · intro j _ x hx
    exact ((a.step j _ hx).congr (a.jet j) (a.jet j hx)).differentiableWithinAt

lemma Space.shape (a : Space q) : Shape q (curve a) := by
  intro x hx
  rw [a.jet q hx]
  exact a.property.2.2.1 ⟨x,hx⟩

lemma Space.flat (a : Space q) {x : ℝ} (hx : x ∈ I) (hx' : |x| ≤ radius) :
    D q (curve a) x = 0 := by
  rw [a.jet q hx]
  exact a.property.2.2.2 ⟨x,hx⟩ hx'

lemma Space.con_cont (n : ℕ) (hn : q < n) :
    Continuous (fun a : Space q => con q n (curve a)) :=
  con_continuous (F := @curve q) (u := fun a : Space q => a.val 0) hn (fun a x => extI_apply (a.val 0) x)
    ((continuous_apply 0).comp continuous_subtype_val)

lemma Space.free_cont (r n : ℕ) (hn : r < n) :
    Continuous (fun a : Space q => free r n (curve a)) :=
  free_continuous (u := fun a => a.val r) hn
    (fun a x => (a.jet r x.property).trans (extI_apply _ x))
    ((continuous_apply r).comp continuous_subtype_val)

theorem inputs_of_proxies {w : Fn} {B : ℕ → ℝ} (hw : Weight w)
    (hs : ∀ x ∈ I, w x ≠ 0 → |x| ≤ radius) (hB : ∀ r, 0 ≤ B r)
    (hd : DenseProxies w q B (@curve q)) : Inputs q (@curve q) (constants w q B) where
  smooth := Space.smooth
  shape := Space.shape
  coeff := constants_nonneg _ _ hB
  con_cont := Space.con_cont
  free_cont r n _ hn := Space.free_cont r n hn
  local_stage := local_stage_of_proxies hw hB Space.smooth (by
    intro a y hy
    by_cases h : w y = 0
    · rw [h, zero_mul]
    · rw [a.flat hy (hs _ hy h), mul_zero]) hd

theorem op9_of_proxies {w : Fn} {B : ℕ → ℝ} (hq : 0 < q) (hw : Weight w)
    (hs : ∀ x ∈ I, w x ≠ 0 → |x| ≤ radius) (hB : ∀ r, 0 ≤ B r)
    (hd : DenseProxies w q B (@curve q)) : OP9 q :=
  op9_of_inputs hq (inputs_of_proxies hw hs hB hd)

end KLPS

#print axioms KLPS.inputs_of_proxies
#print axioms KLPS.op9_of_proxies

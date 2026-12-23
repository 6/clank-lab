import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith

open Set
noncomputable section
namespace Baillon

/-- Trees before imposing either affine identities or commutation. -/
inductive X where
  | base
  | u (i : Bool) (x : X)
  | mix (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 1) (x y : X)

open X
instance : Nonempty X := ⟨base⟩
abbrev Test := X → ℝ

def cube : Set Test := {f | ∀ x, f x ∈ Icc 0 1}
theorem compact_cube : IsCompact cube := isCompact_pi_infinite fun _ => isCompact_Icc

structure Box where
  carrier : Set Test
  sub : carrier ⊆ cube
  closed : IsClosed carrier
  zero : (fun _ => 0) ∈ carrier

namespace Box

def top : Box := ⟨cube, Subset.rfl, compact_cube.isClosed, fun _ => ⟨le_rfl, zero_le_one⟩⟩

variable (P : Box)
theorem compact : IsCompact P.carrier := compact_cube.of_isClosed_subset P.closed P.sub

theorem maximum (x y : X) : ∃ f ∈ P.carrier, ∀ g ∈ P.carrier,
    |g x - g y| ≤ |f x - f y| := by
  have hc : Continuous (fun g : Test => |g x - g y|) :=
    ((continuous_apply x).sub (continuous_apply y)).abs
  obtain ⟨f,hf,hm⟩ := P.compact.exists_isMaxOn ⟨_, P.zero⟩ hc.continuousOn
  exact ⟨f,hf,fun _ hg => hm hg⟩

def d (x y : X) : ℝ :=
  let f := (P.maximum x y).choose
  |f x - f y|

theorem att (x y : X) : ∃ f ∈ P.carrier, |f x - f y| = P.d x y :=
  ⟨_,(P.maximum x y).choose_spec.1,rfl⟩

theorem lower {f : Test} (hf : f ∈ P.carrier) (x y : X) : |f x - f y| ≤ P.d x y :=
  (P.maximum x y).choose_spec.2 f hf

theorem upper {x y : X} {r : ℝ} (h : ∀ f ∈ P.carrier, |f x - f y| ≤ r) : P.d x y ≤ r := by
  obtain ⟨f,hf,e⟩ := P.att x y
  exact e ▸ h f hf

theorem nn (x y : X) : 0 ≤ P.d x y := abs_nonneg _
theorem one (x y : X) : P.d x y ≤ 1 := by
  apply P.upper
  intro f hf
  obtain ⟨hx,hx'⟩ := P.sub hf x
  obtain ⟨hy,hy'⟩ := P.sub hf y
  exact abs_le.mpr ⟨by linarith, by linarith⟩

@[simp] theorem self (x : X) : P.d x x = 0 := by simp [d]

theorem symm (x y : X) : P.d x y = P.d y x := by
  apply le_antisymm
  · exact P.upper fun _ h => (abs_sub_comm _ _).le.trans (P.lower h y x)
  · exact P.upper fun _ h => (abs_sub_comm _ _).le.trans (P.lower h x y)

theorem tri (x y z : X) : P.d x z ≤ P.d x y + P.d y z :=
  P.upper fun f h => (abs_sub_le (f x) (f y) (f z)).trans
    (add_le_add (P.lower h x y) (P.lower h y z))

def bary : Set Test := {f | ∀ a b ha hb h x y,
  f (mix a b ha hb h x y) = a * f x + b * f y}
def comm : Set Test := {f | ∀ i x, f (u i (u (!i) x)) = f (u (!i) (u i x))}
def lip : Set Test := {f | ∀ i x y, |f (u i x) - f (u i y)| ≤ P.d x y}

def step : Box where
  carrier := cube ∩ (bary ∩ (comm ∩ P.lip))
  sub := fun _ h => h.1
  closed := by
    refine compact_cube.isClosed.inter (IsClosed.inter ?_ (IsClosed.inter ?_ ?_))
    · unfold bary
      simp only [ofPred_forall]
      repeat' apply isClosed_iInter; intro
      apply isClosed_eq <;> fun_prop
    · unfold comm
      simp only [ofPred_forall]
      repeat' apply isClosed_iInter; intro
      apply isClosed_eq <;> fun_prop
    · unfold lip
      simp only [ofPred_forall]
      repeat' apply isClosed_iInter; intro
      apply isClosed_le <;> fun_prop
  zero := ⟨top.zero, fun _ _ _ _ _ _ _ => by simp, fun _ _ => rfl,
    fun i x y => by simpa using P.nn x y⟩

theorem mono {P Q : Box} (h : P.carrier ⊆ Q.carrier) (x y : X) : P.d x y ≤ Q.d x y :=
  P.upper fun _ hf => Q.lower (h hf) x y

theorem step_mono {P Q : Box} (h : P.carrier ⊆ Q.carrier) : P.step.carrier ⊆ Q.step.carrier :=
  fun _ hf => ⟨hf.1,hf.2.1,hf.2.2.1,fun i x y => (hf.2.2.2 i x y).trans (mono h x y)⟩

/-- The two invariants needed to extend a distance coordinate. -/
def Good : Prop :=
  (∀ i x y, P.d (u i x) (u i y) = P.d (u (!i) x) (u (!i) y)) ∧
  ∀ i x, P.d (u i x) (u (!i) x) = 1

theorem discrete {x y : X} (h : x ≠ y) : top.d x y = 1 := by
  classical
  let f : Test := fun z => if z = x then 1 else 0
  have hf : f ∈ top.carrier := by
    intro z
    simp only [f]; split <;> simp
  exact le_antisymm (top.one x y) (by simpa [f,h.symm] using top.lower hf x y)

theorem good_top : top.Good := by
  constructor
  · intro i x y
    by_cases h : x = y
    · subst y; simp
    rw [discrete (by simp [h] : u i x ≠ u i y), discrete (by simp [h] : u (!i) x ≠ u (!i) y)]
  · intro i x
    exact discrete (by cases i <;> simp)

variable (i : Bool) (p : X)

def bridge (y : X) : ℝ :=
  min 1 (⨅ z : X, P.d p (u (!i) z) + P.d (u i z) y)

theorem bridge_cube (y : X) : P.bridge i p y ∈ Icc 0 1 :=
  ⟨le_min zero_le_one (Real.iInf_nonneg fun _ => add_nonneg (P.nn _ _) (P.nn _ _)),
   min_le_left _ _⟩

theorem via (y z : X) : P.bridge i p y ≤ P.d p (u (!i) z) + P.d (u i z) y := by
  unfold bridge
  refine (min_le_right _ _).trans (ciInf_le ?_ z)
  exact ⟨0, by rintro _ ⟨w,rfl⟩; exact add_nonneg (P.nn _ _) (P.nn _ _)⟩

theorem bridge_tri (x y : X) : P.bridge i p x - P.bridge i p y ≤ P.d x y := by
  rw [sub_le_comm]
  unfold bridge
  refine le_min (sub_le_self _ (P.nn _ _) |>.trans (min_le_left _ _)) (le_ciInf fun z => ?_)
  have h := P.via i p x z
  unfold bridge at h
  have t := P.tri (u i z) y x
  rw [P.symm y x] at t
  linarith

theorem overlap (h : P.Good) (w : X) : P.bridge i p (u i w) = P.d p (u (!i) w) := by
  apply le_antisymm
  · simpa using P.via i p (u i w) w
  · refine le_min (P.one _ _) (le_ciInf fun z => ?_)
    rw [h.1 i z w]
    exact P.tri _ _ _

theorem gap (h : P.Good) : P.bridge i p p = 1 := by
  refine le_antisymm (P.bridge_cube i p p).2 (le_min le_rfl (le_ciInf fun z => ?_))
  rw [add_comm, ← h.2 i z]
  exact P.tri _ _ _

def test : Test
  | base => 0
  | u j x => if j = i then P.d p x else P.bridge i p x
  | mix a b _ _ _ x y => a * test x + b * test y

theorem test_cube : P.test i p ∈ cube := by
  intro x
  induction x with
  | base => simp [test]
  | u j x =>
    simp only [test]; split
    · exact ⟨P.nn _ _, P.one _ _⟩
    · exact P.bridge_cube _ _ _
  | mix a b ha hb h x y hx hy =>
    rw [test]
    exact ⟨add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1),
      (add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
        (mul_le_mul_of_nonneg_left hy.2 hb)).trans (by simpa using h.le)⟩

theorem admissible (h : P.Good) : P.test i p ∈ P.step.carrier := by
  refine ⟨P.test_cube i p, fun _ _ _ _ _ _ _ => rfl, ?_, ?_⟩
  · intro j x
    have e := P.overlap i p h x
    cases i <;> cases j <;> simp_all only [test, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false]
  · intro j x y
    simp only [test]
    split
    · rw [abs_le]
      constructor
      · have q := P.tri p x y; linarith
      · have q := P.tri p y x; rw [P.symm y x] at q; linarith
    · rw [abs_le]
      have q := P.bridge_tri i p y x
      rw [P.symm y x] at q
      exact ⟨by linarith, P.bridge_tri i p x y⟩

theorem copy (h : P.Good) (y : X) : P.step.d (u i p) (u i y) = P.d p y := by
  refine le_antisymm (P.step.upper fun _ hf => hf.2.2.2 i p y) ?_
  simpa [test,abs_of_nonneg (P.nn p y)] using
    P.step.lower (P.admissible i p h) (u i p) (u i y)

theorem good_step (h : P.Good) : P.step.Good := by
  constructor
  · intro j x y
    rw [P.copy j x h y, P.copy (!j) x h y]
  · intro j x
    apply le_antisymm (P.step.one _ _)
    have e := P.step.lower (P.admissible j x h) (u j x) (u (!j) x)
    have hn : (!j) ≠ j := by cases j <;> decide
    simpa [test,hn,P.gap j x h] using e

def level : ℕ → Box
  | 0 => top
  | n+1 => (level n).step

theorem good (n : ℕ) : (level n).Good := by
  induction n with
  | zero => exact good_top
  | succ n h => exact (level n).good_step h

theorem nested (n : ℕ) : (level (n+1)).carrier ⊆ (level n).carrier := by
  induction n with
  | zero => exact (level 1).sub
  | succ n h => exact step_mono h

def limit : Box where
  carrier := ⋂ n, (level n).carrier
  sub := fun _ h => (level 0).sub (mem_iInter.mp h 0)
  closed := isClosed_iInter fun n => (level n).closed
  zero := mem_iInter.mpr fun n => (level n).zero

theorem below (n : ℕ) : limit.carrier ⊆ (level n).carrier := iInter_subset _ n

/-- A uniform lower bound survives the intersection by compactness. -/
theorem persist (x y : X) (r : ℝ) (hr : ∀ n, r ≤ (level n).d x y) : r ≤ limit.d x y := by
  let C : Set Test := {f | r ≤ |f x - f y|}
  have hc : IsClosed C :=
    isClosed_le continuous_const ((continuous_apply x).sub (continuous_apply y)).abs
  let K := fun n => (level n).carrier ∩ C
  have hn : ∀ n, (K n).Nonempty := by
    intro n
    obtain ⟨f,hf,e⟩ := (level n).att x y
    exact ⟨f,hf,(hr n).trans e.ge⟩
  obtain ⟨f,hf⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun n _ h => ⟨nested n h.1,h.2⟩) hn ((level 0).compact.inter_right hc)
    (fun n => (level n).closed.inter hc)
  have ht := mem_iInter.mp hf
  exact (show r ≤ |f x - f y| from (ht 0).2).trans
    (limit.lower (mem_iInter.mpr fun n => (ht n).1) x y)

theorem copies (i : Bool) (x y : X) : limit.d (u i x) (u i y) = limit.d x y := by
  apply le_antisymm
  · apply persist
    intro n
    rw [← (level n).copy i x (good n) y]
    exact mono (below (n+1)) _ _
  · apply persist
    intro n
    have h := (level n).copy i x (good n) y
    exact (mono (below n) _ _).trans (h.ge.trans (mono (nested n) _ _))

theorem apart (i : Bool) (x : X) : limit.d (u i x) (u (!i) x) = 1 :=
  le_antisymm (limit.one _ _) (persist _ _ _ fun n => ((good n).2 i x).ge)

end Box

open Box
instance : CompactSpace limit.carrier := isCompact_iff_compactSpace.mp limit.compact

abbrev E := C(↥limit.carrier, ℝ)
def ev (x : X) : E := ⟨fun f => f.val x, (continuous_apply x).comp continuous_subtype_val⟩

theorem dist_ev (x y : X) : dist (ev x) (ev y) = limit.d x y := by
  apply le_antisymm
  · apply (ContinuousMap.dist_le (limit.nn _ _)).mpr
    intro f
    rw [Real.dist_eq]
    exact limit.lower f.property x y
  · apply limit.upper
    intro f hf
    have h := ContinuousMap.dist_apply_le_dist (f := ev x) (g := ev y) ⟨f,hf⟩
    rw [Real.dist_eq] at h
    exact h

theorem convex_range : Convex ℝ (range ev) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ a b ha hb hab
  refine ⟨mix a b ha hb hab x y, ?_⟩
  ext f
  exact (below 1 f.property).2.1 a b ha hb hab x y

theorem ev_comm (x : X) : ev (u true (u false x)) = ev (u false (u true x)) := by
  ext f
  exact (below 1 f.property).2.2.1 true x

/-- Descend each prefix to the image and extend it to the completion. -/
theorem extend_copy {Y : Type} [MetricSpace Y] [CompleteSpace Y] (e : X → Y)
    (hd : DenseRange e) (i : Bool) (he : ∀ x y, dist (e x) (e y) = limit.d x y) :
    ∃ f : Y → Y, Isometry f ∧ ∀ x, f (e x) = e (u i x) := by
  let rep (y : range e) := y.property.choose
  have rep_eq (y : range e) : e (rep y) = y.val := y.property.choose_spec
  let g (y : range e) := e (u i (rep y))
  have gi : Isometry g := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (e (u i (rep x))) (e (u i (rep y))) = dist x.val y.val
    rw [he, copies, ← he, rep_eq, rep_eq]
  have h : Dense (range e) := hd
  let f := h.extend g
  have hc : Continuous f := (h.uniformContinuous_extend gi.uniformContinuous).continuous
  have act (x : X) : f (e x) = e (u i x) := by
    let z : range e := ⟨e x,x,rfl⟩
    refine (h.extend_eq gi.continuous z).trans ?_
    apply dist_eq_zero.mp
    change dist (e (u i (rep z))) (e (u i x)) = 0
    rw [he, copies, ← he, rep_eq]
    exact dist_self _
  refine ⟨f,Isometry.of_dist_eq ?_,act⟩
  intro x y
  refine (hd.prodMap hd).induction_on
    (p := fun z => dist (f z.1) (f z.2) = dist z.1 z.2) (x,y)
    (isClosed_eq ((hc.comp continuous_fst).dist (hc.comp continuous_snd))
      (continuous_fst.dist continuous_snd)) ?_
  rintro ⟨a,b⟩
  change dist (f (e a)) (f (e b)) = dist (e a) (e b)
  rw [act, act, he, copies, he]

/-- A negative answer even for distance-preserving self-maps. -/
theorem baillon_counterexample :
    ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : NormedSpace ℝ V) (_ : CompleteSpace V)
      (K : Set V), K.Nonempty ∧ Bornology.IsBounded K ∧ IsClosed K ∧ Convex ℝ K ∧
      ∃ S T : K → K, Isometry S ∧ Isometry T ∧ Function.Commute S T ∧
        (∀ x, dist (S x) (T x) = 1) ∧
        ¬ ∃ x, dist x (S x) ≤ (1/3 : ℝ) ∧ dist x (T x) ≤ (1/3 : ℝ) := by
  let K := closure (range ev)
  let : CompleteSpace K := isClosed_closure.completeSpace_coe
  let e : X → K := fun x => ⟨ev x,subset_closure (mem_range_self _)⟩
  have hd : DenseRange e :=
    ((denseRange_inclusion_iff (subset_closure (s := range ev))).2 Subset.rfl).comp
      (rangeFactorization_surjective (f := ev)).denseRange (continuous_inclusion _)
  have he : ∀ x y, dist (e x) (e y) = limit.d x y := dist_ev
  have hb : Bornology.IsBounded (range ev) := by
    refine Metric.isBounded_iff.mpr ⟨1, ?_⟩
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    rw [dist_ev]
    exact limit.one _ _
  obtain ⟨S,hS,hs⟩ := extend_copy e hd true he
  obtain ⟨T,hT,ht⟩ := extend_copy e hd false he
  have gap : ∀ x, dist (S x) (T x) = 1 := by
    intro x
    refine hd.induction_on (p := fun z => dist (S z) (T z) = 1) x
      (isClosed_eq (hS.continuous.dist hT.continuous) continuous_const) ?_
    intro y
    rw [hs, ht, he]
    exact apart true y
  refine ⟨E, inferInstance, inferInstance, inferInstance, K, ⟨_, (e base).property⟩,
    hb.closure, isClosed_closure, convex_range.closure, S, T, hS, hT, ?_, gap, ?_⟩
  · intro x
    refine hd.induction_on (p := fun z => S (T z) = T (S z)) x
      (isClosed_eq (hS.continuous.comp hT.continuous) (hT.continuous.comp hS.continuous)) ?_
    intro y
    rw [ht, hs, hs, ht]
    exact Subtype.ext (ev_comm y)
  · rintro ⟨x,hx,hy⟩
    have h := dist_triangle (S x) x (T x)
    rw [gap, dist_comm (S x)] at h
    linarith

end Baillon
#print axioms Baillon.baillon_counterexample

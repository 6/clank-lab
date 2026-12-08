import Factors
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace FieldGap

variable {F R D T : Type} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype D] [Fintype T]

/-- Pairing a coefficient row with a homogeneous point. -/
def dot {L : Type} [CommSemiring L] (a x : D → L) : L := ∑ d, a d * x d

/-- Dvorak–Kolmogorov, equalityFarkas (finite indices, linearly ordered field).
The paper's vector equality and componentwise order are expanded here. -/
axiom dvorakKolmogorov_equalityFarkas {F D T : Type} [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [Fintype D] [Fintype T] (A : D → T → F) (b : D → F) :
  (∃ x : T → F, (∀ t, 0 ≤ x t) ∧ ∀ d, dot (A d) x = b d) ≠
  (∃ y : D → F, (∀ t, 0 ≤ dot (fun d => A d t) y) ∧ dot b y < 0)

theorem cone_dual (a : T → D → F) (b : D → F)
    (valid : ∀ y, (∀ t, 0 ≤ dot (a t) y) → 0 ≤ dot b y) :
    ∃ u : T → F, (∀ t, 0 ≤ u t) ∧ ∀ d, b d = ∑ t, u t * a t d := by
  classical
  have h := dvorakKolmogorov_equalityFarkas (fun d t => a t d) b
  have no : ¬ ∃ y : D → F, (∀ t, 0 ≤ dot (a t) y) ∧ dot b y < 0 :=
    fun ⟨y,hy,hb⟩ => (not_lt_of_ge (valid y hy)) hb
  have yes : ∃ x : T → F, (∀ t, 0 ≤ x t) ∧ ∀ d, dot (fun t => a t d) x = b d :=
    Classical.byContradiction (fun hx => h (propext ⟨fun e => (hx e).elim, fun e => (no e).elim⟩))
  obtain ⟨x,hx,eq⟩ := yes
  exact ⟨x,hx,fun d => by simpa [dot,mul_comm] using (eq d).symm⟩

/-- Evaluate a row with coefficients in F at a point of an ordered extension R. -/
def evalOver (φ : F →+* R) (a : D → F) (x : D → R) : R := dot (fun d => φ (a d)) x

theorem eval_identity (a x : D → F) : evalOver (RingHom.id F) a x = dot a x := rfl

theorem evaluate_combination (φ : F →+* R) (a : T → D → F) (u : T → F) (x : D → R) :
    evalOver φ (fun d => ∑ t, u t * a t d) x = ∑ t, φ (u t) * evalOver φ (a t) x := by
  simp_rw [evalOver, dot, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem eval_neg (φ : F →+* R) (a : D → F) (x : D → R) :
    evalOver φ (fun d => -a d) x = -evalOver φ a x := by
  simp [evalOver, dot, ← Finset.sum_neg_distrib]

theorem dot_scale (a x : D → F) (c : F) : dot a (fun d => c * x d) = c * dot a x := by
  simp only [dot,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _; ac_rfl

theorem dot_add (a x y : D → F) : dot a (fun d => x d + y d) = dot a x + dot a y := by
  simp [dot,mul_add,Finset.sum_add_distrib]

/-- A feasible normalized homogeneous rational system has a rational point
even when the supplied feasible point is real. Equalities may be paired rows. -/
theorem feasible_descent (φ : F →+* R) (mono : StrictMono φ)
    (a : T → D → F) (d : D → F) (x : D → R)
    (norm : evalOver φ d x = 1) (feas : ∀ t, 0 ≤ evalOver φ (a t) x) :
    ∃ y : D → F, dot d y = 1 ∧ ∀ t, 0 ≤ dot (a t) y := by
  classical
  by_contra none
  have neg_valid : ∀ y : D → F, (∀ t, 0 ≤ dot (a t) y) → 0 ≤ dot (fun i => -d i) y := by
    intro y hy
    have bound : dot d y ≤ 0 := by
      by_contra! pos
      apply none
      refine ⟨fun i => (dot d y)⁻¹ * y i, ?_, ?_⟩
      · rw [dot_scale,inv_mul_cancel₀ pos.ne']
      · intro t; rw [dot_scale]; exact mul_nonneg (inv_nonneg.mpr pos.le) (hy t)
    simpa [dot, ← Finset.sum_neg_distrib] using neg_nonneg.mpr bound
  obtain ⟨u,hu,he⟩ := cone_dual a _ neg_valid
  have eq : (fun i => -d i) = fun i => ∑ t, u t * a t i := funext he
  have ev := evaluate_combination φ a u x
  rw [←eq, eval_neg, norm] at ev
  have pos : 0 ≤ ∑ t, φ (u t) * evalOver φ (a t) x :=
    Finset.sum_nonneg (fun t _ => mul_nonneg (by simpa using mono.monotone (hu t)) (feas t))
  linarith

end FieldGap

import Challenge
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Data.Matrix.Basis

namespace Width

/-- Functions from assignments of the variables to matrices. -/
abbrev GM (n : ℕ) := (ℕ → Challenge.MatrixN n) → Challenge.MatrixN n

/-- One more than the largest variable index occurring in `p`. -/
def Poly.bound {K : Type} : Poly K → ℕ
  | .const _ => 0
  | .var i => i + 1
  | .add p q => max p.bound q.bound
  | .mul p q => max p.bound q.bound

/-- Evaluation only reads variables below `p.bound`. -/
theorem eval_congr {K : Type} [Zero K] [One K] [Add K] [Mul K] {n : ℕ} (p : Poly K)
    {x y : ℕ → Mat K n} (h : ∀ i, i < p.bound → x i = y i) : eval x p = eval y p := by
  induction p with
  | const a => rfl
  | var i => exact h i (Nat.lt_succ_self i)
  | add p q hp hq =>
    simp only [eval]
    rw [hp fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _)),
      hq fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _))]
  | mul p q hp hq =>
    simp only [eval]
    rw [hp fun i hi => h i (lt_of_lt_of_le hi (le_max_left _ _)),
      hq fun i hi => h i (lt_of_lt_of_le hi (le_max_right _ _))]

section
variable {n : ℕ}

theorem of_eval_const (x : ℕ → Challenge.MatrixN n) (c : ℂ) :
    Matrix.of (eval x (.const c : Poly ℂ)) = algebraMap ℂ (Challenge.MatrixN n) c := by
  ext i j
  by_cases h : i = j <;>
    simp [eval, scalar, diag, h, Matrix.algebraMap_matrix_apply]

theorem of_eval_add (x : ℕ → Challenge.MatrixN n) (p q : Poly ℂ) :
    Matrix.of (eval x (.add p q)) = Matrix.of (eval x p) + Matrix.of (eval x q) := by
  ext i j
  rfl

theorem of_eval_mul (x : ℕ → Challenge.MatrixN n) (p q : Poly ℂ) :
    Matrix.of (eval x (.mul p q)) = Matrix.of (eval x p) * Matrix.of (eval x q) := by
  change Matrix.of (prod (eval x p) (eval x q)) = _
  rw [prod_eq_mul, Equiv.apply_symm_apply]

/-- The generic matrix algebra realized on points: functions given by one
polynomial at every assignment. -/
def gm (n : ℕ) : Subalgebra ℂ (GM n) where
  carrier := {u | ∃ p : Poly ℂ, ∀ x : ℕ → Challenge.MatrixN n, u x = Matrix.of (eval x p)}
  mul_mem' := by
    rintro u v ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨.mul p q, fun x => by rw [of_eval_mul, Pi.mul_apply, hp, hq]⟩
  add_mem' := by
    rintro u v ⟨p, hp⟩ ⟨q, hq⟩
    exact ⟨.add p q, fun x => by rw [of_eval_add, Pi.add_apply, hp, hq]⟩
  algebraMap_mem' c :=
    ⟨.const c, fun x => by rw [of_eval_const]; rfl⟩

theorem mem_gm {u : GM n} :
    u ∈ gm n ↔ ∃ p : Poly ℂ, ∀ x : ℕ → Challenge.MatrixN n, u x = Matrix.of (eval x p) :=
  Iff.rfl

/-- The variable `i` as an element of `gm n`. -/
def gmVar (n i : ℕ) : gm n := ⟨fun x => x i, ⟨.var i, fun _ => rfl⟩⟩

/-- A central element of `gm n` is scalar at every assignment, and conversely. -/
theorem mem_center_gm_iff (a : gm n) :
    a ∈ Set.center (gm n) ↔ ∀ x, ∃ c : ℂ, (a : GM n) x = c • (1 : Challenge.MatrixN n) := by
  rw [Semigroup.mem_center_iff]
  constructor
  · intro h x
    obtain ⟨p, hp⟩ := a.2
    have comm : ∀ B : Challenge.MatrixN n, B * (a : GM n) x = (a : GM n) x * B := by
      intro B
      let k := p.bound
      let y := Function.update x k B
      have same : (a : GM n) y = (a : GM n) x := by
        rw [hp, hp]
        congr 1
        exact eval_congr p fun i hi => Function.update_of_ne (Nat.ne_of_lt hi) _ _
      have e := congrArg (fun v : gm n => (v : GM n) y) (h (gmVar n k))
      simp only [Subalgebra.coe_mul, Pi.mul_apply, gmVar, y, Function.update_self] at e
      rwa [show (a : GM n) (Function.update x k B) = (a : GM n) x from same] at e
    have mem : (a : GM n) x ∈ Set.center (Challenge.MatrixN n) :=
      Semigroup.mem_center_iff.mpr comm
    rw [Matrix.center_eq_range] at mem
    obtain ⟨c, hc⟩ := mem
    exact ⟨c, by rw [← hc, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩
  · intro h g
    apply Subtype.ext
    funext x
    obtain ⟨c, hc⟩ := h x
    simp only [Subalgebra.coe_mul, Pi.mul_apply, hc, mul_smul_comm, smul_mul_assoc,
      mul_one, one_mul]

theorem test_of_gm {n : ℕ} (a : gm n) (h : a ∉ Set.center (gm n))
    (sq : a ^ 2 ∈ Set.center (gm n)) (nz : a ^ 2 ≠ 0) : Challenge.test n := by
  obtain ⟨p, hp⟩ := a.2
  rw [mem_center_gm_iff] at h sq
  have sqv : ∀ x, ((a ^ 2 : gm n) : GM n) x = (a : GM n) x * (a : GM n) x := fun x => by
    rw [pow_two, Subalgebra.coe_mul, Pi.mul_apply]
  refine ⟨p, ?_, ?_, ?_⟩
  · push Not at h
    obtain ⟨x, hx⟩ := h
    refine ⟨Matrix.of (eval x p), ⟨x, rfl⟩, ?_⟩
    rintro ⟨c, hc⟩
    exact hx c (by rw [hp]; exact hc)
  · rintro A ⟨x, hx⟩
    obtain ⟨c, hc⟩ := sq (show ℕ → Challenge.MatrixN n from x)
    rw [sqv, hp] at hc
    subst hx
    exact ⟨c, hc⟩
  · by_contra hz
    push Not at hz
    apply nz
    apply Subtype.ext
    funext x
    rw [sqv, hp]
    exact hz _ ⟨x, rfl⟩

end
end Width

/-- info: 'Width.test_of_gm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Width.test_of_gm

/-- info: 'Width.mem_center_gm_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Width.mem_center_gm_iff

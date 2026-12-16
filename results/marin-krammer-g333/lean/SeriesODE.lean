import Picard

/- Differentiate series coefficientwise, including
   products with a nonconstant change of frame. -/
namespace Marin.Paths
open Explicit (Ix Mat)
open Set
noncomputable section
set_option maxHeartbeats 1800000
local notation "A₀" => PowerSeries ℂ
local notation "c" => PowerSeries.coeff ℂ

def component (n : ℕ) (V : Mat A₀) : Mat ℂ := Matrix.of fun i j => c n (V i j)

def DAt (F : ℝ → Mat A₀) (D : Mat A₀) (t : ℝ) : Prop :=
  ∀ n i j, HasDerivAt (fun s => c n (F s i j)) (c n (D i j)) t

lemma DAt.mul {F G : ℝ → Mat A₀} {D E : Mat A₀} {t}
    (f : DAt F D t) (g : DAt G E t) :
    DAt (fun s => F s * G s) (D * G t + F t * E) t := by
  intro n i j
  simp only [Matrix.add_apply,Matrix.mul_apply,map_add,map_sum,PowerSeries.coeff_mul,
    ← Finset.sum_add_distrib]
  exact HasDerivAt.sum fun k _ => HasDerivAt.sum fun p _ =>
    (f p.1 i k).mul (g p.2 k j)

lemma DAt.const (V : Mat A₀) (t) : DAt (fun _ => V) 0 t := by
  intro n i j
  simp only [Matrix.zero_apply,map_zero]
  exact hasDerivAt_const _ _

def hTimes (A : Mat ℂ) : Mat A₀ := (PowerSeries.X : A₀) • (PowerSeries.C ℂ).mapMatrix A

lemma component_step (A V n i j) :
    c (n+1) ((hTimes A * V) i j) = (A * component n V) i j := by
  simp only [hTimes,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul,
    PowerSeries.coeff_succ_X_mul]
  simp only [Matrix.mul_apply,map_sum,RingHom.mapMatrix_apply,
    Matrix.map_apply,PowerSeries.coeff_C_mul,component,Matrix.of_apply]

lemma component_base (A V i j) : c 0 ((hTimes A * V) i j) = 0 := by
  simp [hTimes,Matrix.smul_mul,PowerSeries.coeff_zero_eq_constantCoeff_apply]

lemma DAt.flow {A} (ha : RegularRate A) (t) :
    DAt (Marin.Paths.flow A) (hTimes (A t) * Marin.Paths.flow A t) t := by
  intro n i j
  cases n with
  | zero =>
    simp only [component_base,coeff_flow,term]
    exact hasDerivAt_const _ _
  | succ n =>
    rw [component_step]
    simp only [component,coeff_flow]
    exact term_deriv ha n t i j

theorem equation_unique {A : ℝ → Mat ℂ} {U V : ℝ → Mat A₀}
    (u : ∀ t ∈ Icc (0:ℝ) 1, DAt U (hTimes (A t) * U t) t)
    (v : ∀ t ∈ Icc (0:ℝ) 1, DAt V (hTimes (A t) * V t) t)
    (start : U 0 = V 0) : U 1 = V 1 := by
  have fixed (W : ℝ → Mat A₀) (w : ∀ t ∈ Icc (0:ℝ) 1, DAt W (hTimes (A t) * W t) t)
      (t) (ht : t ∈ Icc (0:ℝ) 1) : component 0 (W t) = component 0 (W 0) := by
    ext i j
    have d (s) (hs : s ∈ Icc (0:ℝ) 1) := w s hs 0 i j
    simp only [component_base] at d
    exact constant_of_has_deriv_right_zero (f := fun s => c 0 (W s i j))
      (fun x hx => (d x hx).continuousAt.continuousWithinAt)
      (fun x hx => (d x (mem_Icc_of_Ico hx)).hasDerivWithinAt) t ht
  have same := successive_unique (A := A)
    (D := fun n s => component n (U s)) (E := fun n s => component n (V s))
    (by intro; dsimp only; rw [start]) (by intro t ht; dsimp only; rw [fixed U u t ht,fixed V v t ht,start])
    (by intro n t ht i j; rw [← component_step]; exact u t ht _ i j)
    (by intro n t ht i j; rw [← component_step]; exact v t ht _ i j)
  ext i j n
  exact congrArg (fun M => M i j) (same n 1 (right_mem_Icc.mpr zero_le_one))

theorem gauge_flow {A B : ℝ → Mat ℂ} {U : ℝ → Mat A₀}
    (a : RegularRate A) (b : RegularRate B)
    (u : ∀ t ∈ Icc (0:ℝ) 1, DAt U (hTimes (A t) * U t - U t * hTimes (B t)) t) :
    flow A 1 * U 0 = U 1 * flow B 1 := by
  apply equation_unique (A := A) (U := fun t => flow A t * U 0) (V := fun t => U t * flow B t)
  · intro t _
    simpa only [mul_zero,add_zero,mul_assoc] using (DAt.flow a t).mul (DAt.const (U 0) t)
  · intro t ht
    simpa only [sub_mul,mul_assoc,sub_add_cancel] using (u t ht).mul (DAt.flow b t)
  · simp [initial]

def powers (H : Mat ℂ) (n : ℕ) (t : ℝ) : Mat ℂ :=
  ((t:ℂ)^n / (n.factorial : ℂ)) • H^n

lemma powers_deriv (H n t i j) :
    HasDerivAt (fun s => powers H (n+1) s i j) ((H * powers H n t) i j) t := by
  have d := ((Complex.ofRealCLM.hasDerivAt.scomp t ((hasDerivAt_id' t).pow (n+1))).div_const
    ((n+1).factorial : ℂ)).mul_const ((H^(n+1)) i j)
  simp only [powers,Matrix.mul_smul,Matrix.smul_apply,smul_eq_mul,← pow_succ']
  simp only [Function.comp_def,Complex.ofRealCLM_apply,Complex.ofReal_pow,smul_eq_mul,Complex.real_smul] at d
  convert d using 1
  simp only [Complex.ofRealCLM_apply,Nat.factorial_succ,Nat.cast_mul,
    Nat.add_sub_cancel,Complex.ofReal_one,mul_one]
  have nz : (n:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [nz]
  rw [mul_assoc, mul_div_mul_left _ _ nz]

lemma constant_terms (H : Mat ℂ) (n) :
    term (fun _ => H) n 1 = powers H n 1 := by
  have h : RegularRate (fun _ => H) := fun _ _ => continuous_const
  exact successive_unique (A := fun _ => H)
    (D := term (fun _ => H)) (E := powers H)
    (by intro k; cases k <;> simp [powers,term_start,term]; rfl)
    (by intros; simp [powers,term])
    (fun _ _ _ _ _ => term_deriv h _ _ _ _)
    (fun _ _ _ _ _ => powers_deriv _ _ _ _ _) n 1 (right_mem_Icc.mpr zero_le_one)

#print axioms gauge_flow
#print axioms constant_terms
end
end Marin.Paths

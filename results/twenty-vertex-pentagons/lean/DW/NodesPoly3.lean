import DW.NodesPoly2

/-!
# The degree bounds follow from the deletion rule
-/

open Polynomial

namespace DW

section
variable {K : Type} [Field K] [CharZero K] {a : ℕ → K}

/-- If, after deleting any node `b` and multiplying by `v + a b`, the coefficient of `X` agrees
with a polynomial of degree at most `|T| - 3`, then the degree bounds hold. -/
theorem deg_of_del (hne : ∀ i, a i ≠ 0) (hinj : Function.Injective a) {T : Finset ℕ}
    (hT : 3 ≤ T.card) {g : ℕ → K × K}
    (h : ∀ b ∈ T, ∃ r : K[X], r.natDegree ≤ T.card - 3 ∧
      ∀ i ∈ T, i ≠ b → (act (a b) (a i) (g i)).1 = r.eval (a i)) : DegOK a T g := by
  classical
  have hinjT : Set.InjOn a T := hinj.injOn
  set p := Lagrange.interpolate T a (fun i => (g i).1) with hpdef
  set q := Lagrange.interpolate T a (fun i => (g i).2) with hqdef
  have hpe : ∀ i ∈ T, p.eval (a i) = (g i).1 := fun i hi =>
    Lagrange.eval_interpolate_at_node _ hinjT hi
  have hqe : ∀ i ∈ T, q.eval (a i) = (g i).2 := fun i hi =>
    Lagrange.eval_interpolate_at_node _ hinjT hi
  obtain ⟨m, hm⟩ : ∃ m, T.card = m + 3 := ⟨T.card - 3, by omega⟩
  have hdp : p.natDegree ≤ m + 2 := by
    have := Lagrange.degree_interpolate_lt (fun i => (g i).1) hinjT
    rw [hm] at this
    by_cases h0 : p = 0
    · rw [h0]; simp
    · rw [degree_eq_natDegree h0] at this; have := Nat.cast_lt.1 this; omega
  have hdq : q.natDegree ≤ m + 2 := by
    have := Lagrange.degree_interpolate_lt (fun i => (g i).2) hinjT
    rw [hm] at this
    by_cases h0 : q = 0
    · rw [h0]; simp
    · rw [degree_eq_natDegree h0] at this; have := Nat.cast_lt.1 this; omega
  set c0 := (PT a T).coeff 0 with hc0def
  have hc0 : c0 ≠ 0 := PT_ne_zero_at_zero hne T
  set e1 := ∑ i ∈ T, a i
  -- the quadratic relation at each node
  have key : ∀ b ∈ T, c0 * p.coeff (m + 2) * a b ^ 2 +
      (q.coeff 0 - c0 * e1 * p.coeff (m + 2) - c0 * p.coeff (m + 1)) * a b +
      c0 * q.coeff (m + 2) = 0 := by
    intro b hb
    obtain ⟨r, hr, hre⟩ := h b hb
    set F : K[X] := C (a b) * X * p - q - X * r with hF
    have hcard : (T.erase b).card = m + 2 := by rw [Finset.card_erase_of_mem hb, hm]; rfl
    have hFz : ∀ i ∈ T.erase b, F.eval (a i) = 0 := by
      intro i hi
      obtain ⟨hib, hiT⟩ := Finset.mem_erase.1 hi
      have e := hre i hiT hib
      simp only [act] at e
      rw [← hpe i hiT, ← hqe i hiT] at e
      simp only [hF, eval_sub, eval_mul, eval_C, eval_X]
      have := hne i
      rw [← e]; field_simp; ring
    have hdF : F.natDegree ≤ (T.erase b).card + 1 := by
      rw [hcard, hF]
      compute_degree
      all_goals omega
    obtain ⟨α, β, hαβ⟩ := vanish_eq_mul_one hinj hdF hFz
    have cm := congrArg (fun f => f.coeff (m + 3)) hαβ
    have cm1 := congrArg (fun f => f.coeff (m + 2)) hαβ
    have c00 := congrArg (fun f => f.coeff 0) hαβ
    rw [coeff_PT_mul_lin] at cm cm1
    rw [coeff_PT_mul_lin_zero] at c00
    have hR1 : (PT a (T.erase b)).coeff (m + 2) = 1 := by rw [← hcard]; exact PT_coeff_card _ _
    have hR0 : (PT a (T.erase b)).coeff (m + 3) = 0 := PT_coeff_gt _ _ (by omega)
    have hR2 : (PT a (T.erase b)).coeff (m + 1) = -(e1 - a b) := by
      have := PT_coeff_pred a (T := T.erase b) (by omega)
      rw [hcard, show m + 2 - 1 = m + 1 by omega] at this
      rw [this, Finset.sum_erase_eq_sub hb]
    have hc0' : c0 = -a b * (PT a (T.erase b)).coeff 0 := by
      rw [hc0def, PT_coeff_zero, PT_coeff_zero, ← Finset.mul_prod_erase T (fun i => -a i) hb]
    rw [hR1, hR0] at cm
    rw [hR1, hR2] at cm1
    have hr1 : r.coeff (m + 2) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hr0 : r.coeff (m + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hq3 : q.coeff (m + 3) = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
    have hFm : F.coeff (m + 3) = a b * p.coeff (m + 2) := by
      simp [hF, mul_assoc, coeff_X_mul, hr1, hq3]
    have hFm1 : F.coeff (m + 2) = a b * p.coeff (m + 1) - q.coeff (m + 2) := by
      simp [hF, mul_assoc, coeff_X_mul, hr0]
    have hF0 : F.coeff 0 = -q.coeff 0 := by
      simp [hF, mul_assoc]
    rw [hFm] at cm
    rw [hFm1] at cm1
    rw [hF0] at c00
    linear_combination c0 * (a b - e1) * cm - c0 * cm1 - a b * c00 - α * hc0'
  -- the quadratic vanishes at three nodes
  have hZ : C (c0 * p.coeff (m + 2)) * X ^ 2 +
      C (q.coeff 0 - c0 * e1 * p.coeff (m + 2) - c0 * p.coeff (m + 1)) * X +
      C (c0 * q.coeff (m + 2)) = 0 := by
    apply eq_zero_of_vanish hinj (T := T)
    · rw [hm]; compute_degree; all_goals omega
    · intro b hb
      simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
      linear_combination key b hb
  have z2 := congrArg (fun f => f.coeff 2) hZ
  have z1 := congrArg (fun f => f.coeff 1) hZ
  have z0 := congrArg (fun f => f.coeff 0) hZ
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at z2 z1 z0
  norm_num at z2 z1 z0
  have z2' : p.coeff (m + 2) = 0 := z2.resolve_left hc0
  have z0' : q.coeff (m + 2) = 0 := z0.resolve_left hc0
  refine ⟨p, q, ?_, ?_, ?_, ?_⟩
  · rw [hm]; exact natDegree_le_of_top hdp z2'
  · rw [hm]; exact natDegree_le_of_top hdq z0'
  · intro i hi
    rw [hpe i hi, hqe i hi]
  · rw [hm, show m + 3 - 2 = m + 1 by omega, ← PT_coeff_zero, ← hc0def]
    rw [z2'] at z1
    linear_combination z1

end

end DW

import Defs

/-!
# Window recursions and polynomial evaluation along an orbit
-/

namespace Ratrec

open MvPolynomial

/-- Discard the first entry of a longer window to recover the next window. -/
theorem good_of_succ (u : ℕ → ℚ) (m n : ℕ) (h : Good u m (n + 1)) : Good u (m + 1) n := by
  obtain ⟨N, D, hD, hND⟩ := h
  have hev (j : ℕ) (p : MvPolynomial (Fin m) ℚ) :
      eval (window u (m + 1) j) (rename Fin.succ p) = eval (window u m (j + 1)) p := by
    rw [eval_rename]
    apply congrArg (fun v => eval v p)
    funext i
    simp [window, Function.comp, Nat.add_assoc, Nat.add_comm 1]
  refine ⟨rename Fin.succ N, rename Fin.succ D, by rwa [hev], fun j => ?_⟩
  rw [hev, hev, show j + (m + 1) = j + 1 + m by omega]
  exact hND (j + 1)

/- Good need not be monotone in the depth at a fixed time. For 1,0,1,0,0,…
   the depth-one witnesses X₀ and 0 work at time zero, but the window (1,0)
   has two different successors. Instead, choose the depth after finding j. -/

/-- Propagate a good window back to the desired start, increasing depth each step. -/
theorem good_all (u : ℕ → ℚ) (t L0 : ℕ) (Pt : ℕ → Prop)
    (hA : ∀ m ≥ t, ∀ n, Pt n → Good u m n) (hrun : ∀ n, ∃ j ≤ L0, Pt (n + j)) :
    ∀ n, Good u (t + L0) n := by
  have back (m j n : ℕ) (h : Good u m (n + j)) : Good u (m + j) n := by
    induction j generalizing n with
    | zero => exact h
    | succ j ih =>
      apply good_of_succ
      apply ih
      rwa [show n + 1 + j = n + (j + 1) by omega]
  intro n
  obtain ⟨j, hj, hPt⟩ := hrun n
  have h := back (t + L0 - j) j n (hA _ (by omega) _ hPt)
  rwa [Nat.sub_add_cancel (by omega : j ≤ t + L0)] at h

/-- Denominators for recursions valid after cross-multiplication at every time. -/
private def denominators (u : ℕ → ℚ) (M : ℕ) : Ideal (MvPolynomial (Fin M) ℚ) where
  carrier := {D | ∃ N, ∀ j, eval (window u M j) D * u (j + M) = eval (window u M j) N}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro a b ⟨A, hA⟩ ⟨B, hB⟩
    exact ⟨A + B, fun j => by rw [map_add, add_mul, hA, hB, map_add]⟩
  smul_mem' := by
    rintro c a ⟨A, hA⟩
    exact ⟨c * A, fun j => by rw [smul_eq_mul, map_mul, mul_assoc, hA, map_mul]⟩

/-- A sum of squares of generators gives one denominator valid everywhere. -/
theorem simpleRatrec_of_good (u : ℕ → ℚ) (M : ℕ) (h : ∀ n, Good u M n) : SimpleRatrec u := by
  let J := denominators u M
  obtain ⟨r, d, hd⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (IsNoetherian.noetherian J)
  have hD : (∑ i, d i ^ 2) ∈ J := by
    apply J.sum_mem
    intro i _
    rw [sq]
    apply J.mul_mem_left
    rw [← hd]
    exact Submodule.subset_span (Set.mem_range_self i)
  obtain ⟨N, hN⟩ := hD
  refine ⟨M, N, ∑ i, d i ^ 2, fun n => ?_⟩
  change eval (window u M n) _ ≠ 0 ∧ u (n + M) * eval (window u M n) _ = _
  refine ⟨?_, by rw [mul_comm]; exact hN n⟩
  simp only [map_sum, map_pow]
  apply sumsq_ne_zero (fun i => eval (window u M n) (d i))
  by_contra! hz
  have hle : J ≤ RingHom.ker (eval (window u M n)) := by
    rw [← hd, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact RingHom.mem_ker.mpr (hz i)
  obtain ⟨A, D, hn, hA⟩ := h n
  exact hn (RingHom.mem_ker.mp (hle (show D ∈ J from ⟨A, hA⟩)))

/-- A sequence given by a polynomial fraction whose denominator never vanishes on x. -/
private def represented {k : ℕ} (x : ℕ → Fin k → ℚ) (f : ℕ → ℚ) : Prop :=
  ∃ b c : MvPolynomial (Fin k) ℚ, ∀ j,
    eval (x j) c ≠ 0 ∧ eval (x j) b = eval (x j) c * f j

/-- Clear denominators during polynomial induction. Each variable can have its
own denominator, so the same argument works for coordinates and time windows. -/
private theorem represented_eval {k m : ℕ} (x : ℕ → Fin k → ℚ) (y : ℕ → Fin m → ℚ)
    (hy : ∀ i, represented x (fun j => y j i)) (p : MvPolynomial (Fin m) ℚ) :
    represented x (fun j => eval (y j) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a, 1, fun j => by simp⟩
  | add p q hp hq =>
    obtain ⟨a, b, hab⟩ := hp
    obtain ⟨c, d, hcd⟩ := hq
    refine ⟨a * d + c * b, b * d, fun j => ?_⟩
    obtain ⟨hb, ha⟩ := hab j
    obtain ⟨hd, hc⟩ := hcd j
    simp only [map_add, map_mul, ha, hc]
    exact ⟨mul_ne_zero hb hd, by ring⟩
  | mul_X p i hp =>
    obtain ⟨a, b, hab⟩ := hp
    obtain ⟨c, d, hcd⟩ := hy i
    refine ⟨a * c, b * d, fun j => ?_⟩
    obtain ⟨hb, ha⟩ := hab j
    obtain ⟨hd, hc⟩ := hcd j
    simp only [map_mul, eval_X, ha, hc]
    exact ⟨mul_ne_zero hb hd, by ring⟩

/-- Dividing by a nowhere-zero sequence preserves representation along x. -/
private theorem represented_div {k : ℕ} {x : ℕ → Fin k → ℚ} {f g : ℕ → ℚ}
    (hf : represented x f) (hg : represented x g) (hne : ∀ j, g j ≠ 0) :
    represented x (fun j => f j / g j) := by
  obtain ⟨a, b, hab⟩ := hf
  obtain ⟨c, d, hcd⟩ := hg
  refine ⟨a * d, b * c, fun j => ?_⟩
  obtain ⟨hb, ha⟩ := hab j
  obtain ⟨hd, hc⟩ := hcd j
  simp only [map_mul, ha, hc]
  refine ⟨mul_ne_zero hb (mul_ne_zero hd (hne j)), ?_⟩
  rw [← mul_div_assoc, eq_div_iff (hne j)]
  ring

theorem iterate_rational {k : ℕ} (d : RatrecData k) (i0 : Fin k) (m : ℕ) :
    ∃ b c : MvPolynomial (Fin k) ℚ, ∀ j,
      MvPolynomial.eval (d.x j) c ≠ 0 ∧
      MvPolynomial.eval (d.x j) c * d.x (j + m) i0 = MvPolynomial.eval (d.x j) b := by
  have iter (i : Fin k) : represented d.x (fun j => d.x (j + m) i) := by
    induction m generalizing i with
    | zero => exact ⟨X i, 1, fun j => by simp⟩
    | succ m ih =>
      have he := represented_eval d.x (fun j => d.x (j + m)) ih
      have h := represented_div (he (d.P i)) (he (d.Q i)) (fun j => d.hQ (j + m) i)
      simpa only [Nat.add_succ, d.hx] using h
  obtain ⟨b, c, h⟩ := iter i0
  exact ⟨b, c, fun j => ⟨(h j).1, (h j).2.symm⟩⟩

theorem window_compose {k : ℕ} (d : RatrecData k) (i0 : Fin k) (m : ℕ)
    (P : MvPolynomial (Fin m) ℚ) :
    ∃ P' c : MvPolynomial (Fin k) ℚ, ∀ j,
      MvPolynomial.eval (d.x j) c ≠ 0 ∧
      MvPolynomial.eval (d.x j) P' =
        MvPolynomial.eval (d.x j) c * MvPolynomial.eval (window (fun n => d.x n i0) m j) P := by
  refine represented_eval d.x (window (fun n => d.x n i0) m) ?_ P
  intro i
  obtain ⟨b, c, h⟩ := iterate_rational d i0 i
  exact ⟨b, c, fun j => ⟨(h j).1, (h j).2.symm⟩⟩

end Ratrec

#print axioms Ratrec.good_of_succ
#print axioms Ratrec.good_all
#print axioms Ratrec.simpleRatrec_of_good
#print axioms Ratrec.iterate_rational
#print axioms Ratrec.window_compose

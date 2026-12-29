import Scottish115.Avoid
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Complex.RealDeriv
open Set Module MeasureTheory
open scoped ENNReal ContDiff
noncomputable section
namespace Scottish115.Ribbon

def bend (F : ℝ → V) (a b : ℝ → ℂ) (P : V × V) (t : ℝ) : V :=
  F t + (a t • P.1 + b t • P.2)

theorem bend_smooth {F : ℝ → V} {a b : ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (P : V × V) :
    ContDiff ℝ ∞ (bend F a b P) := by
  unfold bend
  fun_prop

theorem dbend {F : ℝ → V} {a b : ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b) (P : V × V) (t : ℝ) :
    deriv (bend F a b P) t = bend (deriv F) (deriv a) (deriv b) P t := by
  exact (((hF.differentiable (by simp) t).hasDerivAt).add
    (((ha.differentiable (by simp) t).hasDerivAt.smul_const P.1).add
      ((hb.differentiable (by simp) t).hasDerivAt.smul_const P.2))).deriv

private theorem force {Y : Type} {a b : Y → ℂ} {v : Y → V} {P : V × V}
    (hP : P ∉ bad a b v) (y : Y) (u w : V) (c d e f r : ℂ)
    (he : u + (c • P.1 + d • P.2) = r • (w + (e • P.1 + f • P.2)))
    (ha : a y = c - r * e) (hb : b y = d - r * f) (hv : v y = r • w - u) :
    c = r * e ∧ d = r * f := by
  by_contra! h
  apply hP
  refine ⟨y, ?_, ?_⟩
  · rw [ha, hb, ← not_and_or, sub_eq_zero, sub_eq_zero]
    exact fun i => h i.1 i.2
  · rw [ha, hb, hv, sub_smul, sub_smul, mul_smul, mul_smul]
    rw [smul_add, smul_add] at he
    calc
      _ = u + (c • P.1 + d • P.2) - (r • e • P.1 + r • f • P.2) - u := by abel
      _ = _ := by rw [he]; abel

abbrev Times := ℝ × ℝ × ℝ
variable {J : Type} (F : J → ℝ → V) (a b : J → ℝ → ℂ)

def crosses (m n : J) := bad (Y := Times)
  (fun y => a m y.1 - (y.2.2 : ℂ) * a n y.2.1)
  (fun y => b m y.1 - (y.2.2 : ℂ) * b n y.2.1)
  (fun y => (y.2.2 : ℂ) • F n y.2.1 - F m y.1)

def tangencies (m : J) := bad (Y := ℝ × ℂ)
  (fun y => deriv (a m) y.1 - y.2 * a m y.1)
  (fun y => deriv (b m) y.1 - y.2 * b m y.1)
  (fun y => y.2 • F m y.1 - deriv (F m) y.1)

theorem perturb [Countable J] (hF : ∀ m, ContDiff ℝ ∞ (F m))
    (ha : ∀ m, ContDiff ℝ ∞ (a m)) (hb : ∀ m, ContDiff ℝ ∞ (b m))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ P : V × V, ‖P‖ < ε ∧
      (∀ m n s t (r : ℝ), bend (F m) (a m) (b m) P s =
        (r:ℂ) • bend (F n) (a n) (b n) P t →
        a m s = r * a n t ∧ b m s = r * b n t) ∧
      (∀ m t (c : ℂ), deriv (bend (F m) (a m) (b m) P) t =
        c • bend (F m) (a m) (b m) P t →
        deriv (a m) t = c * a m t ∧ deriv (b m) t = c * b m t) := by
  have dF (m : J) := (hF m).differentiable (by simp)
  have da (m : J) := (ha m).differentiable (by simp)
  have db (m : J) := (hb m).differentiable (by simp)
  let S := (⋃ m, ⋃ n, crosses F a b m n) ∪ (⋃ m, tangencies F a b m)
  have h : dimH S ≤ 7 := by
    unfold S
    rw [dimH_union, dimH_iUnion, dimH_iUnion]
    refine max_le (iSup_le fun m => ?_) (iSup_le fun m => ?_)
    · rw [dimH_iUnion]
      refine iSup_le fun n => ?_
      unfold crosses
      apply dim_bad (by simp [finrank_prod])
      all_goals fun_prop
    · have dF' := (contDiff_infty_iff_deriv.mp (hF m)).2.differentiable (by simp)
      have da' := (contDiff_infty_iff_deriv.mp (ha m)).2.differentiable (by simp)
      have db' := (contDiff_infty_iff_deriv.mp (hb m)).2.differentiable (by simp)
      unfold tangencies
      apply dim_bad (by simp [finrank_prod, Complex.finrank_real_complex])
      all_goals fun_prop
  obtain ⟨P, hp, hP⟩ := tiny h hε
  refine ⟨P, hp, ?_, ?_⟩
  · intro m n s t r he
    have H : P ∉ crosses F a b m n :=
      fun hm => hP (Or.inl (mem_iUnion.mpr ⟨_,mem_iUnion.mpr ⟨_,hm⟩⟩))
    exact force H (s,t,r) _ _ _ _ _ _ _ he rfl rfl rfl
  · intro m t c he
    have H : P ∉ tangencies F a b m :=
      fun hm => hP (Or.inr (mem_iUnion.mpr ⟨_,hm⟩))
    rw [dbend (hF m) (ha m) (hb m)] at he
    exact force H (t,c) _ _ _ _ _ _ _ he rfl rfl rfl

end Scottish115.Ribbon

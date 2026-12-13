import Core
import SignedCore
import CyclePadding

noncomputable section
open Finset

namespace Club
namespace SteepCycle

/-- Coefficients in the order 1, t, t², v, tv, t²v. Here t and v are the
excesses of the current and preceding coefficient ratios above two. -/
private structure Polynomial where
  c00 : ℤ
  c10 : ℤ
  c20 : ℤ
  c01 : ℤ
  c11 : ℤ
  c21 : ℤ

private def Polynomial.eval (p : Polynomial) (t v : ℝ) : ℝ :=
  p.c00 + p.c10 * t + p.c20 * t^2 + p.c01 * v + p.c11 * t * v + p.c21 * t^2 * v

private def Polynomial.sub (p q : Polynomial) : Polynomial :=
  ⟨p.c00-q.c00, p.c10-q.c10, p.c20-q.c20, p.c01-q.c01, p.c11-q.c11, p.c21-q.c21⟩

private theorem Polynomial.eval_sub (p q : Polynomial) (t v : ℝ) :
    (p.sub q).eval t v = p.eval t v - q.eval t v := by
  simp only [Polynomial.sub, Polynomial.eval, Int.cast_sub]
  ring

private def Polynomial.Nonnegative (p : Polynomial) : Prop :=
  0 ≤ p.c00 ∧ 0 ≤ p.c10 ∧ 0 ≤ p.c20 ∧ 0 ≤ p.c01 ∧ 0 ≤ p.c11 ∧ 0 ≤ p.c21

private instance (p : Polynomial) : Decidable p.Nonnegative := by
  unfold Polynomial.Nonnegative
  infer_instance

private theorem Polynomial.eval_nonneg {p : Polynomial} {t v : ℝ}
    (h : p.Nonnegative) (ht : 0 ≤ t) (hv : 0 ≤ v) : 0 ≤ p.eval t v := by
  rcases h with ⟨h00, h10, h20, h01, h11, h21⟩
  have h00' : (0 : ℝ) ≤ p.c00 := by exact_mod_cast h00
  have h10' : (0 : ℝ) ≤ p.c10 := by exact_mod_cast h10
  have h20' : (0 : ℝ) ≤ p.c20 := by exact_mod_cast h20
  have h01' : (0 : ℝ) ≤ p.c01 := by exact_mod_cast h01
  have h11' : (0 : ℝ) ≤ p.c11 := by exact_mod_cast h11
  have h21' : (0 : ℝ) ≤ p.c21 := by exact_mod_cast h21
  unfold Polynomial.eval
  positivity

private theorem Polynomial.eval_pos {p : Polynomial} {t v : ℝ}
    (h : p.Nonnegative) (hstrict : 0 < p.c00) (ht : 0 ≤ t) (hv : 0 ≤ v) :
    0 < p.eval t v := by
  rcases h with ⟨_, h10, h20, h01, h11, h21⟩
  have h00' : (0 : ℝ) < p.c00 := by exact_mod_cast hstrict
  have h10' : (0 : ℝ) ≤ p.c10 := by exact_mod_cast h10
  have h20' : (0 : ℝ) ≤ p.c20 := by exact_mod_cast h20
  have h01' : (0 : ℝ) ≤ p.c01 := by exact_mod_cast h01
  have h11' : (0 : ℝ) ≤ p.c11 := by exact_mod_cast h11
  have h21' : (0 : ℝ) ≤ p.c21 := by exact_mod_cast h21
  unfold Polynomial.eval
  positivity

/-- The core has X₀,a₀,b₀,X₁,a₁,b₁, then two distinguished fillers per site.
Edge pairs are the constant and linear coefficients after scaling all original
edges by 2(1+t). -/
private def orderedEdge (i j : ℕ) : ℤ × ℤ :=
  if j < 6 then
    match i, j with
    | 0, 1 | 3, 4 => (3, 3)
    | 0, 2 | 3, 5 | 1, 2 | 4, 5 => (2, 2)
    | 0, 4 | 1, 3 => (4, 4)
    | _, _ => (0, 0)
  else if i < 6 then
    if j % 2 = 0 then
      match i % 3 with
      | 0 => (-4, -4)
      | 1 => (-2, -4)
      | _ => (-3, -3)
    else (0, 0)
  else if i % 2 = 0 ∧ j = i+1 then (-20, -20)
  else (0, 0)

private def edgeCoeffs (i j : Fin 12) : ℤ × ℤ :=
  if i = j then (0, 0) else orderedEdge (min i.val j.val) (max i.val j.val)

private def network (t : ℝ) : Net (Fin 12) :=
  fun i j => (edgeCoeffs i j).1 + (edgeCoeffs i j).2 * t

private theorem network_undir (t : ℝ) : Undir (network t) := by
  constructor
  · intro i
    simp [network, edgeCoeffs]
  · intro i j
    by_cases h : i = j
    · subst j
      rfl
    · simp only [network, edgeCoeffs, ite_eq_right h, ite_eq_right (Ne.symm h),
        min_comm j.val i.val, max_comm j.val i.val]

private def initial (i : Fin 12) : ℕ :=
  if i.val < 3 then 0 else if i.val = 3 then 1 else 2

private def mover (n : ℕ) : Fin 12 := Fin.ofNat 12 ((n+1) % 6)

/-- One lap updates players 1,2,3,4,5,0 and advances each active label.
The six distinguished fillers keep their initial labels throughout. -/
private def state (n : ℕ) (i : Fin 12) : Fin 3 :=
  if i.val < 6 then
    Fin.ofNat 3 (initial i + n / 6 + if (i.val+5) % 6 < n % 6 then 1 else 0)
  else
    Fin.ofNat 3 ((i.val-6) / 2)

private def sumCoeffs (p : Fin 12 → Fin 3) (i : Fin 12) : ℤ × ℤ :=
  (∑ j ∈ block p (p i), (edgeCoeffs i j).1, ∑ j ∈ block p (p i), (edgeCoeffs i j).2)

private theorem sumCoeffs_eval (p : Fin 12 → Fin 3) (i : Fin 12) (t : ℝ) :
    (sumCoeffs p i).1 + (sumCoeffs p i).2 * t = ∑ j ∈ block p (p i), network t i j := by
  simp only [sumCoeffs, network, Finset.sum_add_distrib, Finset.sum_mul, Int.cast_sum]

/-- Polynomial multiplication by the normalized size coefficient. -/
private def scaleCoeffs (size : ℕ) (u w : ℤ) : Polynomial :=
  if size = 3 then ⟨4*u, 2*u+4*w, 2*w, 2*u, u+2*w, w⟩
  else if size = 4 then ⟨2*u, u+2*w, w, 0, 0, 0⟩
  else if size = 5 then ⟨u, w, 0, 0, 0, 0⟩
  else ⟨0, 0, 0, 0, 0, 0⟩

private def scale (t v : ℝ) (size : ℕ) : ℝ :=
  if size = 3 then (2+v) * (2+t)
  else if size = 4 then 2+t
  else if size = 5 then 1
  else 0

private theorem scaleCoeffs_eval (s : ℕ) (u w : ℤ) (t v : ℝ) :
    (scaleCoeffs s u w).eval t v = scale t v s * (u + w * t) := by
  by_cases h3 : s = 3
  · simp [scaleCoeffs, scale, h3, Polynomial.eval]
    ring
  by_cases h4 : s = 4
  · simp [scaleCoeffs, scale, h4, Polynomial.eval]
    ring
  by_cases h5 : s = 5 <;> simp [scaleCoeffs, scale, h3, h4, h5, Polynomial.eval]

private def payCoeffs (p : Fin 12 → Fin 3) (i : Fin 12) : Polynomial :=
  scaleCoeffs (block p (p i)).card (sumCoeffs p i).1 (sumCoeffs p i).2

private theorem payCoeffs_eval (p : Fin 12 → Fin 3) (i : Fin 12) (t v : ℝ) :
    (payCoeffs p i).eval t v = pay (scale t v) (network t) p i := by
  unfold payCoeffs pay util
  rw [scaleCoeffs_eval, sumCoeffs_eval]

private def gainCoeffs (n : ℕ) (j : Fin 12) : Polynomial :=
  (payCoeffs (state (n+1)) j).sub (payCoeffs (state n) j)

private theorem gainCoeffs_eval (n : ℕ) (j : Fin 12) (t v : ℝ) :
    (gainCoeffs n j).eval t v =
      pay (scale t v) (network t) (state (n+1)) j -
      pay (scale t v) (network t) (state n) j := by
  simp only [gainCoeffs, Polynomial.eval_sub, payCoeffs_eval]

private def MoveCertificate (n : ℕ) : Prop :=
  let i := mover n
  let p := state n
  let q := state (n+1)
  p i ≠ q i ∧ (∀ j, j ≠ i → p j = q j) ∧
    (gainCoeffs n i).Nonnegative ∧ 0 < (gainCoeffs n i).c00 ∧
    ∀ j, p j = q i → (gainCoeffs n j).Nonnegative

private instance (n : ℕ) : Decidable (MoveCertificate n) := by
  unfold MoveCertificate
  infer_instance

-- These are finite checks over integers, with the real inequalities supplied
-- by the evaluation lemmas. The positivity of the constant terms is strict
-- even at t = v = 0, when both ratios equal two.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem certifiedMoves : ∀ n : Fin 18, MoveCertificate n.val := by decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
private theorem certifiedSizes : ∀ n : Fin 19, ∀ j : Fin 12,
    let size := (block (state n.val) (state n.val j)).card
    3 ≤ size ∧ size ≤ 5 := by decide

private theorem closed : state 18 = state 0 := by
  funext i
  exact (show ∀ j : Fin 12, state 18 j = state 0 j from by decide) i

private theorem scaled_step {t v : ℝ} (ht : 0 ≤ t) (hv : 0 ≤ v) {n : ℕ} (hn : n < 18) :
    Step (scale t v) (network t) (state n) (state (n+1)) := by
  obtain ⟨hMove, hFix, hCoeffs, hConst, hConsent⟩ := certifiedMoves ⟨n, hn⟩
  refine ⟨mover n, hMove, hFix, ?_, ?_⟩
  · have h := Polynomial.eval_pos hCoeffs hConst ht hv
    rw [gainCoeffs_eval] at h
    exact sub_pos.mp h
  · intro j hj
    have h := Polynomial.eval_nonneg (hConsent j hj) ht hv
    rw [gainCoeffs_eval] at h
    exact sub_nonneg.mp h

private theorem pay_rescaled (a : Scale) (k : ℕ) (hk : 4 ≤ k) (t v : ℝ)
    (hr : a k = (2+t) * a (k+1)) (hs : a (k-1) = (2+v) * a k)
    (n : ℕ) (hn : n < 19) (j : Fin 12) :
    pay (fun size => a (k-4+size)) (network t) (state n) j =
      a (k+1) * pay (scale t v) (network t) (state n) j := by
  have ⟨hlo, hhi⟩ := certifiedSizes ⟨n, hn⟩ j
  let s := (block (state n) (state n j)).card
  change 3 ≤ s at hlo
  change s ≤ 5 at hhi
  have hcoef : a (k-4+s) = a (k+1) * scale t v s := by
    have hsizes : s = 3 ∨ s = 4 ∨ s = 5 := by omega
    rcases hsizes with h3 | h4 | h5
    · rw [h3, show k-4+3 = k-1 by omega, hs, hr]
      norm_num [scale]
      ring
    · rw [h4, show k-4+4 = k by omega, hr]
      norm_num [scale]
      ring
    · rw [h5, show k-4+5 = k+1 by omega]
      norm_num [scale]
  unfold pay util
  change a (k-4+s) * _ = a (k+1) * (scale t v s * _)
  rw [hcoef, mul_assoc]

end SteepCycle

/-- Two successive size ratios at least two give a signed improvement cycle. -/
theorem steepLoop (a : Scale) (ha : Positive a) (k : ℕ) (hk : 4 ≤ k)
    (hprev : 2 * a k ≤ a (k-1)) (hcurr : 2 * a (k+1) ≤ a k) : SignedLoop a := by
  let t := a k / a (k+1) - 2
  let v := a (k-1) / a k - 2
  have hpos : 0 < a (k+1) := ha (k+1) (by omega)
  have hpos' : 0 < a k := ha k (by omega)
  have ht : 0 ≤ t := sub_nonneg.mpr ((le_div_iff₀ hpos).2 hcurr)
  have hv : 0 ≤ v := sub_nonneg.mpr ((le_div_iff₀ hpos').2 hprev)
  have hr : a k = (2+t) * a (k+1) := by
    dsimp [t]
    field_simp
    ring
  have hs : a (k-1) = (2+v) * a k := by
    dsimp [v]
    field_simp
    ring
  let n := k-4
  let w := SteepCycle.network t
  let p := SteepCycle.state
  refine ⟨Fin 12 ⊕ (Fin 3 × Fin n), inferInstance, paddedNet n w,
    paddedNet_undir n (SteepCycle.network_undir t), fun m => paddedState n (p m),
    18, by decide, congrArg (paddedState n) SteepCycle.closed, ?_⟩
  intro m hm
  apply padded_step n
  obtain ⟨i, hMove, hFix, hGain, hConsent⟩ := SteepCycle.scaled_step ht hv hm
  refine ⟨i, hMove, hFix, ?_, ?_⟩
  · rw [SteepCycle.pay_rescaled a k hk t v hr hs m (by omega),
      SteepCycle.pay_rescaled a k hk t v hr hs (m+1) (by omega)]
    exact mul_lt_mul_of_pos_left hGain hpos
  · intro j hj
    rw [SteepCycle.pay_rescaled a k hk t v hr hs m (by omega),
      SteepCycle.pay_rescaled a k hk t v hr hs (m+1) (by omega)]
    exact mul_le_mul_of_nonneg_left (hConsent j hj) hpos.le

end Club

import CyclePadding
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin

noncomputable section
open Finset
namespace Club

private theorem pay_as_sum {V : Type} [Fintype V] (a : Scale) (w : Net V)
    (p : V → Fin 3) (i : V) :
    pay a w p i = a (∑ j, if p j = p i then (1 : ℕ) else 0) *
      ∑ j, if p j = p i then w i j else 0 := by
  simp only [pay, util, block, Finset.card_eq_sum_ones, Finset.sum_filter]

private def rotate {V : Type} (s : Fin 3) (p : V → Fin 3) (i : V) : Fin 3 :=
  p i + s

private theorem step_rotate {V : Type} [Fintype V] {a : Scale} {w : Net V}
    {p q : V → Fin 3} (s : Fin 3) (h : Step a w p q) :
    Step a w (rotate s p) (rotate s q) := by
  have samePay (f : V → Fin 3) (i : V) : pay a w (rotate s f) i = pay a w f i := by
    simp [pay_as_sum, rotate]
  obtain ⟨i, hi, hsame, hgain, hconsent⟩ := h
  refine ⟨i, ?_, ?_, ?_, ?_⟩
  · simpa [rotate] using hi
  · intro j hj
    simpa [rotate] using hsame j hj
  · simpa only [samePay] using hgain
  · intro j hj
    simpa only [samePay] using hconsent j (by simpa [rotate] using hj)

/-- A lap shifts every label by one, so three copies close the path. -/
private theorem threeLaps {V : Type} [Fintype V] {a : Scale} {w : Net V}
    (p : ℕ → V → Fin 3) (m : ℕ) (hm : 0 < m)
    (hend : p m = rotate 1 (p 0))
    (hstep : ∀ t < m, Step a w (p t) (p (t+1))) :
    ∃ q : ℕ → V → Fin 3, 0 < m+m+m ∧ q (m+m+m) = q 0 ∧
      ∀ t < m+m+m, Step a w (q t) (q (t+1)) := by
  let q (t : ℕ) : V → Fin 3 :=
    if t < m then p t else if t < m+m then rotate 1 (p (t-m))
    else rotate 2 (p (t-(m+m)))
  have rotateTwice (f : V → Fin 3) : rotate 2 (rotate 1 f) = f := by
    funext i
    simp [rotate, add_assoc, show (1 : Fin 3) + 2 = 0 by decide]
  have rotateDouble (f : V → Fin 3) : rotate 1 (rotate 1 f) = rotate 2 f := by
    funext i
    rw [rotate, rotate, rotate, add_assoc, show (1 : Fin 3) + 1 = 2 by decide]
  have boundary (t : ℕ) (ht : t ≤ m) : q t = p t := by
    by_cases he : t = m
    · subst t
      simp [q, show m < m + m by omega, hend]
    · simp [q, show t < m by omega]
  have boundary' (t : ℕ) (ht : m ≤ t) (ht' : t ≤ m+m) :
      q t = rotate 1 (p (t-m)) := by
    by_cases he : t = m+m
    · subst t
      have hh : m+m-m = m := by omega
      simp [q, show ¬m+m < m by omega, hh, hend, rotateDouble]
    · simp [q, show ¬t < m by omega, show t < m+m by omega]
  have final (t : ℕ) (ht : m+m ≤ t) :
      q t = rotate 2 (p (t-(m+m))) := by
    simp [q, show ¬t < m by omega, not_lt.mpr ht]
  refine ⟨q, by omega, ?_, ?_⟩
  · rw [final _ (by omega), boundary 0 (by omega),
      show m+m+m-(m+m) = m by omega, hend, rotateTwice]
  · intro t ht
    by_cases h : t < m
    · rw [boundary _ (by omega), boundary _ (by omega)]
      exact hstep _ h
    by_cases h' : t < m+m
    · rw [boundary' _ (by omega) (by omega), boundary' _ (by omega) (by omega),
        show t+1-m = (t-m)+1 by omega]
      exact step_rotate 1 (hstep _ (by omega))
    · rw [final _ (by omega), final _ (by omega),
        show t+1-(m+m) = (t-(m+m))+1 by omega]
      exact step_rotate 2 (hstep _ (by omega))

private theorem unnormalize {V : Type} [Fintype V] {a : Scale} {w : Net V}
    {p q : V → Fin 3} {c : ℝ} (hc : 0 < c)
    (h : Step (fun s => a s / c) w p q) : Step a w p q := by
  have e (f : V → Fin 3) (i : V) :
      pay (fun s => a s / c) w f i = pay a w f i / c := by
    simp only [pay, util]
    ring
  obtain ⟨i, hi, hsame, hg, hr⟩ := h
  exact ⟨i, hi, hsame, (div_lt_div_iff_of_pos_right hc).mp (by simpa only [e] using hg),
    fun j hj => (div_le_div_iff_of_pos_right hc).mp (by simpa only [e] using hr j hj)⟩

/-- The first group starts at site 0, the next X at site 1, and the
    next travelling group at site 2. Advance players 1 through 2m−1,
    then player 0, by one site. -/
private def lap (m t : ℕ) (i : Fin (2*m)) : Fin 3 :=
  let start : Fin 3 := if i.val < m then 0 else if i.val = m then 1 else 2
  if (if i.val = 0 then 2*m else i.val) ≤ t then start + 1 else start

private def pairNet (u x z y w : ℝ) (i j : Fin 6) : ℝ :=
  match i.val, j.val with
  | 0, 1 | 1, 0 | 3, 4 | 4, 3 => x
  | 0, 2 | 2, 0 | 3, 5 | 5, 3 => z
  | 0, 4 | 4, 0 | 1, 3 | 3, 1 => y
  | 0, 5 | 5, 0 | 2, 3 | 3, 2 => w
  | 1, 2 | 2, 1 | 4, 5 | 5, 4 => u
  | _, _ => 0

private theorem pairUndir (u x z y w : ℝ) : Undir (pairNet u x z y w) := by
  constructor
  · intro i; fin_cases i <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> rfl

private theorem pairNonneg {u x z y w : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x)
    (hz : 0 ≤ z) (hy : 0 ≤ y) (hw : 0 ≤ w) : Nonneg (pairNet u x z y w) := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    (first | exact le_rfl | exact hu | exact hx | exact hz | exact hy | exact hw)

private theorem pairLap (b : Scale) (R u x z y w : ℝ) (hb2 : b 2 = R) (hb3 : b 3 = 1)
    (hy : 0 ≤ y) (hR : 0 ≤ R)
    (hX : y+w < x+z) (ha : u+x < R*y) (hb : R*z < u+w)
    (hxi : R*u ≤ u+x) (hzi : R*u ≤ u+z) (hui : R*y ≤ y+u) (hwi : R*y ≤ y+w) :
    ∀ t : Fin 6, Step b (pairNet u x z y w) (lap 3 t.val) (lap 3 (t.val+1)) := by
  have hyR := mul_nonneg hR hy
  intro t
  refine ⟨Fin.ofNat 6 (t.val + 1), ?_, ?_, ?_, ?_⟩
  · fin_cases t <;> decide
  · intro j hj
    fin_cases t <;> fin_cases j <;> (first | decide | exact False.elim (hj rfl))
  · fin_cases t <;>
      simp only [pay_as_sum, Fin.sum_univ_succ, Fin.sum_univ_zero] <;>
      norm_num [pairNet, lap, Fin.ofNat, hb2, hb3] <;>
      linarith only [hX, ha, hb, hyR, hxi, hzi, hui, hwi]
  · intro j hj
    fin_cases t <;> fin_cases j <;>
      (first | exact False.elim ((of_decide_eq_false rfl) hj) | skip) <;>
      simp only [pay_as_sum, Fin.sum_univ_succ, Fin.sum_univ_zero] <;>
      norm_num [pairNet, lap, Fin.ofNat, hb2, hb3] <;>
      linarith only [hX, ha, hb, hyR, hxi, hzi, hui, hwi]

/-- In each travelling triple, the a–b edge has weight d = R − 1. -/
private def tripleNet (d : ℝ) (i j : Fin 8) : ℝ :=
  match i.val, j.val with
  | 0, 1 | 1, 0 | 4, 5 | 5, 4 => 3/4
  | 0, 2 | 2, 0 | 4, 6 | 6, 4 => d+1/2
  | 0, 5 | 5, 0 | 1, 4 | 4, 1 => 1
  | 0, 6 | 6, 0 | 1, 2 | 2, 1 | 2, 4 | 4, 2 | 5, 6 | 6, 5 => d
  | 2, 3 | 3, 2 | 6, 7 | 7, 6 => 1/4
  | _, _ => 0

private theorem tripleUndir (d : ℝ) : Undir (tripleNet d) := by
  constructor
  · intro i; fin_cases i <;> rfl
  · intro i j; fin_cases i <;> fin_cases j <;> rfl

private theorem tripleNonneg (d : ℝ) (hd : 1 ≤ d) : Nonneg (tripleNet d) := by
  have hd0 : 0 ≤ d := by linarith only [hd]
  have hdHalf : 0 ≤ d + 1/2 := by linarith only [hd]
  have hQuarter : (0 : ℝ) ≤ 1/4 := by norm_num
  have hThreeQuarters : (0 : ℝ) ≤ 3/4 := by norm_num
  have hOne : (0 : ℝ) ≤ 1 := zero_le_one
  intro i j
  fin_cases i <;> fin_cases j <;>
    (first | exact le_rfl | exact hd0 | exact hdHalf | exact hQuarter |
      exact hThreeQuarters | exact hOne)

/-- Normalize and check every mover gain and receiver comparison in one lap.
    Label rotation in `threeLaps` gives the comparisons for the other two laps. -/
private theorem tripleLap (b : Scale) (d : ℝ) (hd : 1 ≤ d)
    (hb2 : b 2 = 1+d) (hb3 : b 3 = 1) (hb4 : b 4 = 1) :
    ∀ t : Fin 8, Step b (tripleNet d) (lap 4 t.val) (lap 4 (t.val+1)) := by
  intro t
  refine ⟨Fin.ofNat 8 (t.val + 1), ?_, ?_, ?_, ?_⟩
  · fin_cases t <;> decide
  · intro j hj
    fin_cases t <;> fin_cases j <;> (first | decide | exact False.elim (hj rfl))
  · fin_cases t <;>
      simp only [pay_as_sum, Fin.sum_univ_succ, Fin.sum_univ_zero] <;>
      norm_num [tripleNet, lap, Fin.ofNat, hb2, hb3, hb4] <;>
      linarith only [hd]
  · intro j hj
    fin_cases t <;> fin_cases j <;>
      (first | exact False.elim ((of_decide_eq_false rfl) hj) | skip) <;>
      simp only [pay_as_sum, Fin.sum_univ_succ, Fin.sum_univ_zero] <;>
      norm_num [tripleNet, lap, Fin.ofNat, hb2, hb3, hb4] <;>
      linarith only [hd]

private theorem padLoop {V : Type} [Fintype V] (a : Scale) (n : ℕ) (w : Net V)
    (hw : Undir w) (hn : Nonneg w) {c : ℝ} (hc : 0 < c)
    (p : ℕ → V → Fin 3) (r : ℕ) (hr : 0 < r) (he : p r = p 0)
    (hs : ∀ t < r, Step (fun s => a (n+s) / c) w (p t) (p (t+1))) : Loop a :=
  ⟨_, inferInstance, _, paddedNet_undir n hw, paddedNet_nonneg n hn,
    fun t => paddedState n (p t), r, hr, congrArg (paddedState n) he,
    fun t ht => padded_step n (unnormalize hc (hs t ht))⟩

private theorem travellingWeights (R : ℝ) (hp : 0 < R) (ht : R < 2) (hn : R ≠ 1) :
    ∃ u x z y w : ℝ, 0 ≤ u ∧ 0 ≤ x ∧ 0 ≤ z ∧ 0 ≤ y ∧ 0 ≤ w ∧
      y+w < x+z ∧ u+x < R*y ∧ R*z < u+w ∧
      R*u ≤ u+x ∧ R*u ≤ u+z ∧ R*y ≤ y+u ∧ R*y ≤ y+w := by
  rcases lt_or_gt_of_ne hn with hl | hh
  · let e := R*(1-R)/4
    have he : 0 < e := by dsimp [e]; positivity
    have hex : e < R := by
      dsimp [e]
      nlinarith [sq_nonneg R]
    have hpoly : 0 < 4-2*R-R^2 := by
      nlinarith [mul_pos hp (sub_pos.mpr hl)]
    have hm : 0 < (1-R)*(4-2*R-R^2) := mul_pos (sub_pos.mpr hl) hpoly
    refine ⟨0, R-e, 3-R+2*e, 1, 2, by norm_num, by linarith, by linarith,
      by norm_num, by norm_num, by linarith, by linarith, ?_, by nlinarith,
      by nlinarith, by nlinarith, by nlinarith⟩
    dsimp [e]
    nlinarith only [hm]
  · let d := R-1
    let z := (d + 2*d/R)/2
    let x := 1-(z-d)/2
    have hd : 0 < d := by dsimp [d]; linarith
    have hd1 : d < 1 := by dsimp [d]; linarith
    have hz : d < z := by
      have h : d < 2*d/R := (lt_div_iff₀ hp).2 (by nlinarith [mul_pos hd (sub_pos.mpr ht)])
      dsimp [z]
      linarith
    have hzs : z < 2*d/R := by
      dsimp [z] at hz ⊢
      linarith
    have hgain : R*z < 2*d := by
      simpa only [mul_comm R z] using (lt_div_iff₀ hp).1 hzs
    have hslack : x-d^2 = (1-d)*(4*R^2-d)/(4*R) := by
      dsimp [x, z, d]
      field_simp
      ring
    have hpos : 0 < 4*R^2-d := by nlinarith [sq_nonneg (R-1)]
    have hxx : d^2 < x := by
      have : 0 < (1-d)*(4*R^2-d)/(4*R) := by positivity
      linarith
    have hdrel : R = 1+d := by dsimp [d]; ring
    have hx : x < 1 := by dsimp [x]; linarith
    have hz' : d^2 ≤ z := by nlinarith [mul_pos hd (sub_pos.mpr hd1)]
    refine ⟨d, x, z, 1, d, hd.le, by nlinarith [sq_nonneg d], by linarith,
      by norm_num, hd.le, ?_, ?_, by linarith, ?_, ?_, ?_, ?_⟩
    · dsimp [x]; linarith
    · rw [hdrel]; linarith
    · rw [hdrel]; nlinarith
    · rw [hdrel]; nlinarith
    · rw [hdrel]; ring_nf; exact le_rfl
    · rw [hdrel]; ring_nf; exact le_rfl

theorem travellingLoop (a : Scale) (ha : Positive a) (k : ℕ) (hk : 2 ≤ k)
    (hn : a k ≠ a (k+1)) (ht : a k < 2 * a (k+1)) : Loop a := by
  let n := k-2
  let c := a (k+1)
  let b : Scale := fun s => a (n+s) / c
  let R := a k / c
  have hc : 0 < c := ha _ (by omega)
  have hp : 0 < R := div_pos (ha _ (by omega)) hc
  have hr : R < 2 := (div_lt_iff₀ hc).2 ht
  have hnr : R ≠ 1 := by
    intro h
    apply hn
    simpa [R, c, div_eq_iff hc.ne'] using h
  have hb2 : b 2 = R := by simp [b, R, n, show k-2+2 = k by omega]
  have hb3 : b 3 = 1 := by simp [b, c, n, hc.ne', show k-2+3 = k+1 by omega]
  obtain ⟨u,x,z,y,w,hu,hx,hz,hy,hw,hX,hma,hmb,hxi,hzi,hui,hwi⟩ :=
    travellingWeights R hp hr hnr
  obtain ⟨p,hrp,hep,hsp⟩ := threeLaps (lap 3) 6 (by decide)
    (by funext i; fin_cases i <;> decide)
    (fun t ht => pairLap b R u x z y w hb2 hb3 hy hp.le hX hma hmb hxi hzi hui hwi ⟨t, ht⟩)
  exact padLoop a n (pairNet u x z y w) (pairUndir ..) (pairNonneg hu hx hz hy hw)
    hc p 18 hrp hep hsp

theorem tripleLoop (a : Scale) (ha : Positive a) (k : ℕ) (hk : 2 ≤ k)
    (hs : 2 * a (k+1) ≤ a k) (hf : a (k+1) = a (k+2)) : Loop a := by
  let n := k-2
  let c := a (k+1)
  let b : Scale := fun s => a (n+s) / c
  let d := a k / c - 1
  have hc : 0 < c := ha _ (by omega)
  have hratio : 2 ≤ a k / c := (le_div_iff₀ hc).2 hs
  have hd : 1 ≤ d := by dsimp [d]; linarith
  have hb2 : b 2 = 1+d := by
    simp [b, d, n, show k-2+2 = k by omega]
  have hb3 : b 3 = 1 := by simp [b, c, n, hc.ne', show k-2+3 = k+1 by omega]
  have hb4 : b 4 = 1 := by simp [b, c, n, hc.ne', show k-2+4 = k+2 by omega, ← hf]
  obtain ⟨p,hrp,hep,hsp⟩ := threeLaps (lap 4) 8 (by decide)
    (by funext i; fin_cases i <;> decide) (fun t ht => tripleLap b d hd hb2 hb3 hb4 ⟨t, ht⟩)
  exact padLoop a n (tripleNet d) (tripleUndir d) (tripleNonneg d hd)
    hc p 24 hrp hep hsp

end Club

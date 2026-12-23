import FoxLi.Average

set_option linter.unusedSectionVars false

/-! The averages of the wrong-colour potential and of the inheritance potential. -/

namespace FoxLi
open Finset Classical

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

namespace Arena
variable {n : ℕ} {A : Arena V ι n}
variable {j : ℕ} {s : St V ι n} {x : Fin n} {i0 : ι} {k : Fin n → ι → V → V → ℝ}

/-- Two updates by the same image, the second one external. -/
lemma pair_avg (h : A.Inv j s) (hj : j ≤ n) (hx : x.val = j) (hk : Mult A j s x i0 k)
    (hl : A.live j s x i0) {y z : Fin n} (hy : j ≤ y.val) (hz : j ≤ z.val) {i i' : ι}
    (hi' : i' ≠ i0) (W : V → V → ℝ) (W0 : ∀ a b, 0 ≤ W a b) (W1 : ∀ a b, W a b ≤ 1) :
    ∑ u, s.μ x i0 u * ∑ a, s.μ y i a * k y i u a * ∑ b, s.μ z i' b * k z i' u b * W a b
      ≤ ∑ a, s.μ y i a * ∑ b, s.μ z i' b * W a b + 2 * A.Km * (A.α * A.α * A.δ) := by
  have hKm := A.Km1
  have hα := A.hα
  have aad : 0 ≤ A.α * A.α * A.δ := mul_nonneg (mul_nonneg A.hα A.hα) A.hδ
  -- fix the vertex `a` and replace the external multiplier
  have one : ∀ a, ∑ u, s.μ x i0 u * k y i u a * ∑ b, s.μ z i' b * k z i' u b * W a b
      ≤ (∑ u, s.μ x i0 u * k y i u a) * ∑ b, s.μ z i' b * W a b
        + A.Km * (A.α * A.α * A.δ) := by
    intro a
    have b0 : ∀ b, 0 ≤ s.μ z i' b * W a b := fun b => mul_nonneg (h.pos _ _ _) (W0 _ _)
    have b1 : ∀ b, s.μ z i' b * W a b ≤ A.α := fun b =>
      (mul_le_of_le_one_right (h.pos _ _ _) (W1 _ _)).trans (h.atom hj hz _ _)
    by_cases hE : A.E x z
    · have key := ext_upper (A.spread x z hE) (mul_nonneg hα (by linarith : 0 ≤ A.Km)) hα
        (a := fun u => s.μ x i0 u * k y i u a) (fun u => mul_nonneg (h.pos _ _ _) (hk.k0 _ _ _ _))
        (fun u => mul_le_mul (h.atom hj hx.ge _ _) (hk.kK _ _ _ _) (hk.k0 _ _ _ _) hα) b0 b1
      refine le_trans (le_of_eq ?_) (key.trans (le_of_eq ?_))
      · refine sum_congr rfl fun u _ => ?_
        congr 1
        refine sum_congr rfl fun b _ => ?_
        simp only [hk.ext z i' hi', star, ite_eq_left hE]; ring
      · ring
    · have : ∑ u, s.μ x i0 u * k y i u a * ∑ b, s.μ z i' b * k z i' u b * W a b
          = (∑ u, s.μ x i0 u * k y i u a) * ∑ b, s.μ z i' b * W a b := by
        rw [sum_mul]
        refine sum_congr rfl fun u _ => ?_
        simp only [hk.ext z i' hi', star, ite_eq_right hE, mul_one]
      rw [this]
      have := mul_nonneg (by linarith : 0 ≤ A.Km) aad
      linarith
  have e1 : ∑ u, s.μ x i0 u * ∑ a, s.μ y i a * k y i u a * ∑ b, s.μ z i' b * k z i' u b * W a b
      = ∑ a, s.μ y i a * ∑ u, s.μ x i0 u * k y i u a * ∑ b, s.μ z i' b * k z i' u b * W a b := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun u _ => sum_congr rfl fun b _ => by ring
  have sy := h.sum_le hy i
  have upd := upd_avg h hj hx hk hl (y := y) i (b := fun a => s.μ y i a * ∑ b, s.μ z i' b * W a b)
    (fun a => mul_nonneg (h.pos _ _ _) (sum_nonneg fun b _ => mul_nonneg (h.pos _ _ _) (W0 _ _)))
    (fun a => by
      refine (mul_le_of_le_one_right (h.pos _ _ _) ?_).trans (h.atom hj hy _ _)
      exact (sum_le_sum fun b _ => mul_le_of_le_one_right (h.pos _ _ _) (W1 _ _)).trans
        (h.sum_le hz i'))
  rw [e1]
  calc _ ≤ ∑ a, s.μ y i a * ((∑ u, s.μ x i0 u * k y i u a) * ∑ b, s.μ z i' b * W a b
        + A.Km * (A.α * A.α * A.δ)) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (one a) (h.pos _ _ _)
    _ = ∑ u, s.μ x i0 u * ∑ a, (s.μ y i a * ∑ b, s.μ z i' b * W a b) * k y i u a
        + (∑ a, s.μ y i a) * (A.Km * (A.α * A.α * A.δ)) := by
        have t : ∀ a, s.μ y i a * ((∑ u, s.μ x i0 u * k y i u a) * ∑ b, s.μ z i' b * W a b
              + A.Km * (A.α * A.α * A.δ))
            = ∑ u, s.μ x i0 u * ((s.μ y i a * ∑ b, s.μ z i' b * W a b) * k y i u a)
              + s.μ y i a * (A.Km * (A.α * A.α * A.δ)) := by
          intro a
          generalize ∑ b, s.μ z i' b * W a b = S
          rw [mul_add, sum_mul, mul_sum]
          congr 1
          exact sum_congr rfl fun u _ => by ring
        simp only [t, sum_add_distrib, ← sum_mul]
        congr 1
        rw [sum_comm]
        exact sum_congr rfl fun u _ => by rw [mul_sum]
    _ ≤ (∑ a, s.μ y i a * ∑ b, s.μ z i' b * W a b + A.α * A.α * A.δ)
        + 1 * (A.Km * (A.α * A.α * A.δ)) :=
        add_le_add upd (mul_le_mul_of_nonneg_right sy (mul_nonneg (by linarith) aad))
    _ ≤ _ := by nlinarith

section one
variable (h : A.Inv j s) (hj : j < n) (hx : x.val = j) (hk : Mult A j s x i0 k)
  (hl : A.live j s x i0)

include h hj hx hk hl in
/-- The wrong colour expected on one edge with stipulated parts. -/
lemma T_avg {y z : Fin n} (hE : A.E y z) {i i' : ι} (hii : i ≠ i') :
    ∑ u, s.μ x i0 u * A.Tm (j+1) (hat s x i0 k u) y z i i'
      ≤ A.Tm j s y z i i' + 2 * A.P * A.Km * (A.α * A.α * A.δ) := by
  have hP := A.hP
  have hKm := A.Km1
  have aad : 0 ≤ A.α * A.α * A.δ := mul_nonneg (mul_nonneg A.hα A.hα) A.hδ
  have e0 : 0 ≤ 2 * A.P * A.Km * (A.α * A.α * A.δ) := by positivity
  have e1 : A.α * A.α * A.δ ≤ 2 * A.P * A.Km * (A.α * A.α * A.δ) := by
    have : 1 ≤ 2 * A.P * A.Km := by nlinarith
    exact le_mul_of_one_le_left aad this
  have ρs : ∑ u, s.μ x i0 u = 1 := h.sum1 x hx.ge i0 hl
  have hyz := A.E_lt y z hE
  rw [Fin.lt_def] at hyz
  rcases lt_trichotomy z.val j with hz | hz | hz
  · -- both endpoints placed earlier
    have ny : y ≠ x := fun e => by subst e; omega
    have nz : z ≠ x := fun e => by subst e; omega
    have : ∀ u, A.Tm (j+1) (hat s x i0 k u) y z i i' = A.Tm j s y z i i' := by
      intro u
      simp only [Tm, hat, ite_eq_left hz, ite_eq_left (by omega : z.val < j+1),
        Function.update_of_ne ny, Function.update_of_ne nz]
    simp only [this]
    rw [← sum_mul, ρs, one_mul]; linarith
  · -- `z` is placed now
    have zx : z = x := Fin.ext (hz.trans hx.symm)
    subst zx
    have ny : y ≠ z := fun e => by subst e; omega
    have t1 : A.Tm j s y z i i'
        = ind (s.part y = i) * ∑ v, s.μ z i' v * ind (A.Bl y z (s.φ y) v) := by
      simp only [Tm, ite_eq_right (by omega : ¬ z.val < j), ite_eq_left (by omega : y.val < j)]
    have t2 : ∀ u, A.Tm (j+1) (hat s z i0 k u) y z i i'
        = ind (s.part y = i ∧ i0 = i' ∧ A.Bl y z (s.φ y) u) := by
      intro u
      simp only [Tm, hat, ite_eq_left (by omega : z.val < j+1), Function.update_of_ne ny,
        Function.update_self]
    simp only [t1, t2]
    by_cases c : s.part y = i ∧ i0 = i'
    · obtain ⟨c1, c2⟩ := c
      subst c2
      simp only [c1, true_and, ind_true, one_mul]
      linarith
    · have : ∀ u, ind (s.part y = i ∧ i0 = i' ∧ A.Bl y z (s.φ y) u) = 0 := fun u =>
        ind_false fun e => c ⟨e.1, e.2.1⟩
      simp only [this, mul_zero, sum_const_zero]
      exact add_nonneg (mul_nonneg (ind_nonneg _)
        (sum_nonneg fun v _ => mul_nonneg (h.pos _ _ _) (ind_nonneg _))) e0
  · -- `z` still to come
    have nz : z ≠ x := fun e => by subst e; omega
    have xz : x < z := by rw [Fin.lt_def]; omega
    have hz' : ¬ z.val < j + 1 := by omega
    have hz'' : ¬ z.val < j := by omega
    rcases lt_trichotomy y.val j with hy | hy | hy
    · have ny : y ≠ x := fun e => by subst e; omega
      simp only [Tm, hat, ite_eq_right hz', ite_eq_right hz'', ite_eq_left hy,
        ite_eq_left (by omega : y.val < j+1), Function.update_of_ne ny, ite_eq_left xz]
      have := upd_avg h hj.le hx hk hl (y := z) i'
        (b := fun v => s.μ z i' v * ind (A.Bl y z (s.φ y) v))
        (fun v => mul_nonneg (h.pos _ _ _) (ind_nonneg _))
        (fun v => (mul_le_of_le_one_right (h.pos _ _ _) (ind_le_one _)).trans
          (h.atom hj.le hz.le _ _))
      have i1 := ind_le_one (s.part y = i)
      have i0' := ind_nonneg (s.part y = i)
      calc _ = ind (s.part y = i) * ∑ u, s.μ x i0 u *
            ∑ v, s.μ z i' v * ind (A.Bl y z (s.φ y) v) * k z i' u v := by
            rw [mul_sum]
            refine sum_congr rfl fun u _ => ?_
            rw [mul_left_comm]; congr 2
            exact sum_congr rfl fun v _ => by ring
        _ ≤ ind (s.part y = i) * (∑ v, s.μ z i' v * ind (A.Bl y z (s.φ y) v)
              + A.α * A.α * A.δ) := mul_le_mul_of_nonneg_left this i0'
        _ ≤ _ := by nlinarith
    · -- `y` is placed now
      have yx : y = x := Fin.ext (hy.trans hx.symm)
      subst yx
      simp only [Tm, hat, ite_eq_right hz', ite_eq_right hz'', ite_eq_right (by omega : ¬ y.val < j),
        ite_eq_left (by omega : y.val < j+1), Function.update_self, ite_eq_left xz]
      by_cases c : i0 = i
      · subst c
        simp only [ind_true, one_mul]
        have : ∑ u, s.μ y i0 u * ∑ v, s.μ z i' v * k z i' u v * ind (A.Bl y z u v)
            ≤ A.P * ∑ u, s.μ y i0 u * ∑ v, s.μ z i' v * ind (A.Bl y z u v) := by
          rw [mul_sum]
          refine sum_le_sum fun u _ => ?_
          rw [mul_left_comm]
          refine mul_le_mul_of_nonneg_left ?_ (h.pos _ _ _)
          rw [mul_sum]
          refine sum_le_sum fun v _ => ?_
          rw [hk.ext z i' (Ne.symm hii)]
          have := star_le (s := A.E y z) (R := A.R y z) hP u v
          calc _ = s.μ z i' v * ind (A.Bl y z u v) * star (A.E y z) (A.R y z) A.P u v := by ring
            _ ≤ s.μ z i' v * ind (A.Bl y z u v) * A.P :=
              mul_le_mul_of_nonneg_left this (mul_nonneg (h.pos _ _ _) (ind_nonneg _))
            _ = _ := by ring
        linarith
      · simp only [ind_false c, zero_mul, mul_zero, sum_const_zero]
        exact add_nonneg (mul_nonneg (by linarith) (sum_nonneg fun u _ => mul_nonneg (h.pos _ _ _)
          (sum_nonneg fun v _ => mul_nonneg (h.pos _ _ _) (ind_nonneg _)))) e0
    · -- both endpoints still to come
      have xy : x < y := by rw [Fin.lt_def]; omega
      simp only [Tm, hat, ite_eq_right hz', ite_eq_right hz'', ite_eq_right (by omega : ¬ y.val < j),
        ite_eq_right (by omega : ¬ y.val < j+1), ite_eq_left xy, ite_eq_left xz]
      have key : ∑ u, s.μ x i0 u * ∑ a, s.μ y i a * k y i u a *
            ∑ b, s.μ z i' b * k z i' u b * ind (A.Bl y z a b)
          ≤ ∑ a, s.μ y i a * ∑ b, s.μ z i' b * ind (A.Bl y z a b)
            + 2 * A.Km * (A.α * A.α * A.δ) := by
        by_cases c : i' = i0
        · have hi : i ≠ i0 := fun e => hii (e.trans c.symm)
          have := pair_avg h hj.le hx hk hl hz.le hy.le (i := i') (i' := i) hi
            (fun b a => ind (A.Bl y z a b)) (fun _ _ => ind_nonneg _) (fun _ _ => ind_le_one _)
          refine le_trans (le_of_eq ?_) (this.trans (le_of_eq ?_))
          · refine sum_congr rfl fun u _ => ?_
            congr 1
            simp only [mul_sum]; rw [sum_comm]
            exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
          · congr 1
            simp only [mul_sum]; rw [sum_comm]
            exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
        · exact pair_avg h hj.le hx hk hl hy.le hz.le (i := i) (i' := i') c
            (fun a b => ind (A.Bl y z a b)) (fun _ _ => ind_nonneg _) (fun _ _ => ind_le_one _)
      calc _ = A.P * ∑ u, s.μ x i0 u * ∑ a, s.μ y i a * k y i u a *
            ∑ b, s.μ z i' b * k z i' u b * ind (A.Bl y z a b) := by
            rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
        _ ≤ A.P * (∑ a, s.μ y i a * ∑ b, s.μ z i' b * ind (A.Bl y z a b)
            + 2 * A.Km * (A.α * A.α * A.δ)) := mul_le_mul_of_nonneg_left key (by linarith)
        _ = _ := by ring

include h hj hx hk hl in
lemma P2_avg :
    ∑ u, s.μ x i0 u * A.P2 (j+1) (hat s x i0 k u)
      ≤ A.P2 j s + n ^ 2 * Fintype.card ι ^ 2 * (2 * A.P * A.Km * (A.α * A.α * A.δ)) := by
  have hP := A.hP
  have hKm := A.Km1
  have aad : 0 ≤ A.α * A.α * A.δ := mul_nonneg (mul_nonneg A.hα A.hα) A.hδ
  set e := 2 * A.P * A.Km * (A.α * A.α * A.δ) with he
  have e0 : 0 ≤ e := by positivity
  unfold P2
  have tot : (n:ℝ) ^ 2 * Fintype.card ι ^ 2 * e
      = ∑ _y : Fin n, ∑ _z : Fin n, ∑ _i : ι, ∑ _i' : ι, e := by simp; ring
  rw [tot]
  simp only [mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  by_cases hE : A.E y z
  · simp only [ite_eq_left hE, mul_sum]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [sum_comm, ← sum_add_distrib]
    refine sum_le_sum fun i' _ => ?_
    by_cases hii : i ≠ i'
    · simp only [ite_eq_left hii]
      exact T_avg h hj hx hk hl hE hii
    · simp only [ite_eq_right hii, mul_zero, sum_const_zero]; linarith
  · simp only [ite_eq_right hE, mul_zero, sum_const_zero, zero_add]
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => e0

include hx in
/-- One step changes the auxiliary measure by an external star or not at all. -/
lemma nu_hat (y : Fin n) (i : ι) (u v : V) :
    A.nu (j+1) (hat s x i0 k u) y i v
      = A.nu j s y i v * star (A.E x y ∧ i0 ≠ i) (A.R x y) A.P u v := by
  unfold nu
  rw [mul_assoc]
  congr 1
  rw [← mul_prod_erase univ _ (mem_univ x), ← mul_prod_erase univ (fun z : Fin n =>
    if z.val < j ∧ A.E z y ∧ s.part z ≠ i then A.P * ind (A.R z y (s.φ z) v) else 1) (mem_univ x)]
  have e1 : ¬ (x.val < j ∧ A.E x y ∧ s.part x ≠ i) := by omega
  rw [ite_eq_right e1, one_mul, mul_comm]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine prod_congr rfl fun z hz => ?_
    have nz : z ≠ x := ne_of_mem_erase hz
    have : z.val ≠ j := fun e => nz (Fin.ext (e.trans hx.symm))
    have iff1 : z.val < j + 1 ↔ z.val < j := by omega
    simp only [hat, Function.update_of_ne nz, iff1]
  · simp only [hat, Function.update_self, star, (by omega : x.val < j + 1), true_and]
    split_ifs <;> rfl

include h hj hx hk hl in
lemma P3_avg :
    ∑ u, s.μ x i0 u * A.P3 (j+1) (hat s x i0 k u)
      ≤ A.P3 j s + n ^ 2 * ∑ i, A.W i * (2 * loss (Fintype.card V) A.α A.P A.δ A.η A.κ A.m) := by
  have ρs : ∑ u, s.μ x i0 u = 1 := h.sum1 x hx.ge i0 hl
  have : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    simp at ρs
  set e := 2 * loss (Fintype.card V) A.α A.P A.δ A.η A.κ A.m
  have e0 : 0 ≤ e := by
    have := A.hP; have := A.hα; have := A.hη; have := A.hκ; have := A.hδ
    simp only [e, loss]; positivity
  have we : 0 ≤ ∑ i, A.W i * e := sum_nonneg fun i _ => mul_nonneg (A.hW i) e0
  unfold P3
  have tot : (n:ℝ) ^ 2 * ∑ i, A.W i * e = ∑ _y : Fin n, ∑ _z : Fin n, ∑ i, A.W i * e := by
    simp; ring
  rw [tot]
  simp only [mul_sum]
  rw [sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  rw [sum_comm, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  by_cases hE : A.E y z ∧ j + 1 ≤ y.val
  · simp only [ite_eq_left hE, ite_eq_left (⟨hE.1, by omega⟩ : A.E y z ∧ j ≤ y.val), mul_sum]
    rw [sum_comm, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have fe : ∀ u w, A.nu (j+1) (hat s x i0 k u) w i
        = fun v => A.nu j s w i v * star (A.E x w ∧ i0 ≠ i) (A.R x w) A.P u v :=
      fun u w => funext fun v => nu_hat hx w i u v
    simp only [fe]
    have := inherit_two (s₁ := A.E x y ∧ i0 ≠ i) (s₂ := A.E x z ∧ i0 ≠ i)
      (fun c => A.spread x y c.1) (fun c => A.spread x z c.1) A.hP A.hδ A.hη A.hκ A.hm
      (A.F_abs y z i) A.hα A.hB (fun u => h.pos x i0 u) (h.atom hj.le hx.ge i0) ρs
      (A.nu_nonneg j s y i) (A.nu_atom j s y i) (A.nu_nonneg j s z i) (A.nu_atom j s z i)
    calc _ = A.W i * ∑ u, s.μ x i0 u * D (A.F y z i)
          (fun v => A.nu j s y i v * star (A.E x y ∧ i0 ≠ i) (A.R x y) A.P u v)
          (fun v => A.nu j s z i v * star (A.E x z ∧ i0 ≠ i) (A.R x z) A.P u v) := by
          rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
      _ ≤ A.W i * (D (A.F y z i) (A.nu j s y i) (A.nu j s z i) + e) :=
          mul_le_mul_of_nonneg_left this (A.hW i)
      _ = _ := by ring
  · simp only [ite_eq_right hE, mul_zero, sum_const_zero]
    refine add_nonneg ?_ we
    split_ifs
    · exact sum_nonneg fun i _ => mul_nonneg (A.hW i) (D_nonneg _ _ _)
    · exact le_rfl

include h hj hx hk hl in
theorem pot_avg :
    ∑ u, s.μ x i0 u * A.pot (j+1) (hat s x i0 k u) ≤ A.pot j s + 1 / (8 * n) := by
  have p1 := mul_le_mul_of_nonneg_left (P1_avg h hj hx hk hl) A.hc1
  have p2 := P2_avg h hj hx hk hl
  have p3 := P3_avg h hj hx hk hl
  have e : ∑ u, s.μ x i0 u * A.pot (j+1) (hat s x i0 k u)
      = A.c1 * ∑ u, s.μ x i0 u * A.P1 (j+1) (hat s x i0 k u)
        + ∑ u, s.μ x i0 u * A.P2 (j+1) (hat s x i0 k u)
        + ∑ u, s.μ x i0 u * A.P3 (j+1) (hat s x i0 k u) := by
    rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun u _ => by unfold pot; ring
  have := A.errs
  rw [e]; unfold pot
  nlinarith

end one
end Arena
end FoxLi

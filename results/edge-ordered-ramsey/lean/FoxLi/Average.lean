import FoxLi.Arena

set_option linter.unusedSectionVars false

/-! The average of the potential over the image of the next vertex. -/

namespace FoxLi
open Finset Classical

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]

namespace Arena
variable {n : ℕ} {A : Arena V ι n}

/-- The multipliers used when the vertex `x` is placed in part `i0`. -/
structure Mult (A : Arena V ι n) (j : ℕ) (s : St V ι n) (x : Fin n) (i0 : ι)
    (k : Fin n → ι → V → V → ℝ) : Prop where
  k0 : ∀ y i u v, 0 ≤ k y i u v
  kK : ∀ y i u v, k y i u v ≤ A.Km
  row : ∀ y, x < y → ∀ u, ∑ v, s.μ y i0 v * k y i0 u v ≤ 1
  col : ∀ y v, ∑ u, s.μ x i0 u * k y i0 u v ≤ 1
  ext : ∀ y i, i ≠ i0 → ∀ u v, k y i u v = star (A.E x y) (A.R x y) A.P u v

/-- The state after placing `x` at `u`, before normalization. -/
noncomputable def hat (s : St V ι n) (x : Fin n) (i0 : ι) (k : Fin n → ι → V → V → ℝ) (u : V) :
    St V ι n where
  φ := Function.update s.φ x u
  part := Function.update s.part x i0
  μ := fun y i v => if x < y then s.μ y i v * k y i u v else 0

variable {j : ℕ} {s : St V ι n} {x : Fin n} {i0 : ι} {k : Fin n → ι → V → V → ℝ}

lemma hat_nonneg (h : A.Inv j s) (hk : Mult A j s x i0 k) (u : V) (y : Fin n) (i : ι) (v : V) :
    0 ≤ (hat s x i0 k u).μ y i v := by
  simp only [hat]; split_ifs
  · exact mul_nonneg (h.pos _ _ _) (hk.k0 _ _ _ _)
  · exact le_rfl

/-- One update does not raise the average of a mass by more than the discrepancy. -/
lemma upd_avg (h : A.Inv j s) (hj : j ≤ n) (hx : x.val = j) (hk : Mult A j s x i0 k)
    (hl : A.live j s x i0) {y : Fin n} (i : ι) {b : V → ℝ} (b0 : ∀ v, 0 ≤ b v)
    (b1 : ∀ v, b v ≤ A.α) :
    ∑ u, s.μ x i0 u * ∑ v, b v * k y i u v ≤ ∑ v, b v + A.α * A.α * A.δ := by
  have ρs : ∑ u, s.μ x i0 u = 1 := h.sum1 x hx.ge i0 hl
  have e0 : 0 ≤ A.α * A.α * A.δ := mul_nonneg (mul_nonneg A.hα A.hα) A.hδ
  by_cases hi : i = i0
  · subst hi
    have : ∑ u, s.μ x i u * ∑ v, b v * k y i u v = ∑ v, b v * ∑ u, s.μ x i u * k y i u v := by
      simp only [mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by ring
    rw [this]
    have : ∑ v, b v * ∑ u, s.μ x i u * k y i u v ≤ ∑ v, b v :=
      sum_le_sum fun v _ => mul_le_of_le_one_right (b0 v) (hk.col y v)
    linarith
  · simp only [hk.ext y i hi, star]
    split_ifs with hE
    · have := ext_upper (A.spread x y hE) A.hα A.hα (a := s.μ x i0) (b := b)
        (fun u => h.pos _ _ _) (fun u => h.atom hj hx.ge _ _) b0 b1
      rw [ρs, one_mul] at this
      exact this
    · simp only [mul_one]
      rw [← sum_mul, ρs, one_mul]
      linarith

section one
variable (h : A.Inv j s) (hj : j < n) (hx : x.val = j) (hk : Mult A j s x i0 k)
  (hl : A.live j s x i0)

/-- One summand of the expected number of marks. -/
noncomputable def bt (A : Arena V ι n) (j : ℕ) (s : St V ι n) (y : Fin n) (i : ι) (z : Fin n) : ℝ :=
  if A.E z y then
    (if z.val < j then ind (s.part z = i ∧ s.φ z ∈ A.C z y i) else ∑ v ∈ A.C z y i, s.μ z i v)
    else 0

lemma Bm_eq (j : ℕ) (s : St V ι n) (y : Fin n) (i : ι) :
    A.Bm j s y i = ∑ z, bt A j s y i z := rfl

include h in
lemma bt_nonneg (y : Fin n) (i : ι) (z : Fin n) : 0 ≤ bt A j s y i z := by
  unfold bt; split_ifs
  · exact ind_nonneg _
  · exact sum_nonneg fun v _ => h.pos _ _ _
  · exact le_rfl

include hx in
lemma bt_hat (y : Fin n) (i : ι) (z : Fin n) (u : V) :
    bt A (j+1) (hat s x i0 k u) y i z
      = if A.E z y then
          (if z.val < j then ind (s.part z = i ∧ s.φ z ∈ A.C z y i)
            else if z = x then ind (i0 = i ∧ u ∈ A.C x y i)
            else ∑ v ∈ A.C z y i, s.μ z i v * k z i u v)
        else 0 := by
  unfold bt
  by_cases hE : A.E z y
  · rw [ite_eq_left hE, ite_eq_left hE]
    by_cases h1 : z.val < j
    · have hne : z ≠ x := fun e => by subst e; omega
      rw [ite_eq_left h1, ite_eq_left (by omega)]
      simp [hat, Function.update_of_ne hne]
    · rw [ite_eq_right h1]
      by_cases h2 : z = x
      · subst h2
        rw [ite_eq_left rfl, ite_eq_left (by omega)]
        simp [hat]
      · have h3 : x < z := by
          have : z.val ≠ x.val := fun e => h2 (Fin.ext e)
          rw [Fin.lt_def]; omega
        rw [ite_eq_right h2, ite_eq_right (by rw [Fin.lt_def] at h3; omega)]
        simp [hat, h3]
  · rw [ite_eq_right hE, ite_eq_right hE]

include h hj hx hk in
lemma bt_hat_le (y : Fin n) (i : ι) (z : Fin n) (u : V) :
    bt A (j+1) (hat s x i0 k u) y i z ≤ A.P := by
  have hP := A.hP
  rw [bt_hat hx]
  split_ifs with h1 h2 h3
  · exact (ind_le_one _).trans hP
  · exact (ind_le_one _).trans hP
  · have h4 : x < z := by
      have : z.val ≠ x.val := fun e => h3 (Fin.ext e)
      rw [Fin.lt_def]; omega
    have le1 : ∑ v ∈ A.C z y i, s.μ z i v * k z i u v ≤ ∑ v, s.μ z i v * k z i u v :=
      sum_le_univ_sum_of_nonneg fun v => mul_nonneg (h.pos _ _ _) (hk.k0 _ _ _ _)
    refine le1.trans ?_
    by_cases hi : i = i0
    · subst hi; exact (hk.row z h4 u).trans hP
    · calc _ ≤ ∑ v, s.μ z i v * A.P := by
            refine sum_le_sum fun v _ => mul_le_mul_of_nonneg_left ?_ (h.pos _ _ _)
            rw [hk.ext z i hi]; exact star_le hP _ _
        _ = (∑ v, s.μ z i v) * A.P := by rw [sum_mul]
        _ ≤ A.P := mul_le_of_le_one_left (by linarith)
            (h.sum_le (by rw [Fin.lt_def] at h4; omega) i)
  · linarith

include h hj hx hk hl in
/-- In the pivot's own part the expected number of marks does not rise. -/
lemma bt_own (y z : Fin n) :
    ∑ u, s.μ x i0 u * bt A (j+1) (hat s x i0 k u) y i0 z ≤ bt A j s y i0 z := by
  have ρs : ∑ u, s.μ x i0 u = 1 := h.sum1 x hx.ge i0 hl
  simp only [bt_hat hx]
  unfold bt
  split_ifs with h1 h2 h3
  · rw [← sum_mul, ρs, one_mul]
  · subst h3
    simp only [true_and]
    have : ∀ u, s.μ z i0 u * ind (u ∈ A.C z y i0) = if u ∈ A.C z y i0 then s.μ z i0 u else 0 := by
      intro u; unfold ind; split_ifs <;> simp
    simp only [this, sum_ite_mem, univ_inter, le_refl]
  · have : ∑ u, s.μ x i0 u * ∑ v ∈ A.C z y i0, s.μ z i0 v * k z i0 u v
        = ∑ v ∈ A.C z y i0, s.μ z i0 v * ∑ u, s.μ x i0 u * k z i0 u v := by
      simp only [mul_sum]; rw [sum_comm]
      exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by ring
    rw [this]
    exact sum_le_sum fun v _ => mul_le_of_le_one_right (h.pos _ _ _) (hk.col z v)
  · simp

include h hj hx hk hl in
/-- In another part the change is nearly uncorrelated with any bounded weight. -/
lemma bt_other (y z : Fin n) {i : ι} (hi : i ≠ i0) {H : V → ℝ} {Hm : ℝ} (H0 : ∀ u, 0 ≤ H u)
    (H1 : ∀ u, H u ≤ Hm) :
    ∑ u, s.μ x i0 u * H u * (bt A (j+1) (hat s x i0 k u) y i z - bt A j s y i z)
      ≤ A.α * Hm * A.α * A.δ := by
  obtain ⟨u0⟩ : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    have := h.sum1 x hx.ge i0 hl
    simp at this
  have Hm0 : 0 ≤ Hm := (H0 u0).trans (H1 u0)
  have r0 : 0 ≤ A.α * Hm * A.α * A.δ :=
    mul_nonneg (mul_nonneg (mul_nonneg A.hα Hm0) A.hα) A.hδ
  have a0 : ∀ u, 0 ≤ s.μ x i0 u * H u := fun u => mul_nonneg (h.pos _ _ _) (H0 u)
  simp only [bt_hat hx]
  unfold bt
  split_ifs with h1 h2 h3
  · simpa using r0
  · refine le_trans (sum_nonpos fun u _ => ?_) r0
    refine mul_nonpos_of_nonneg_of_nonpos (a0 u) ?_
    rw [ind_false (fun e => hi e.1.symm), zero_sub]
    exact neg_nonpos.mpr (sum_nonneg fun v _ => h.pos _ _ _)
  · have hz : j ≤ z.val := not_lt.mp h2
    simp only [hk.ext z i hi, star]
    split_ifs with hE
    · let b : V → ℝ := fun v => if v ∈ A.C z y i then s.μ z i v else 0
      have b0 : ∀ v, 0 ≤ b v := fun v => by simp only [b]; split_ifs; exacts [h.pos _ _ _, le_rfl]
      have b1 : ∀ v, b v ≤ A.α := fun v => by
        simp only [b]; split_ifs; exacts [h.atom hj.le hz _ _, A.hα]
      have key := ext_upper (A.spread x z hE) (mul_nonneg A.hα Hm0) A.hα a0
        (fun u => mul_le_mul (h.atom hj.le hx.ge _ _) (H1 u) (H0 u) A.hα) b0 b1
      have e1 : ∀ f : V → ℝ, ∑ v, b v * f v = ∑ v ∈ A.C z y i, s.μ z i v * f v := by
        intro f
        simp only [b, ite_mul, zero_mul, sum_ite_mem, univ_inter]
      have e2 : ∑ v, b v = ∑ v ∈ A.C z y i, s.μ z i v := by
        simp only [b, sum_ite_mem, univ_inter]
      simp only [e1, e2] at key
      simp only [mul_sub, sum_sub_distrib, ← sum_mul]
      linarith
    · simpa using r0
  · simpa using r0

include h hj hx hk hl in
lemma P1_avg :
    ∑ u, s.μ x i0 u * A.P1 (j+1) (hat s x i0 k u)
      ≤ A.P1 j s + n * (#A.sh * (A.α * A.α * A.G ^ (#A.sh + 2) * A.δ)) := by
  have hP := A.hP
  have ρs : ∑ u, s.μ x i0 u = 1 := h.sum1 x hx.ge i0 hl
  have n1 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hG1 : 1 ≤ A.G := by
    refine le_trans ?_ (A.hG i0)
    have := A.hlam i0
    have : 0 ≤ A.lam i0 * (n * A.P) := by positivity
    linarith
  have G0 : 0 ≤ A.G := by linarith
  set e := A.α * A.α * A.G ^ (#A.sh + 2) * A.δ with he
  have e0 : 0 ≤ e := by
    have := A.hα; have := A.hδ; positivity
  -- one vertex at a time
  have one : ∀ y : Fin n, ∑ u, s.μ x i0 u *
      ∏ i ∈ A.sh, (1 + A.lam i * A.Bm (j+1) (hat s x i0 k u) y i)
      ≤ ∏ i ∈ A.sh, (1 + A.lam i * A.Bm j s y i) + #A.sh * e := by
    intro y
    let g : ι → V → ℝ := fun i u => 1 + A.lam i * A.Bm (j+1) (hat s x i0 k u) y i
    let z : ι → ℝ := fun i => 1 + A.lam i * A.Bm j s y i
    have g1 : ∀ i u, 1 ≤ g i u := fun i u => fac_one (hat_nonneg h hk u) y i
    have z1 : ∀ i, 1 ≤ z i := fun i => fac_one h.pos y i
    have gG : ∀ i u, g i u ≤ A.G := by
      intro i u
      refine le_trans ?_ (A.hG i)
      have : A.Bm (j+1) (hat s x i0 k u) y i ≤ n * A.P := by
        rw [Bm_eq]
        calc _ ≤ ∑ _z : Fin n, A.P := sum_le_sum fun z _ => bt_hat_le h hj hx hk y i z u
          _ = _ := by simp
      have := mul_le_mul_of_nonneg_left this (A.hlam i)
      simp only [g]; linarith
    have own : ∑ u, s.μ x i0 u * g i0 u ≤ z i0 := by
      have : ∑ u, s.μ x i0 u * A.Bm (j+1) (hat s x i0 k u) y i0 ≤ A.Bm j s y i0 := by
        simp only [Bm_eq, mul_sum]
        rw [sum_comm]
        exact sum_le_sum fun z _ => bt_own h hj hx hk hl y z
      have e1 : ∑ u, s.μ x i0 u * g i0 u
          = 1 + A.lam i0 * ∑ u, s.μ x i0 u * A.Bm (j+1) (hat s x i0 k u) y i0 := by
        rw [← ρs, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun u _ => by simp only [g]; ring
      rw [e1]
      have := mul_le_mul_of_nonneg_left this (A.hlam i0)
      simp only [z]; linarith
    have zG : ∀ i, z i ≤ A.G := by
      intro i
      refine le_trans ?_ (A.hG i)
      have : A.Bm j s y i ≤ n * A.P := by
        rw [Bm_eq]
        calc _ ≤ ∑ _z : Fin n, A.P := by
              refine sum_le_sum fun w _ => ?_
              unfold bt
              split_ifs with a1 a2
              · exact (ind_le_one _).trans hP
              · exact ((sum_le_univ_sum_of_nonneg fun v => h.pos _ _ _).trans
                  (h.sum_le (not_lt.mp a2) i)).trans hP
              · linarith
          _ = _ := by simp
      have := mul_le_mul_of_nonneg_left this (A.hlam i)
      simp only [z]; linarith
    let S : V → ℝ := fun u => if i0 ∈ A.sh then g i0 u else 1
    let s0 : ℝ := if i0 ∈ A.sh then z i0 else 1
    have S1 : ∀ u, 1 ≤ S u := fun u => by simp only [S]; split_ifs; exacts [g1 _ _, le_rfl]
    have SG : ∀ u, S u ≤ A.G := fun u => by simp only [S]; split_ifs; exacts [gG _ _, hG1]
    have avgS : ∑ u, s.μ x i0 u * S u ≤ s0 := by
      simp only [S, s0]; split_ifs
      · exact own
      · simp [ρs]
    have dev : ∀ i ∈ A.sh.erase i0, ∀ H : V → ℝ, (∀ u, 0 ≤ H u) →
        (∀ u, H u ≤ A.G * A.G ^ (A.sh.erase i0).card) →
        ∑ u, s.μ x i0 u * H u * (g i u - z i) ≤ e := by
      intro i hi H H0 H1
      have hne : i ≠ i0 := ne_of_mem_erase hi
      have hc : (A.sh.erase i0).card ≤ #A.sh := card_le_card (erase_subset _ _)
      set Hm := A.G * A.G ^ (A.sh.erase i0).card
      have Hm0 : 0 ≤ Hm := by positivity
      have r0 : 0 ≤ A.α * Hm * A.α * A.δ :=
        mul_nonneg (mul_nonneg (mul_nonneg A.hα Hm0) A.hα) A.hδ
      have e1 : ∑ u, s.μ x i0 u * H u * (g i u - z i)
          = A.lam i * ∑ w, ∑ u, s.μ x i0 u * H u
              * (bt A (j+1) (hat s x i0 k u) y i w - bt A j s y i w) := by
        rw [sum_comm, mul_sum]
        refine sum_congr rfl fun u _ => ?_
        rw [← mul_sum, sum_sub_distrib, ← Bm_eq, ← Bm_eq]
        simp only [g, z]; ring
      have e2 : ∑ w, ∑ u, s.μ x i0 u * H u
              * (bt A (j+1) (hat s x i0 k u) y i w - bt A j s y i w)
          ≤ n * (A.α * Hm * A.α * A.δ) := by
        calc _ ≤ ∑ _w : Fin n, A.α * Hm * A.α * A.δ :=
              sum_le_sum fun w _ => bt_other h hj hx hk hl y w hne H0 H1
          _ = _ := by simp
      rw [e1]
      have lG : A.lam i * n ≤ A.G := by
        refine le_trans ?_ (A.hG i)
        have : A.lam i * n ≤ A.lam i * (n * A.P) :=
          mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (by linarith) hP) (A.hlam i)
        linarith
      have powle : A.G * Hm ≤ A.G ^ (#A.sh + 2) := by
        have : A.G * Hm = A.G ^ ((A.sh.erase i0).card + 2) := by simp only [Hm]; ring
        rw [this]; exact pow_le_pow_right₀ hG1 (by omega)
      have aad : 0 ≤ A.α * A.α * A.δ := mul_nonneg (mul_nonneg A.hα A.hα) A.hδ
      calc _ ≤ A.lam i * (n * (A.α * Hm * A.α * A.δ)) := mul_le_mul_of_nonneg_left e2 (A.hlam i)
        _ = (A.lam i * n) * (A.α * Hm * A.α * A.δ) := by ring
        _ ≤ A.G * (A.α * Hm * A.α * A.δ) := mul_le_mul_of_nonneg_right lG r0
        _ = (A.G * Hm) * (A.α * A.α * A.δ) := by ring
        _ ≤ A.G ^ (#A.sh + 2) * (A.α * A.α * A.δ) := mul_le_mul_of_nonneg_right powle aad
        _ = e := by rw [he]; ring
    have main := average_prod_le (A.sh.erase i0) (s.μ x i0) S g z
      (fun u => zero_le_one.trans (S1 u)) SG avgS hG1
      (fun i _ u => zero_le_one.trans (g1 i u)) (fun i _ u => gG i u)
      (fun i _ => zero_le_one.trans (z1 i)) (fun i _ => zG i) dev
    have spl : ∀ f : ι → ℝ, ∏ i ∈ A.sh, f i
        = (if i0 ∈ A.sh then f i0 else 1) * ∏ i ∈ A.sh.erase i0, f i := by
      intro f
      split_ifs with hm
      · rw [mul_prod_erase _ _ hm]
      · rw [erase_eq_of_notMem hm, one_mul]
    have l1 : ∑ u, s.μ x i0 u * ∏ i ∈ A.sh, (1 + A.lam i * A.Bm (j+1) (hat s x i0 k u) y i)
        = ∑ u, s.μ x i0 u * (S u * ∏ i ∈ A.sh.erase i0, g i u) :=
      sum_congr rfl fun u _ => by rw [spl]
    have l2 : ∏ i ∈ A.sh, (1 + A.lam i * A.Bm j s y i) = s0 * ∏ i ∈ A.sh.erase i0, z i := spl _
    rw [l1, l2]
    refine main.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ e0))
    exact_mod_cast card_le_card (erase_subset _ _)
  unfold P1
  simp only [mul_sum]
  rw [sum_comm]
  have tot : (n:ℝ) * (#A.sh * e) = ∑ _y : Fin n, (#A.sh * e) := by simp
  rw [tot, ← sum_add_distrib]
  refine sum_le_sum fun y _ => ?_
  have nn : 0 ≤ (#A.sh : ℝ) * e := by positivity
  by_cases hy : j + 1 ≤ y.val
  · simp only [ite_eq_left hy, ite_eq_left (by omega : j ≤ y.val)]
    exact one y
  · simp only [ite_eq_right hy, mul_zero, sum_const_zero]
    refine add_nonneg ?_ nn
    split_ifs
    · exact prod_nonneg fun i _ => zero_le_one.trans (fac_one h.pos y i)
    · exact le_rfl

end one
end Arena
end FoxLi

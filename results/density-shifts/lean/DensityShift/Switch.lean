import DensityShift.Sums

/-!
# Switches

A switch at `(X,Y)` has low rows `Y, Y+m, Y+2m` and high rows `Y+L, Y+L+m, Y+L+2m`.
State `false`: column `X` at the high rows and column `X+1` at the low rows. State `true`: the
other way round.
-/

namespace DensityShift

open Finset

/-- `1` if `c < v`, else `0`. -/
def below (c v : ℤ) : ℤ := if c < v then 1 else 0

/-- Number of the rows `Y, Y+m, Y+2m` below `v`. -/
def cnt (m Y v : ℤ) : ℤ := below Y v + below (Y + m) v + below (Y + 2 * m) v

/-- Indicator of the rows `Y, Y+m, Y+2m`. -/
def rows (m Y y : ℤ) : ℤ :=
  (if y = Y then 1 else 0) + (if y = Y + m then 1 else 0) + (if y = Y + 2 * m then 1 else 0)

lemma sum_ind {v v' : ℤ} (h : v ≤ v') (c : ℤ) :
    ∑ y ∈ Ico v v', (if y = c then (1 : ℤ) else 0) = below c v' - below c v := by
  rw [Finset.sum_ite_eq']; unfold below; simp only [mem_Ico]; split_ifs <;> omega

lemma sum_rows {v v' : ℤ} (h : v ≤ v') (m Y : ℤ) :
    ∑ y ∈ Ico v v', rows m Y y = cnt m Y v' - cnt m Y v := by
  unfold rows cnt; simp only [sum_add_distrib, sum_ind h]; ring

lemma cnt_nonneg (m Y v : ℤ) : 0 ≤ cnt m Y v := by
  unfold cnt below; split_ifs <;> norm_num
lemma cnt_le (m Y v : ℤ) : cnt m Y v ≤ 3 := by
  unfold cnt below; split_ifs <;> norm_num
lemma below_mono {c c' v v' : ℤ} (h : v - c ≤ v' - c') : below c v ≤ below c' v' := by
  unfold below; split_ifs <;> omega
lemma cnt_mono {m Y Y' v v' : ℤ} (h : v - Y ≤ v' - Y') : cnt m Y v ≤ cnt m Y' v' := by
  unfold cnt
  have h1 := below_mono h
  have h2 := below_mono (c := Y + m) (c' := Y' + m) (v := v) (v' := v') (by omega)
  have h3 := below_mono (c := Y + 2 * m) (c' := Y' + 2 * m) (v := v) (v' := v') (by omega)
  omega
lemma cnt_zero {m Y v : ℤ} (hm : 0 < m) (h : v ≤ Y) : cnt m Y v = 0 := by
  unfold cnt below; rw [ite_eq_right, ite_eq_right, ite_eq_right] <;> omega
lemma cnt_three {m Y v : ℤ} (hm : 0 < m) (h : Y + 2 * m < v) : cnt m Y v = 3 := by
  unfold cnt below; rw [ite_eq_left, ite_eq_left, ite_eq_left] <;> omega

/-- The points of a switch in state `β`. -/
def sw (m L X Y : ℤ) (β : Bool) (x y : ℤ) : ℤ :=
  (if x = X then (if β then rows m Y y else rows m (Y + L) y) else 0) +
  (if x = X + 1 then (if β then rows m (Y + L) y else rows m Y y) else 0)

/-- The quadrant effect of a switch. -/
def eff (m L Y v : ℤ) : ℤ := cnt m Y v - cnt m (Y + L) v

/-- The change made by setting a switch to `β`. -/
def dsw (m L X Y : ℤ) (β : Bool) (x y : ℤ) : ℤ := sw m L X Y β x y - sw m L X Y false x y

lemma eff_nonneg {m L Y v : ℤ} (hL : 0 ≤ L) : 0 ≤ eff m L Y v := by
  unfold eff; have := cnt_mono (m := m) (Y := Y + L) (Y' := Y) (v := v) (v' := v) (by omega); omega
lemma eff_le {m L Y v : ℤ} : eff m L Y v ≤ 3 := by
  unfold eff; have := cnt_nonneg m (Y + L) v; have := cnt_le m Y v; omega

lemma rect_col (f : ℤ → ℤ) {u u' : ℤ} (h : u ≤ u') (v v' c : ℤ) :
    rect (fun x y => if x = c then f y else 0) u u' v v' =
      (below c u' - below c u) * ∑ y ∈ Ico v v', f y := by
  unfold rect
  rw [← sum_ind h c, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x = c <;> simp [hx]

lemma rect_sw {m L X Y : ℤ} {β : Bool} {u u' v v' : ℤ} (hu : u ≤ u') (hv : v ≤ v') :
    rect (sw m L X Y β) u u' v v' =
      (below X u' - below X u) * (if β then cnt m Y v' - cnt m Y v
        else cnt m (Y + L) v' - cnt m (Y + L) v) +
      (below (X + 1) u' - below (X + 1) u) * (if β then cnt m (Y + L) v' - cnt m (Y + L) v
        else cnt m Y v' - cnt m Y v) := by
  cases β
  · have := rect_add (fun x y => if x = X then rows m (Y + L) y else 0)
      (fun x y => if x = X + 1 then rows m Y y else 0) u u' v v'
    rw [rect_col _ hu, rect_col _ hu, sum_rows hv, sum_rows hv] at this
    exact this
  · have := rect_add (fun x y => if x = X then rows m Y y else 0)
      (fun x y => if x = X + 1 then rows m (Y + L) y else 0) u u' v v'
    rw [rect_col _ hu, rect_col _ hu, sum_rows hv, sum_rows hv] at this
    exact this

lemma rect_dsw {m L X Y : ℤ} {β : Bool} {u u' v v' : ℤ} (hu : u ≤ u') (hv : v ≤ v') :
    rect (dsw m L X Y β) u u' v v' =
      if β then ((below X u' - below X u) - (below (X + 1) u' - below (X + 1) u)) *
        (eff m L Y v' - eff m L Y v) else 0 := by
  have h : rect (dsw m L X Y β) u u' v v' =
      rect (sw m L X Y β) u u' v v' - rect (sw m L X Y false) u u' v v' := by
    unfold dsw rect; simp only [sum_sub_distrib]
  rw [h, rect_sw hu hv, rect_sw hu hv]
  cases β <;> simp [eff]; ring

/-- Upper-right quadrant: only the lower-left corner of the rectangle matters. -/
lemma rect_dsw_SW {m L X Y : ℤ} {β : Bool} {u u' v v' : ℤ} (hm : 0 < m) (hL : 0 ≤ L)
    (hu : u ≤ u') (hv : v ≤ v') (hX : X + 1 < u') (hY : Y + L + 2 * m < v') :
    rect (dsw m L X Y β) u u' v v' =
      if β then (if u = X + 1 then eff m L Y v else 0) else 0 := by
  rw [rect_dsw hu hv]
  have : eff m L Y v' = 0 := by
    unfold eff; rw [cnt_three hm (by omega), cnt_three hm (by omega)]; rfl
  rw [this]
  cases β
  · simp
  · simp only [ite_true]
    split_ifs with h
    · have : (below X u' - below X u) - (below (X + 1) u' - below (X + 1) u) = -1 := by
        unfold below; split_ifs <;> omega
      rw [this]; ring
    · have : (below X u' - below X u) - (below (X + 1) u' - below (X + 1) u) = 0 := by
        unfold below; split_ifs <;> omega
      rw [this]; ring

/-- Lower-left quadrant: only the upper-right corner of the rectangle matters. -/
lemma rect_dsw_NE {m L X Y : ℤ} {β : Bool} {u u' v v' : ℤ} (hm : 0 < m) (hL : 0 ≤ L)
    (hu : u ≤ u') (hv : v ≤ v') (hX : u ≤ X) (hY : v ≤ Y) :
    rect (dsw m L X Y β) u u' v v' =
      if β then (if u' = X + 1 then eff m L Y v' else 0) else 0 := by
  rw [rect_dsw hu hv]
  have : eff m L Y v = 0 := by
    unfold eff; rw [cnt_zero hm (by omega), cnt_zero hm (by omega)]; rfl
  rw [this]
  cases β
  · simp
  · simp only [ite_true]
    split_ifs with h
    · have : (below X u' - below X u) - (below (X + 1) u' - below (X + 1) u) = 1 := by
        unfold below; split_ifs <;> omega
      rw [this]; ring
    · have : (below X u' - below X u) - (below (X + 1) u' - below (X + 1) u) = 0 := by
        unfold below; split_ifs <;> omega
      rw [this]; ring

/-- Points of a switch (state `false`) in the block `[u,u+t) × [v,v+t)` together with its
effect at the two corners `(u,v)`, `(u+t,v+t)`. -/
def tot (m L X Y u v t : ℤ) : ℤ :=
  rect (sw m L X Y false) u (u + t) v (v + t) + (if u = X + 1 then eff m L Y v else 0) +
    (if u + t = X + 1 then eff m L Y (v + t) else 0)

lemma tot_eq {m L X Y u v t : ℤ} (ht : 0 ≤ t) : tot m L X Y u v t =
    (below X (u + t) - below X u) * (cnt m (Y + L) (v + t) - cnt m (Y + L) v) +
    (below (X + 1) (u + t) - below (X + 1) u) * (cnt m Y (v + t) - cnt m Y v) +
    (if u = X + 1 then eff m L Y v else 0) + (if u + t = X + 1 then eff m L Y (v + t) else 0) := by
  unfold tot; rw [rect_sw (by omega) (by omega)]; simp

lemma tot_cases {m L X Y u v t : ℤ} (ht : 1 ≤ t) :
    (tot m L X Y u v t = 0 ∧ (X + 1 < u ∨ u + t < X + 1)) ∨
    (tot m L X Y u v t = cnt m (Y + L) (v + t) - cnt m (Y + L) v + eff m L Y (v + t) ∧
      u + t = X + 1) ∨
    (tot m L X Y u v t = cnt m Y (v + t) - cnt m Y v + eff m L Y v ∧ u = X + 1) ∨
    (tot m L X Y u v t = cnt m (Y + L) (v + t) - cnt m (Y + L) v +
      (cnt m Y (v + t) - cnt m Y v) ∧ u ≤ X ∧ X + 1 < u + t) := by
  rw [tot_eq (by omega)]
  by_cases h1 : X + 1 < u
  · left; refine ⟨?_, Or.inl h1⟩
    unfold below; rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  by_cases h2 : u + t < X + 1
  · left; refine ⟨?_, Or.inr h2⟩
    unfold below; rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]; ring
  by_cases h3 : u + t = X + 1
  · right; left; refine ⟨?_, h3⟩
    unfold below; rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_left (by omega)]; ring
  by_cases h4 : u = X + 1
  · right; right; left; refine ⟨?_, h4⟩
    unfold below; rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_left (by omega), ite_eq_right (by omega)]; ring
  · right; right; right; refine ⟨?_, by omega, by omega⟩
    unfold below; rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega), ite_eq_right (by omega)]; ring

lemma tot_nonneg {m L X Y u v t : ℤ} (hL : 0 ≤ L) (ht : 1 ≤ t) : 0 ≤ tot m L X Y u v t := by
  have h1 := cnt_mono (m := m) (Y := Y) (Y' := Y) (v := v) (v' := v + t) (by omega)
  have h2 := cnt_mono (m := m) (Y := Y + L) (Y' := Y + L) (v := v) (v' := v + t) (by omega)
  have h3 := eff_nonneg (m := m) (Y := Y) (v := v) hL
  have h4 := eff_nonneg (m := m) (Y := Y) (v := v + t) hL
  rcases tot_cases (m := m) (L := L) (X := X) (Y := Y) (u := u) (v := v) ht with h | h | h | h <;>
    omega

lemma tot_le_small {m L X Y u v t : ℤ} (hL : 0 ≤ L) (ht : 1 ≤ t) (htL : t ≤ L) :
    tot m L X Y u v t ≤ 3 := by
  have h1 := cnt_mono (m := m) (Y := Y + L) (Y' := Y) (v := v + t) (v' := v) (by omega)
  have h2 := cnt_le m Y (v + t)
  have h3 := cnt_nonneg m (Y + L) v
  rcases tot_cases (m := m) (L := L) (X := X) (Y := Y) (u := u) (v := v) ht with h | h | h | h <;>
    (try unfold eff at h) <;> omega

lemma tot_le {m L X Y u v t : ℤ} (ht : 1 ≤ t) : tot m L X Y u v t ≤ 6 := by
  have a1 := cnt_le m Y (v + t)
  have a2 := cnt_nonneg m Y v
  have a3 := cnt_le m (Y + L) (v + t)
  have a4 := cnt_nonneg m (Y + L) v
  rcases tot_cases (m := m) (L := L) (X := X) (Y := Y) (u := u) (v := v) ht with h | h | h | h <;>
    (try unfold eff at h) <;> omega

/-- A switch that contributes is close to the block. -/
lemma tot_loc {m L X Y u v t : ℤ} (hm : 0 < m) (hL : 0 ≤ L) (ht : 1 ≤ t)
    (h : tot m L X Y u v t ≠ 0) :
    u ≤ X + 1 ∧ X + 1 ≤ u + t ∧ Y < v + t ∧ v ≤ Y + L + 2 * m := by
  have key : Y < v + t ∧ v ≤ Y + L + 2 * m := by
    constructor
    · by_contra hc
      have a1 := cnt_zero (m := m) (Y := Y) (v := v + t) hm (by omega)
      have a2 := cnt_zero (m := m) (Y := Y) (v := v) hm (by omega)
      have a3 := cnt_zero (m := m) (Y := Y + L) (v := v + t) hm (by omega)
      have a4 := cnt_zero (m := m) (Y := Y + L) (v := v) hm (by omega)
      rcases tot_cases (m := m) (L := L) (X := X) (Y := Y) (u := u) (v := v) ht with
        h | h | h | h <;> (try unfold eff at h) <;> omega
    · by_contra hc
      have a1 := cnt_three (m := m) (Y := Y) (v := v + t) hm (by omega)
      have a2 := cnt_three (m := m) (Y := Y) (v := v) hm (by omega)
      have a3 := cnt_three (m := m) (Y := Y + L) (v := v + t) hm (by omega)
      have a4 := cnt_three (m := m) (Y := Y + L) (v := v) hm (by omega)
      rcases tot_cases (m := m) (L := L) (X := X) (Y := Y) (u := u) (v := v) ht with
        h | h | h | h <;> (try unfold eff at h) <;> omega
  rcases tot_cases (m := m) (L := L) (X := X) (Y := Y) (u := u) (v := v) ht with
    h' | h' | h' | h' <;> omega

lemma eff_loc {m L Y v : ℤ} (hm : 0 < m) (hL : 0 ≤ L) (h : eff m L Y v ≠ 0) :
    Y < v ∧ v ≤ Y + L + 2 * m := by
  constructor
  · by_contra hc
    apply h; unfold eff; rw [cnt_zero hm (by omega), cnt_zero hm (by omega)]; rfl
  · by_contra hc
    apply h; unfold eff; rw [cnt_three hm (by omega), cnt_three hm (by omega)]; rfl

/-! ### The grid of switches -/

/-- First coordinates. -/
def gX (L : ℤ) {n : ℕ} (i : Fin n × Fin n) : ℤ := 4 * L * (i.1.1 + 1) + (i.2.1 : ℤ) % L
/-- Second coordinates. -/
def gY (L : ℤ) {n : ℕ} (i : Fin n × Fin n) : ℤ := 4 * L * (i.2.1 + 1) + (i.1.1 : ℤ) % L

lemma grid_apart {L a b r s : ℤ} (hL : 0 < L) (hr : 0 ≤ r) (hr' : r < L) (hs : 0 ≤ s) (hs' : s < L)
    (h : |4 * L * (a + 1) + r - (4 * L * (b + 1) + s)| ≤ 3 * L) : a = b := by
  rw [abs_le] at h
  rcases lt_trichotomy a b with h1 | h1 | h1
  · nlinarith
  · exact h1
  · nlinarith

lemma grid_eq {L : ℤ} (hL : 0 < L) {n : ℕ} {i j : Fin n × Fin n}
    (hx : |gX L i - gX L j| ≤ 3 * L) (hy : |gY L i - gY L j| ≤ 3 * L) : i = j := by
  have e1 := grid_apart hL (Int.emod_nonneg _ hL.ne') (Int.emod_lt_of_pos _ hL)
    (Int.emod_nonneg _ hL.ne') (Int.emod_lt_of_pos _ hL) hx
  have e2 := grid_apart hL (Int.emod_nonneg _ hL.ne') (Int.emod_lt_of_pos _ hL)
    (Int.emod_nonneg _ hL.ne') (Int.emod_lt_of_pos _ hL) hy
  ext <;> omega

lemma grid_range {L w : ℤ} (hL : 0 < L) {n : ℕ} (hw : 4 * L * n + 4 * L ≤ w) {m : ℤ}
    (hmL : 8 * m ≤ L) (hm : 0 < m) (i : Fin n × Fin n) :
    L ≤ gX L i ∧ gX L i + 1 + L ≤ w ∧ L ≤ gY L i ∧ gY L i + L + 2 * m + L ≤ w := by
  have h1 := Int.emod_nonneg (i.2.1 : ℤ) hL.ne'
  have h2 := Int.emod_lt_of_pos (i.2.1 : ℤ) hL
  have h3 := Int.emod_nonneg (i.1.1 : ℤ) hL.ne'
  have h4 := Int.emod_lt_of_pos (i.1.1 : ℤ) hL
  have h5 : (i.1.1 : ℤ) + 1 ≤ n := by have := i.1.2; omega
  have h6 : (i.2.1 : ℤ) + 1 ≤ n := by have := i.2.2; omega
  unfold gX gY
  refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

lemma tot_sum_small {m L u v t : ℤ} {n : ℕ} (hm : 0 < m) (hL : 8 * m ≤ L) (ht : 1 ≤ t)
    (htL : t ≤ L) : ∑ i : Fin n × Fin n, tot m L (gX L i) (gY L i) u v t ≤ 3 := by
  refine sum_unique_le (by norm_num) (fun i => tot_le_small (by omega) ht htL) fun i j hi hj => ?_
  have h1 := tot_loc hm (by omega) ht hi
  have h2 := tot_loc hm (by omega) ht hj
  refine grid_eq (L := L) (by omega) ?_ ?_ <;> rw [abs_le] <;> constructor <;> omega

lemma eff_sum {m L u v : ℤ} {n : ℕ} (hm : 0 < m) (hL : 8 * m ≤ L) :
    ∑ i : Fin n × Fin n, (if u = gX L i + 1 then eff m L (gY L i) v else 0) ≤ 3 := by
  refine sum_unique_le (by norm_num) (fun i => ?_) fun i j hi hj => ?_
  · split_ifs
    · exact eff_le
    · norm_num
  · have h1 : u = gX L i + 1 := by by_contra hc; simp [hc] at hi
    have h2 : u = gX L j + 1 := by by_contra hc; simp [hc] at hj
    rw [ite_eq_left h1] at hi
    rw [ite_eq_left h2] at hj
    have h3 := eff_loc hm (by omega) hi
    have h4 := eff_loc hm (by omega) hj
    refine grid_eq (L := L) (by omega) ?_ ?_ <;> rw [abs_le] <;> constructor <;> omega

/-- Large blocks: a crude quadratic bound. -/
lemma tot_sum_large {m L u v t : ℤ} {n : ℕ} (hm : 0 < m) (hL : 8 * m ≤ L) (htL : L ≤ t) :
    L ^ 2 * ∑ i : Fin n × Fin n, tot m L (gX L i) (gY L i) u v t ≤ 54 * t ^ 2 := by
  classical
  have hL0 : 0 < L := by omega
  have ht : 1 ≤ t := by omega
  let A := (Finset.univ : Finset (Fin n × Fin n)).filter
    (fun i => tot m L (gX L i) (gY L i) u v t ≠ 0)
  have h1 : ∑ i : Fin n × Fin n, tot m L (gX L i) (gY L i) u v t ≤ 6 * A.card := by
    rw [← Finset.sum_filter_ne_zero]
    calc _ ≤ ∑ i ∈ A, (6 : ℤ) := Finset.sum_le_sum fun i _ => tot_le ht
      _ = _ := by simp [mul_comm]
  -- the index of a contributing switch is determined by a cell of a small grid
  let q := t / L
  have hq : L * q ≤ t := Int.mul_ediv_self_le hL0.ne'
  have hq' : t < L * q + L := by
    have := Int.lt_mul_ediv_self_add (x := t) hL0; simpa using this
  have hq1 : 1 ≤ q := Int.le_ediv_of_mul_le hL0 (by omega)
  have h2 : A.card ≤ (Ico (u / (4 * L) - 1) (u / (4 * L) - 1 + 3 * q) ×ˢ
      Ico (v / (4 * L) - 1) (v / (4 * L) - 1 + 3 * q)).card := by
    refine Finset.card_le_card_of_injOn (fun i => ((i.1.1 : ℤ), (i.2.1 : ℤ))) ?_ ?_
    · intro i hi
      have h := tot_loc hm (by omega) ht (Finset.mem_filter.1 hi).2
      unfold gX gY at h
      have r1 := Int.emod_nonneg (i.2.1 : ℤ) hL0.ne'
      have r2 := Int.emod_lt_of_pos (i.2.1 : ℤ) hL0
      have r3 := Int.emod_nonneg (i.1.1 : ℤ) hL0.ne'
      have r4 := Int.emod_lt_of_pos (i.1.1 : ℤ) hL0
      have s1 := Int.mul_ediv_self_le (x := u) (k := 4 * L) (by omega)
      have s2 := Int.lt_mul_ediv_self_add (x := u) (k := 4 * L) (by omega)
      have s3 := Int.mul_ediv_self_le (x := v) (k := 4 * L) (by omega)
      have s4 := Int.lt_mul_ediv_self_add (x := v) (k := 4 * L) (by omega)
      simp only [coe_product, coe_Ico, Set.mem_prod, Set.mem_Ico]
      set U := u / (4 * L)
      set V := v / (4 * L)
      have aux : ∀ a b : ℤ, L * a < L * b → a < b := fun a b h => lt_of_mul_lt_mul_left h hL0.le
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · have := aux (4 * U) (4 * (i.1.1 + 1) + 2) (by nlinarith); omega
      · have := aux (4 * (i.1.1 + 1)) (4 * U + q + 5) (by nlinarith); omega
      · have := aux (4 * V) (4 * (i.2.1 + 1) + 3) (by nlinarith); omega
      · have := aux (4 * (i.2.1 + 1)) (4 * V + q + 5) (by nlinarith); omega
    · intro i _ j _ hij
      simp only [Prod.mk.injEq] at hij
      ext <;> omega
  rw [Finset.card_product, Int.card_Ico, Int.card_Ico, add_sub_cancel_left, add_sub_cancel_left] at h2
  have h3 : (A.card : ℤ) ≤ (3 * q) * (3 * q) := by
    have : (A.card : ℤ) ≤ ((3 * q).toNat * (3 * q).toNat : ℕ) := by exact_mod_cast h2
    rwa [Nat.cast_mul, Int.toNat_of_nonneg (by omega)] at this
  have h4 : (L * q) * (L * q) ≤ t * t := mul_self_le_mul_self (by positivity) hq
  have hL2 : 0 ≤ L ^ 2 := by positivity
  calc L ^ 2 * ∑ i : Fin n × Fin n, tot m L (gX L i) (gY L i) u v t
      ≤ L ^ 2 * (6 * ((3 * q) * (3 * q))) := by
        apply mul_le_mul_of_nonneg_left _ hL2; linarith
    _ = 54 * ((L * q) * (L * q)) := by ring
    _ ≤ 54 * t ^ 2 := by rw [sq]; linarith

end DensityShift

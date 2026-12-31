import DensityShiftD.Base
import DensityShiftD.Defs

/-!
# The configurations `Z(βx, βy)` and their counts in cubes
-/

namespace DensityShiftD

open Finset

namespace Base

variable {d : ℕ} {P : Par d} {B G F : ℕ} (b : Base P B G F)
variable (βx βy : (Fin d → ℤ) → Bool)

/-- Reduction modulo the period. -/
def red (P : Par d) (z : Fin d → ℤ) : Fin d → ℤ := fun i => z i % P.M

/-- The state of the switch `X` in the window of `z`. -/
def st (P : Par d) (βx βy : (Fin d → ℤ) → Bool) (z X : Fin d → ℤ) : Bool :=
  if ∀ i, z i < P.M then βy X else if ∀ i, (P.M : ℤ) ≤ z i then βx X else false

/-- The configuration as an integer function on `[0, M+w)^d`. -/
def zval (z : Fin d → ℤ) : ℤ :=
  if ∀ i, 0 ≤ z i ∧ z i < P.M + P.w then
    (if red P z ∈ b.lat then 1 else 0) + ∑ X ∈ P.I, swv (st P βx βy z X) X (red P z) else 0

lemma red_mem (z : Fin d → ℤ) : red P z ∈ P.box := by
  have hM : (0 : ℤ) < P.M := by exact_mod_cast P.M_pos
  exact Par.mem_box.2 fun i => ⟨Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM⟩

lemma red_low {z : Fin d → ℤ} {i : Fin d} (h0 : 0 ≤ z i) (h : z i < P.M) : red P z i = z i :=
  Int.emod_eq_of_lt h0 h

lemma red_high {z : Fin d → ℤ} {i : Fin d} (h0 : P.M ≤ z i) (h : z i < P.M + P.w) :
    red P z i = z i - P.M := by
  have := P.w_lt_M
  unfold red
  rw [← Int.sub_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]

/-- Inside the support, `Z` is the periodic set plus the changes of the two corner windows. -/
lemma zval_eq {z : Fin d → ℤ} (hz : ∀ i, 0 ≤ z i ∧ z i < P.M + P.w) :
    b.zval βx βy z = b.q (red P z) + ∑ X ∈ P.I, (if βy X then 1 else 0) * dsw X z +
      ∑ X ∈ P.I, (if βx X then 1 else 0) * dsw X (fun i => z i - P.M) := by
  have hd := P.hd
  have hwM : (P.w : ℤ) < P.M := by exact_mod_cast P.w_lt_M
  let i0 : Fin d := ⟨0, by omega⟩
  unfold zval q
  rw [if_pos hz, add_assoc, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun X hX => ?_
  have hX' := (Par.mem_I.1 hX).1
  rw [swv_eq]; congr 1
  have low0 : (∃ i, z i < P.M) → dsw X (fun i => z i - P.M) = 0 := by
    rintro ⟨i, hi⟩
    by_contra hc
    have h1 := dsw_ne hc i; have h2 := hX' i; omega
  have high0 : (∃ i, (P.M : ℤ) ≤ z i) → dsw X z = 0 := by
    rintro ⟨i, hi⟩
    by_contra hc
    have h1 := dsw_ne hc i; have h2 := hX' i; omega
  unfold st
  by_cases h1 : ∀ i, z i < P.M
  · have h2 : red P z = z := funext fun i => red_low (hz i).1 (h1 i)
    rw [if_pos h1, h2, low0 ⟨i0, h1 i0⟩]; ring
  · have h1' : ∃ i, (P.M : ℤ) ≤ z i := by push Not at h1; exact h1
    rw [if_neg h1, high0 h1']
    by_cases h2 : ∀ i, (P.M : ℤ) ≤ z i
    · have h3 : red P z = fun i => z i - P.M := funext fun i => red_high (h2 i) (hz i).2
      rw [if_pos h2, h3]; ring
    · rw [if_neg h2, low0 (by push Not at h2; exact h2)]; simp

lemma sum_shift_cube (f : (Fin d → ℤ) → ℤ) (u : Fin d → ℤ) (s c : ℤ) :
    ∑ z ∈ Fintype.piFinset (fun i => Ico (u i) (u i + s)), f (fun i => z i - c) =
      ∑ z ∈ Fintype.piFinset (fun i => Ico (u i - c) (u i - c + s)), f z := by
  refine Finset.sum_bij' (fun z _ => fun i => z i - c) (fun z _ => fun i => z i + c) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    rw [Fintype.mem_piFinset] at hz ⊢
    intro i; have := mem_Ico.1 (hz i); exact mem_Ico.2 (by omega)
  · intro z hz
    rw [Fintype.mem_piFinset] at hz ⊢
    intro i; have := mem_Ico.1 (hz i); exact mem_Ico.2 (by omega)
  · intro z _; ext i; simp
  · intro z _; ext i; simp
  · intro z _; rfl

/-- The count in a cube inside the support. -/
lemma sum_zval (u : Fin d → ℤ) (s : ℤ) (hu : ∀ i, 0 ≤ u i ∧ u i + s ≤ P.M + P.w)
    (hs : (P.w : ℤ) ≤ s) :
    ∑ z ∈ Fintype.piFinset (fun i => Ico (u i) (u i + s)), b.zval βx βy z =
      ∑ z ∈ P.box, b.q z * ∏ i, (mult P.M (Ico (u i) (u i + s)) (z i) : ℤ) +
      (if (fun i => u i - 1) ∈ P.I ∧ βy (fun i => u i - 1) = true then (-1) ^ d else 0) +
      (if (fun i => u i + s - P.M - 1) ∈ P.I ∧ βx (fun i => u i + s - P.M - 1) = true
        then 1 else 0) := by
  have hM : (0 : ℤ) < P.M := by exact_mod_cast P.M_pos
  rw [Finset.sum_congr rfl fun z hz => b.zval_eq βx βy fun i => by
    have h1 := mem_Ico.1 (Fintype.mem_piFinset.1 hz i); have h2 := hu i; omega]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have e1 := sum_box_mod hM b.q (fun i => Ico (u i) (u i + s))
  rw [show Fintype.piFinset (fun _ : Fin d => Ico (0 : ℤ) P.M) = P.box from rfl] at e1
  congr 1
  · congr 1
    rw [Finset.sum_comm]
    have : ∀ X ∈ P.I, ∑ z ∈ Fintype.piFinset (fun i => Ico (u i) (u i + s)),
        (if βy X then 1 else 0 : ℤ) * dsw X z =
        if X = (fun i => u i - 1) then (if βy X then (-1) ^ d else 0) else 0 := by
      intro X hX
      have hX' := (Par.mem_I.1 hX).1
      rw [← Finset.mul_sum, sum_dsw_low X u s fun i => by have := hX' i; have := hu i; omega]
      have : u = (fun i => X i + 1) ↔ X = (fun i => u i - 1) := by
        simp only [funext_iff]
        exact forall_congr' fun i => ⟨fun h => by omega, fun h => by omega⟩
      simp only [this]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
    by_cases h1 : (fun i => u i - 1) ∈ P.I <;> simp [h1]
  · rw [Finset.sum_comm]
    have : ∀ X ∈ P.I, ∑ z ∈ Fintype.piFinset (fun i => Ico (u i) (u i + s)),
        (if βx X then 1 else 0 : ℤ) * dsw X (fun i => z i - P.M) =
        if X = (fun i => u i + s - P.M - 1) then (if βx X then 1 else 0) else 0 := by
      intro X hX
      have hX' := (Par.mem_I.1 hX).1
      rw [← Finset.mul_sum, sum_shift_cube (dsw X) u s P.M,
        sum_dsw_high X (fun i => u i - P.M) s fun i => by
          have := hX' i; have := hu i; omega]
      have : (fun i => u i - (P.M : ℤ) + s) = (fun i => X i + 1) ↔
          X = (fun i => u i + s - P.M - 1) := by
        simp only [funext_iff]
        exact forall_congr' fun i => ⟨fun h => by omega, fun h => by omega⟩
      simp only [this]
      split_ifs <;> simp
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']
    by_cases h1 : (fun i => u i + s - P.M - 1) ∈ P.I <;> simp [h1]

/-! ### Which cells are occupied -/

/-- An occupied cell belongs to a lattice point or to a switch, not both. -/
lemma zval_cases (z : Fin d → ℤ) : b.zval βx βy z = 0 ∨ (b.zval βx βy z = 1 ∧
    (∀ i, 0 ≤ z i ∧ z i < P.M + P.w) ∧
    (red P z ∈ b.lat ∨ ∃ X ∈ P.I, IsSw (st P βx βy z X) X (red P z))) := by
  have hd := P.hd
  have hm := P.hm
  by_cases hz : ∀ i, 0 ≤ z i ∧ z i < P.M + P.w
  swap
  · left; unfold zval; rw [if_neg hz]
  unfold zval; rw [if_pos hz]
  by_cases hs : ∃ X ∈ P.I, IsSw (st P βx βy z X) X (red P z)
  · right
    obtain ⟨X, hX, hXs⟩ := hs
    have hX' := Par.mem_I.1 hX
    have h1 : red P z ∉ b.lat := by
      intro h
      have h2 : ∀ i, red P z i < P.w := fun i => by
        have := hX'.1 i; rcases hXs.1 i with h | h <;> omega
      have := b.one _ h ⟨0, by omega⟩ ⟨1, by omega⟩ (h2 _) (h2 _)
      simp at this
    refine ⟨?_, hz, Or.inr ⟨X, hX, hXs⟩⟩
    rw [if_neg h1, Finset.sum_eq_single_of_mem X hX]
    · simp [swv, hXs]
    · intro X' hX2 hne
      unfold swv
      rw [if_neg]
      intro h3
      refine hne (Lam.eq (by omega) (Par.mem_I.1 hX2).2 hX'.2 fun i => ?_)
      rw [abs_lt]
      rcases h3.1 i with a | a <;> rcases hXs.1 i with a' | a' <;> constructor <;> omega
  · have h1 : ∑ X ∈ P.I, swv (st P βx βy z X) X (red P z) = 0 := by
      refine Finset.sum_eq_zero fun X hX => ?_
      unfold swv; rw [if_neg fun h => hs ⟨X, hX, h⟩]
    rw [h1]
    by_cases h2 : red P z ∈ b.lat
    · right; rw [if_pos h2]; exact ⟨by norm_num, hz, Or.inl h2⟩
    · left; rw [if_neg h2]; norm_num

/-- The configuration. -/
def Z : Config d := fun z => decide (b.zval βx βy z = 1)

lemma cubeCount_eq (u : Fin d → ℤ) (n : ℕ) :
    (cubeCount (b.Z βx βy) u n : ℤ) =
      ∑ z ∈ Fintype.piFinset (fun i => Ico (u i) (u i + (n : ℤ))), b.zval βx βy z := by
  unfold cubeCount cube
  rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun z _ => ?_
  unfold Z
  rcases b.zval_cases βx βy z with h | h
  · simp [h]
  · simp [h.1]

/-- The corner of the switch of `z`, before reduction. -/
lemma lam_abs {z X : Fin d → ℤ} (hX : Lam P.m X) : Lam P.m (fun i => X i + (z i - red P z i)) := by
  refine (lam_congr fun i => ?_).1 hX
  have h1 : (P.M : ℤ) ∣ z i - z i % P.M := Int.dvd_self_sub_emod
  have h2 : ((modE d P.m : ℕ) : ℤ) ∣ P.M := by
    exact_mod_cast (Dvd.intro_left P.Q rfl : modE d P.m ∣ P.M)
  have h3 : X i + (z i - red P z i) - X i = z i - z i % P.M := by unfold red; ring
  rw [h3]; exact h2.trans h1

lemma lam_of_lat {z : Fin d → ℤ} (h : red P z ∈ b.lat) : Lam P.m z := by
  have h1 := lam_abs (z := z) (b.lam _ h)
  have : (fun i => red P z i + (z i - red P z i)) = z := by ext i; ring
  rwa [this] at h1

/-- Occupied cells of a cube. -/
def occ (u : Fin d → ℤ) (n : ℕ) : Finset (Fin d → ℤ) :=
  (cube u n).filter (fun z => b.Z βx βy z = true)

lemma mem_occ {u z : Fin d → ℤ} {n : ℕ} (h : z ∈ b.occ βx βy u n) :
    (∀ i, u i ≤ z i ∧ z i < u i + n) ∧ (∀ i, 0 ≤ z i ∧ z i < P.M + P.w) ∧
      (red P z ∈ b.lat ∨ ∃ X ∈ P.I, IsSw (st P βx βy z X) X (red P z)) := by
  unfold occ at h
  rw [mem_filter, cube, Fintype.mem_piFinset] at h
  have h2 : b.zval βx βy z = 1 := by simpa [Z] using h.2
  rcases b.zval_cases βx βy z with h3 | h3
  · rw [h2] at h3; norm_num at h3
  · exact ⟨fun i => mem_Ico.1 (h.1 i), h3.2⟩

lemma lat_not_low (hd : 3 ≤ d) {z X : Fin d → ℤ} (h : z ∈ b.lat) (hX : X ∈ P.I) (h2 : z = X) :
    False := by
  subst h2
  have h3 := (Par.mem_I.1 hX).1
  have := b.one _ h ⟨0, by omega⟩ ⟨1, by omega⟩ (by have := h3 ⟨0, by omega⟩; omega)
    (by have := h3 ⟨1, by omega⟩; omega)
  simp at this

/-- A cube of side below `m` meets one lattice point or one switch. -/
lemma occ_small (u : Fin d → ℤ) (n : ℕ) (hn : n < P.m) :
    (b.occ βx βy u n).card ≤ 2 ^ (d - 1) := by
  have hd := P.hd
  have hm : 0 < P.m := by have := P.hm; omega
  have hM : (0 : ℤ) < P.M := by exact_mod_cast P.M_pos
  have near : ∀ z X, IsSw (st P βx βy z X) X (red P z) → ∀ i,
      X i + (z i - red P z i) = z i ∨ X i + (z i - red P z i) = z i - 1 := by
    intro z X h i
    rcases h.1 i with h | h
    · left; omega
    · right; omega
  by_cases h : ∃ z0 ∈ b.occ βx βy u n, red P z0 ∈ b.lat
  · obtain ⟨z0, h0, h0l⟩ := h
    have hz0 := (b.mem_occ βx βy h0).1
    have hall : b.occ βx βy u n ⊆ {z0} := by
      intro z hz
      rw [mem_singleton]
      have hz1 := b.mem_occ βx βy hz
      rcases hz1.2.2 with h1 | ⟨X, hX, hXs⟩
      · refine Lam.eq hm (b.lam_of_lat h1) (b.lam_of_lat h0l) fun i => ?_
        have a1 := hz1.1 i; have a2 := hz0 i
        rw [abs_lt]; constructor <;> omega
      · exfalso
        have h2 : (fun i => X i + (z i - red P z i)) = z0 := by
          refine Lam.eq hm (lam_abs (Par.mem_I.1 hX).2) (b.lam_of_lat h0l) fun i => ?_
          have a1 := hz1.1 i; have a2 := hz0 i
          rw [abs_lt]
          rcases near z X hXs i with a | a <;> rw [a] <;> constructor <;> omega
        refine b.lat_not_low hd h0l hX (funext fun i => ?_)
        have h3 := congrFun h2 i
        have h4 := (Par.mem_I.1 hX).1 i
        have h5 := P.w_lt_M
        have h6 : z0 i = X i + P.M * (z i / P.M) := by
          rw [← h3]; unfold red
          have := Int.mul_ediv_add_emod (z i) P.M; linarith
        unfold red
        rw [h6, Int.add_mul_emod_self_left, Int.emod_eq_of_lt h4.1 (by omega)]
    refine (card_le_card hall).trans ?_
    rw [card_singleton]; exact Nat.one_le_two_pow
  · push Not at h
    rcases (b.occ βx βy u n).eq_empty_or_nonempty with he | ⟨z0, h0⟩
    · rw [he]; simp
    · have hz0 := b.mem_occ βx βy h0
      obtain ⟨X0, hX0, hX0s⟩ := hz0.2.2.resolve_left (h z0 h0)
      have key : ∀ z ∈ b.occ βx βy u n, IsSw (st P βx βy z0 X0) X0 (red P z) ∧
          ∀ i, z i / P.M = z0 i / P.M := by
        intro z hz
        have hz1 := b.mem_occ βx βy hz
        obtain ⟨X, hX, hXs⟩ := hz1.2.2.resolve_left (h z hz)
        have h2 : (fun i => X i + (z i - red P z i)) = (fun i => X0 i + (z0 i - red P z0 i)) := by
          refine Lam.eq hm (lam_abs (Par.mem_I.1 hX).2) (lam_abs (Par.mem_I.1 hX0).2) fun i => ?_
          have a1 := hz1.1 i; have a2 := hz0.1 i
          rw [abs_lt]
          rcases near z X hXs i with a | a <;> rcases near z0 X0 hX0s i with a' | a' <;>
            rw [a, a'] <;> constructor <;> omega
        have h3 : ∀ i, X i = X0 i ∧ z i / P.M = z0 i / P.M := by
          intro i
          have h3 := congrFun h2 i
          have h4 := (Par.mem_I.1 hX).1 i
          have h4' := (Par.mem_I.1 hX0).1 i
          have h5 := P.w_lt_M
          have h6 := Int.mul_ediv_add_emod (z i) P.M
          have h7 := Int.mul_ediv_add_emod (z0 i) P.M
          unfold red at h3
          have h8 : X i + P.M * (z i / P.M) = X0 i + P.M * (z0 i / P.M) := by linarith
          have h9 : X i = X0 i := by
            have := congrArg (· % (P.M : ℤ)) h8
            simp only [Int.add_mul_emod_self_left] at this
            rwa [Int.emod_eq_of_lt h4.1 (by omega), Int.emod_eq_of_lt h4'.1 (by omega)] at this
          refine ⟨h9, ?_⟩
          rw [h9] at h8
          exact mul_left_cancel₀ hM.ne' (by linarith)
        have h10 : X = X0 := funext fun i => (h3 i).1
        have hlt : ∀ i, z i < P.M ↔ z0 i < P.M := fun i => by
          have a1 : z i < P.M ↔ z i / P.M < 1 := by
            rw [Int.ediv_lt_iff_lt_mul hM, one_mul]
          have a2 : z0 i < P.M ↔ z0 i / P.M < 1 := by
            rw [Int.ediv_lt_iff_lt_mul hM, one_mul]
          rw [a1, a2, (h3 i).2]
        have hst : st P βx βy z X = st P βx βy z0 X0 := by
          unfold st
          simp only [← not_lt, hlt, h10]
        rw [← hst, ← h10]
        exact ⟨hXs, fun i => (h3 i).2⟩
      have hinj : ((b.occ βx βy u n).image (red P)).card = (b.occ βx βy u n).card := by
        refine Finset.card_image_of_injOn fun z hz z' hz' heq => funext fun i => ?_
        have a1 := (key z hz).2 i; have a2 := (key z' hz').2 i
        have a3 : z i % P.M = z' i % P.M := congrFun heq i
        rw [← Int.mul_ediv_add_emod (z i) P.M, ← Int.mul_ediv_add_emod (z' i) P.M, a1, a2, a3]
      rw [← hinj]
      refine card_sw_le (by omega) (st P βx βy z0 X0) X0 _ fun y hy => ?_
      obtain ⟨z, hz, rfl⟩ := mem_image.1 hy
      exact (key z hz).1

/-- Occupied cells by lattice points and by corners of switches in a set `Y`. -/
lemma occ_le (u : Fin d → ℤ) (n : ℕ) (Y : Finset (Fin d → ℤ))
    (hY : ∀ z ∈ b.occ βx βy u n, ∀ X ∈ P.I, IsSw (st P βx βy z X) X (red P z) →
      (fun i => X i + (z i - red P z i)) ∈ Y) :
    (b.occ βx βy u n).card ≤
      ((Fintype.piFinset fun i => Ico (u i) (u i + (n : ℤ))).filter (Lam P.m)).card +
        2 ^ d * (Y.filter (Lam P.m)).card := by
  have hcov : b.occ βx βy u n ⊆
      ((Fintype.piFinset fun i => Ico (u i) (u i + (n : ℤ))).filter (Lam P.m)) ∪
      ((Y.filter (Lam P.m)) ×ˢ Par.cube01 d).image (fun p => p.1 + p.2) := by
    intro z hz
    have hz1 := b.mem_occ βx βy hz
    rw [mem_union]
    rcases hz1.2.2 with h | ⟨X, hX, hXs⟩
    · left
      exact mem_filter.2 ⟨Fintype.mem_piFinset.2 fun i => mem_Ico.2 (hz1.1 i), b.lam_of_lat h⟩
    · right
      refine mem_image.2 ⟨(fun i => X i + (z i - red P z i), red P z - X), ?_, ?_⟩
      · exact mem_product.2 ⟨mem_filter.2 ⟨hY z hz X hX hXs, lam_abs (Par.mem_I.1 hX).2⟩,
          Par.sw_mem_cube01 hXs⟩
      · ext i; simp only [Pi.add_apply, Pi.sub_apply]; ring
  refine (card_le_card hcov).trans ((card_union_le _ _).trans ?_)
  refine Nat.add_le_add_left (card_image_le.trans ?_) _
  rw [card_product, Par.card_cube01, mul_comm]

lemma occ_mid (u : Fin d → ℤ) (n : ℕ) :
    (b.occ βx βy u n).card ≤ (n / P.m + 1) ^ d + 2 ^ d * ((n + 1) / P.m + 1) ^ d := by
  have hm : 0 < P.m := by have := P.hm; omega
  refine (b.occ_le βx βy u n
    (Fintype.piFinset fun i => Ico (u i - 1) (u i - 1 + ((n + 1 : ℕ) : ℤ))) ?_).trans ?_
  · intro z hz X _ hXs
    have hz1 := (b.mem_occ βx βy hz).1
    rw [Fintype.mem_piFinset]; intro i
    have := hz1 i
    rw [mem_Ico]; push_cast
    rcases hXs.1 i with h | h <;> omega
  · exact Nat.add_le_add (count_cube_le hm _ _)
      (Nat.mul_le_mul_left _ (count_cube_le hm (fun i => u i - 1) (n + 1)))

lemma occ_large (u : Fin d → ℤ) (n : ℕ) :
    (b.occ βx βy u n).card ≤ n ^ (d - 1) * (n / P.E + 1) +
      2 ^ d * ((2 * P.w) ^ (d - 1) * (2 * P.ρ)) := by
  classical
  have hd := P.hd
  have hM : (0 : ℤ) < P.M := by exact_mod_cast P.M_pos
  have hwM := P.w_lt_M
  let k : Fin d := ⟨0, by omega⟩
  have hprod : ∀ c : ℕ, ∏ _l ∈ univ.erase k, c = c ^ (d - 1) := fun c => by
    rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Fintype.card_fin]
  let Jw : Finset ℤ := Ico (0 : ℤ) P.w ∪ Ico (P.M : ℤ) (P.M + P.w)
  refine (b.occ_le βx βy u n (Fintype.piFinset fun _ => Jw) ?_).trans (Nat.add_le_add ?_ ?_)
  · intro z hz X hX hXs
    have hz1 := (b.mem_occ βx βy hz).2.1
    rw [Fintype.mem_piFinset]; intro i
    have h1 := hz1 i
    have h2 := (Par.mem_I.1 hX).1 i
    rw [mem_union, mem_Ico, mem_Ico]
    by_cases h3 : z i < P.M
    · left; rw [red_low h1.1 h3]; omega
    · right; rw [red_high (by omega) h1.2]; omega
  · have h := count_le (m := P.m) (fun i => Ico (u i) (u i + (n : ℤ))) k (n / P.E + 1)
      (fun r => (line_count k (u k) r n).2.1)
    refine h.trans (le_of_eq ?_)
    rw [← hprod n]; congr 1
    exact Finset.prod_congr rfl fun l _ => by simp
  · refine Nat.mul_le_mul_left _ ?_
    have h := count_le (m := P.m) (fun _ : Fin d => Jw) k (2 * P.ρ) (fun r => by
      have h1 := (line_count (m := P.m) k 0 r P.w).2.2 (Dvd.intro_left _ rfl)
      have h2 := (line_count (m := P.m) k P.M r P.w).2.2 (Dvd.intro_left _ rfl)
      have h3 := P.w_div
      unfold Par.E at h3
      rw [zero_add] at h1
      rw [filter_union]
      refine (card_union_le _ _).trans ?_
      omega)
    refine h.trans (Nat.mul_le_mul_right _ ?_)
    rw [← hprod]
    refine Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun l _ => ?_
    refine (card_union_le _ _).trans ?_
    rw [Int.card_Ico, Int.card_Ico]; omega

end Base

end DensityShiftD

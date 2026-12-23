import DW.IceCount

/-! # The column formula for the two counts -/

open PowerSeries

namespace DW.IceP

/-! ### The initial state -/

def ini (n k : ℕ) : S (n + k) := fun y => (decide (y.val < n), false)

theorem ini_val (n k y : ℕ) (hy : y ≤ n + k) :
    cnt (fun i : Fin y => ini n k (Fin.castLE hy i)) = min y n ∧
    Zd (n + k) y (fun i : Fin y => ini n k (Fin.castLE hy i)) =
      ∏ j ∈ Finset.range (min y n), z j ^ (n + k - j) := by
  induction y with
  | zero => simp [cnt, Zd]
  | succ y ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have e : (Fin.init fun i : Fin (y + 1) => ini n k (Fin.castLE hy i)) =
      fun i : Fin y => ini n k (Fin.castLE (by omega) i) := rfl
    have e2 : ini n k (Fin.castLE hy (Fin.last y)) = (decide (y < n), false) := rfl
    rw [cnt_succ, Zd, e, h1, h2, e2]
    by_cases hn : y < n
    · rw [show min y n = y by omega, show min (y + 1) n = y + 1 by omega,
        Finset.prod_range_succ]
      simp [sz, mon, hn, show n + k - 1 - y + 1 = n + k - y by omega]
    · rw [show min y n = n by omega, show min (y + 1) n = n by omega]
      simp [sz, mon, hn]

/-! ### Clearing the conjugate from the kernel -/

noncomputable def Kq (n : ℕ) : P :=
  ∏ j ∈ Finset.range n, ∏ i ∈ Finset.range j, (z i ^ 2 + s i * s j)

theorem prod_tri (n : ℕ) : ∏ j ∈ Finset.range n, ∏ i ∈ Finset.range j, z i =
    ∏ j ∈ Finset.range n, z j ^ (n - 1 - j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, ← Finset.prod_mul_distrib, Finset.prod_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    refine Finset.prod_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    rw [← pow_succ]; congr 1; omega

noncomputable def I (n : ℕ) : Ideal P := Ideal.span {p | ∃ i, i < n ∧ p = rel i}

theorem Lam_I {F : ℕ → ℚ⟦X⟧} (hF : Mom F) (c n : ℕ) {p : P} (hp : p ∈ I n) :
    Lam F c n p = 0 := by
  suffices h : ∀ q, Lam F c n (q * p) = 0 by simpa using h 1
  induction hp using Submodule.span_induction with
  | mem p hp => obtain ⟨i, hi, rfl⟩ := hp; exact fun q => Lam_rel hF _ _ _ hi q
  | zero => simp
  | add x y _ _ hx hy => intro q; rw [mul_add, map_add, hx, hy, add_zero]
  | smul a x _ hx => intro q; rw [smul_eq_mul, ← mul_assoc]; exact hx _

theorem clear (n k : ℕ) : (∏ j ∈ Finset.range n, z j ^ (n + k - j)) * Kp n -
    (∏ j ∈ Finset.range n, z j ^ (k + 1)) * Kq n ∈ I n := by
  have h1 : ∏ j ∈ Finset.range n, z j ^ (n + k - j) = (∏ j ∈ Finset.range n, z j ^ (k + 1)) *
      ∏ j ∈ Finset.range n, ∏ i ∈ Finset.range j, z i := by
    rw [prod_tri, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj => ?_
    have := Finset.mem_range.1 hj
    rw [← pow_add]; congr 1; omega
  rw [h1, mul_assoc, ← mul_sub]
  refine Ideal.mul_mem_left _ _ ?_
  rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem, Kp, Kq, ← Finset.prod_mul_distrib, map_prod, map_prod]
  refine Finset.prod_congr rfl fun j hj => ?_
  rw [Kc, ← Finset.prod_mul_distrib, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i hi => ?_
  have := Finset.mem_range.1 hi
  have := Finset.mem_range.1 hj
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
  have e : z i * K i j - (z i ^ 2 + s i * s j) = (- s j) * rel i := by rw [K, rel]; ring
  rw [e]
  exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i, by omega, rfl⟩)

theorem ta_kern (n : ℕ) : ta n (kern n) = Kq n := by
  have h : ∀ i j : Fin n, ta n (MvPolynomial.X (i, true) + MvPolynomial.X (i, false) *
      MvPolynomial.X (j, false)) = z i ^ 2 + s i * s j := by
    intro i j; simp [ta]
  rw [kern, kernR, map_prod]
  simp only [map_prod, h]
  rw [Finset.prod_comm' (t' := Finset.univ) (s' := fun j : Fin n => Finset.Iio j) (by simp), Kq,
    Finset.prod_range]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, Finset.prod_map]
  rfl

/-! ### Configurations as chains -/

theorem ar_row {H : ℕ} (h : Fin H → Bool) (d : Fin (H + 1) → Bool) (hd : d 0 = false) (y : Fin H) :
    ar (fun y => (h y, d y.succ)) y = (h y).toNat + (d y.castSucc).toNat := by
  obtain ⟨y, hy⟩ := y
  rw [ar, hh, dite_eq_left hy]
  rcases y with _ | y
  · have : (Fin.castSucc ⟨0, hy⟩ : Fin (H + 1)) = 0 := rfl
    rw [this, hd]; rfl
  · rw [dd, dite_eq_left (show y < H by omega)]; rfl

/-- The chain of a configuration. -/
def toC {n k : ℕ} (c : Ice n k) : (Fin (n + 1) → S (n + k)) × (Fin n → VV (n + k)) :=
  (fun i y => (c.h i y, c.d i y.succ), c.v)

/-- The configuration of a chain. -/
def ofC {n k : ℕ} (p : (Fin (n + 1) → S (n + k)) × (Fin n → VV (n + k))) : Ice n k where
  h i y := (p.1 i y).1
  v := p.2
  d i := Fin.cons false fun y => (p.1 i y).2

theorem toC_ofC {n k : ℕ} (p : (Fin (n + 1) → S (n + k)) × (Fin n → VV (n + k))) :
    toC (ofC p) = p := by
  simp [toC, ofC]

theorem ofC_toC {n k : ℕ} (c : Ice n k) (hd : ∀ i, c.d i 0 = false) : ofC (toC c) = c := by
  obtain ⟨h, v, d⟩ := c
  simp only [toC, ofC, Ice.mk.injEq, true_and]
  funext i y
  refine Fin.cases ?_ (fun y => ?_) y
  · simpa using (hd i).symm
  · simp

theorem valid_iff {n k : ℕ} (c : Ice n k) (hd : ∀ i, c.d i 0 = false) :
    c.Valid ↔ Chain (ini n k) (toC c).1 (toC c).2 := by
  have hrow := fun (i : Fin (n + 1)) y => ar_row (c.h i) (c.d i) (hd i) y
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    refine ⟨?_, ?_, fun i => ⟨?_, ⟨h3 i, fun y => ?_⟩, h4 i⟩⟩
    · funext y; simp [toC, ini, h1, h5]
    · funext y; simp [toC, zS, h2, h6]
    · intro y hy
      have : y.succ = Fin.last (n + k) := Fin.ext (by simpa using hy)
      simp only [toC]; rw [this, h8]
    · have := h9 i y
      simp only [toC, sz]
      rw [hrow]; omega
  · rintro ⟨h1, h2, h3⟩
    have e1 := fun y => congrFun h1 y
    have e2 := fun y => congrFun h2 y
    simp only [toC, ini, zS, Prod.mk.injEq] at e1 e2
    refine ⟨fun y => (e1 y).1, fun y => (e2 y).1, fun i => (h3 i).2.1.1, fun i => (h3 i).2.2,
      fun y => ?_, fun y => ?_, hd, fun i => ?_, fun i y => ?_⟩
    · exact Fin.cases (hd 0) (fun y => (e1 y).2) y
    · exact Fin.cases (hd _) (fun y => (e2 y).2) y
    · refine Fin.lastCases ?_ (fun i => ?_) i
      · exact (Fin.cases (motive := fun y => c.d (Fin.last n) y = false) (hd _)
          (fun y => (e2 y).2) _)
      · by_cases hH : n + k = 0
        · have : (Fin.last (n + k)) = 0 := Fin.ext (by simpa using hH)
          rw [this, hd]
        · have h4 := (h3 i).1 ⟨n + k - 1, by omega⟩ (by simp; omega)
          have : (Fin.last (n + k)) = Fin.succ ⟨n + k - 1, by omega⟩ :=
            Fin.ext (by simp; omega)
          rw [this]; exact h4
    · have := (h3 i).2.1.2 y
      simp only [toC, sz] at this
      rw [hrow] at this; omega

theorem ofC_d0 {n k : ℕ} (p : (Fin (n + 1) → S (n + k)) × (Fin n → VV (n + k))) (i) :
    (ofC p).d i 0 = false := rfl

theorem iceCount_eq (n k : ℕ) : (iceCount n k : ℚ) = N n (ini n k) := by
  have e : iceCount n k = Fintype.card {p : (Fin (n + 1) → S (n + k)) × (Fin n → VV (n + k)) //
      Chain (ini n k) p.1 p.2} := by
    refine Fintype.card_congr
      { toFun := fun c => ⟨toC c.1, (valid_iff c.1 c.2.2.2.2.2.2.2.1).1 c.2⟩
        invFun := fun p => ⟨ofC p.1, (valid_iff _ (ofC_d0 p.1)).2 (by rw [toC_ofC]; exact p.2)⟩
        left_inv := fun c => Subtype.ext (ofC_toC c.1 c.2.2.2.2.2.2.2.1)
        right_inv := fun p => Subtype.ext (toC_ofC p.1) }
  rw [e, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum, Fintype.sum_prod_type, N]
  simp

end DW.IceP

namespace DW
open IceP

/-- The column formula. -/
theorem ice_statement : IceStatement := by
  intro x t hr n k
  have hF := mom_of_roots hr
  obtain ⟨h1, h2⟩ := ini_val n k (n + k) le_rfl
  rw [show min (n + k) n = n by omega] at h1 h2
  rw [iceCount_eq, N_eq hF n (ini n k) h1,
    L_eq (F := fun a => x ^ a - t ^ a) (Fice x t k) n k (fun _ => rfl), ta_kern, ← sub_eq_zero,
    ← map_sub]
  refine Lam_I hF 0 n ?_
  have := clear n k
  rwa [← h2] at this

end DW


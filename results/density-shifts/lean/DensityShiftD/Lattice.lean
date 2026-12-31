import Mathlib

/-!
# The lattice `E ∣ z₀ + m z₁ + ⋯ + m^(d-1) z_(d-1)` with `E = m^d + 1`
-/

namespace DensityShiftD

open Finset

/-- The linear form. -/
def phi {d : ℕ} (m : ℕ) (z : Fin d → ℤ) : ℤ := ∑ i : Fin d, (m : ℤ) ^ (i : ℕ) * z i

/-- The modulus. -/
def modE (d m : ℕ) : ℕ := m ^ d + 1

/-- Membership in the lattice. -/
def Lam {d : ℕ} (m : ℕ) (z : Fin d → ℤ) : Prop := ((modE d m : ℕ) : ℤ) ∣ phi m z

instance {d : ℕ} (m : ℕ) : DecidablePred (Lam (d := d) m) := fun z => by
  unfold Lam; infer_instance

lemma modE_pos (d m : ℕ) : 0 < modE d m := by unfold modE; omega

lemma phi_sub {d : ℕ} (m : ℕ) (x y : Fin d → ℤ) : phi m (x - y) = phi m x - phi m y := by
  simp [phi, mul_sub, Finset.sum_sub_distrib]

lemma phi_add {d : ℕ} (m : ℕ) (x y : Fin d → ℤ) : phi m (x + y) = phi m x + phi m y := by
  simp [phi, mul_add, Finset.sum_add_distrib]

/-- Balanced digits are unique. -/
lemma eq_zero_of_phi {m : ℕ} (hm : 0 < m) : ∀ {d : ℕ} (t : Fin d → ℤ), (∀ i, |t i| < m) →
    phi m t = 0 → t = 0 := by
  intro d
  induction d with
  | zero => intro t _ _; ext i; exact i.elim0
  | succ d ih =>
    intro t ht h
    have h1 : phi m t = t 0 + m * phi m (fun i : Fin d => t i.succ) := by
      unfold phi
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ, pow_succ]
      congr 1; exact Finset.sum_congr rfl fun i _ => by ring
    have h2 : t 0 = 0 := by
      refine Int.eq_zero_of_abs_lt_dvd (m := m) ?_ (ht 0)
      exact ⟨-phi m (fun i : Fin d => t i.succ), by rw [h1] at h; linarith⟩
    have h3 : phi m (fun i : Fin d => t i.succ) = 0 := by
      rw [h1, h2, zero_add] at h
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h (by exact_mod_cast hm.ne')
      · exact h
    have h4 := ih _ (fun i => ht i.succ) h3
    ext i
    refine Fin.cases h2 (fun j => ?_) i
    exact congrFun h4 j

lemma abs_phi_lt {m : ℕ} (hm : 0 < m) {d : ℕ} (t : Fin d → ℤ) (ht : ∀ i, |t i| < m) :
    |phi m t| < (modE d m : ℕ) := by
  have h1 : |phi m t| ≤ ∑ i : Fin d, (m : ℤ) ^ (i : ℕ) * ((m : ℤ) - 1) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (m : ℤ) ^ (i : ℕ))]
    have := ht i
    exact mul_le_mul_of_nonneg_left (by omega) (by positivity)
  rw [Fin.sum_univ_eq_sum_range (fun i => (m : ℤ) ^ i * ((m : ℤ) - 1)) d, ← Finset.sum_mul,
    geom_sum_mul] at h1
  unfold modE; push_cast; linarith

/-- Two lattice points at sup-distance below `m` are equal. -/
lemma Lam.eq {d m : ℕ} (hm : 0 < m) {x y : Fin d → ℤ} (hx : Lam m x) (hy : Lam m y)
    (h : ∀ i, |x i - y i| < m) : x = y := by
  have h1 : phi m (x - y) = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd (m := (modE d m : ℕ)) ?_ (abs_phi_lt hm _ h)
    rw [phi_sub]; exact dvd_sub hx hy
  exact sub_eq_zero.1 (eq_zero_of_phi hm _ h h1)

lemma Lam.add_mul {d m : ℕ} {x : Fin d → ℤ} (hx : Lam m x) (k : Fin d → ℤ) (Q : ℤ) :
    Lam m (fun i => x i + (Q * (modE d m : ℕ)) * k i) := by
  have : phi m (fun i => x i + (Q * (modE d m : ℕ)) * k i) =
      phi m x + (modE d m : ℕ) * (Q * phi m k) := by
    unfold phi
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  unfold Lam; rw [this]; exact dvd_add hx (dvd_mul_right _ _)

lemma lam_congr {d m : ℕ} {x y : Fin d → ℤ} (h : ∀ i, ((modE d m : ℕ) : ℤ) ∣ y i - x i) :
    Lam m x ↔ Lam m y := by
  have h1 : ((modE d m : ℕ) : ℤ) ∣ phi m (y - x) :=
    Finset.dvd_sum fun i _ => Dvd.dvd.mul_left (h i) _
  rw [phi_sub] at h1
  unfold Lam
  constructor
  · intro h2; have := dvd_add h1 h2; rwa [sub_add_cancel] at this
  · intro h2; have := dvd_sub h2 h1; rwa [sub_sub_cancel] at this

/-- The lattice points of a line in an interval. -/
lemma line_count {d m : ℕ} (i : Fin d) (a r : ℤ) (n : ℕ) :
    n / modE d m ≤ ((Ico a (a + n)).filter
      (fun x => ((modE d m : ℕ) : ℤ) ∣ (m : ℤ) ^ (i : ℕ) * x + r)).card ∧
    ((Ico a (a + n)).filter
      (fun x => ((modE d m : ℕ) : ℤ) ∣ (m : ℤ) ^ (i : ℕ) * x + r)).card ≤ n / modE d m + 1 ∧
    (modE d m ∣ n → ((Ico a (a + n)).filter
      (fun x => ((modE d m : ℕ) : ℤ) ∣ (m : ℤ) ^ (i : ℕ) * x + r)).card ≤ n / modE d m) := by
  set E := modE d m with hE
  have hEpos : 0 < E := modE_pos d m
  have hEz : (0 : ℤ) < E := by exact_mod_cast hEpos
  -- `m ^ i` is invertible modulo `E`
  obtain ⟨s, hs⟩ : ∃ s : ℤ, (E : ℤ) ∣ (m : ℤ) ^ (i : ℕ) * s - 1 := by
    refine ⟨-(m : ℤ) ^ (d - i), ⟨-1, ?_⟩⟩
    have : (m : ℤ) ^ (i : ℕ) * (m : ℤ) ^ (d - i) = (m : ℤ) ^ d := by
      rw [← pow_add]; congr 1; omega
    rw [mul_neg, this, hE]; unfold modE; push_cast; ring
  have hiff : ∀ x : ℤ, (E : ℤ) ∣ (m : ℤ) ^ (i : ℕ) * x + r ↔ x ≡ -(s * r) [ZMOD E] := by
    intro x
    rw [Int.modEq_comm, Int.modEq_iff_dvd, sub_neg_eq_add]
    constructor
    · intro h
      have h2 := dvd_sub (Dvd.dvd.mul_left h s) (Dvd.dvd.mul_left hs x)
      convert h2 using 1; ring
    · intro h
      have h2 := dvd_sub (Dvd.dvd.mul_left h ((m : ℤ) ^ (i : ℕ))) (Dvd.dvd.mul_left hs r)
      convert h2 using 1; ring
  simp only [hiff]
  have hc := Int.Ico_filter_modEq_card a (a + n) hEz (-(s * r))
  set c := ((Ico a (a + n)).filter (fun x => x ≡ -(s * r) [ZMOD E])).card
  set α : ℚ := ((a - -(s * r) : ℤ) : ℚ) / (E : ℤ) with hα
  have hE' : (0 : ℚ) < E := by exact_mod_cast hEpos
  have hsplit : ((a + n - -(s * r) : ℤ) : ℚ) / (E : ℤ) = α + (n : ℚ) / E := by
    rw [hα]; push_cast; field_simp; ring
  have hc' : (c : ℤ) = max (⌈α + (n : ℚ) / E⌉ - ⌈α⌉) 0 := by
    rw [← hsplit, hα]; push_cast at hc ⊢; exact hc
  have hdm := Nat.div_add_mod n E
  have hml := Nat.mod_lt n hEpos
  have hnE : (n : ℚ) / E = (n / E : ℕ) + ((n % E : ℕ) : ℚ) / E := by
    field_simp; exact_mod_cast hdm.symm
  have e1 : (0 : ℚ) ≤ ((n % E : ℕ) : ℚ) / E := by positivity
  have e2 : ((n % E : ℕ) : ℚ) / E ≤ 1 := by
    rw [div_le_one hE']; exact_mod_cast hml.le
  have key : ⌈α + (n : ℚ) / E⌉ = ⌈α + ((n % E : ℕ) : ℚ) / E⌉ + (n / E : ℕ) := by
    rw [hnE, ← Int.ceil_add_natCast]; congr 1; ring
  have k1 : ⌈α⌉ ≤ ⌈α + ((n % E : ℕ) : ℚ) / E⌉ := Int.ceil_le_ceil (by linarith)
  have k2 : ⌈α + ((n % E : ℕ) : ℚ) / E⌉ ≤ ⌈α⌉ + 1 := by
    rw [← Int.ceil_add_one]; exact Int.ceil_le_ceil (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · zify; rw [hc', key]; refine le_max_of_le_left ?_; push_cast; linarith
  · zify; rw [hc', key]; refine max_le ?_ (by positivity); push_cast; linarith
  · intro hdvd
    have : n % E = 0 := Nat.mod_eq_zero_of_dvd hdvd
    zify; rw [hc', key, this]; refine max_le ?_ (by positivity); simp

/-- The lattice points of a product set, from the count on lines in direction `i`. -/
lemma count_fiber {d m : ℕ} (J : Fin d → Finset ℤ) (i : Fin d) :
    ((Fintype.piFinset J).filter (Lam m)).card =
      ∑ r ∈ Fintype.piFinset (Function.update J i {0}),
        ((J i).filter (fun x => ((modE d m : ℕ) : ℤ) ∣ (m : ℤ) ^ (i : ℕ) * x + phi m r)).card := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := fun z => Function.update z i 0)
    (t := Fintype.piFinset (Function.update J i {0}))]
  · refine Finset.sum_congr rfl fun r hr => ?_
    rw [Fintype.mem_piFinset] at hr
    have hr0 : r i = 0 := by simpa using hr i
    have hrj : ∀ j, j ≠ i → r j ∈ J j := fun j hj => by simpa [hj] using hr j
    have hphi : ∀ x : ℤ, phi m (Function.update r i x) = (m : ℤ) ^ (i : ℕ) * x + phi m r := by
      intro x
      unfold phi
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (f := fun j : Fin d => (m : ℤ) ^ (j : ℕ) * r j) _ (Finset.mem_univ i),
        Function.update_self, hr0, mul_zero, zero_add]
      congr 1
      exact Finset.sum_congr rfl fun j hj => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    refine Finset.card_bij' (fun z _ => z i) (fun x _ => Function.update r i x) ?_ ?_ ?_ ?_
    · intro z hz
      simp only [mem_filter, Fintype.mem_piFinset] at hz
      obtain ⟨⟨h1, h2⟩, h3⟩ := hz
      have : z = Function.update r i (z i) := by rw [← h3]; simp
      rw [mem_filter]
      refine ⟨h1 i, ?_⟩
      rw [← hphi, ← this]; exact h2
    · intro x hx
      rw [mem_filter] at hx
      simp only [mem_filter, Fintype.mem_piFinset]
      refine ⟨⟨fun j => ?_, ?_⟩, ?_⟩
      · by_cases hj : j = i
        · subst hj; simpa using hx.1
        · rw [Function.update_of_ne hj]; exact hrj j hj
      · unfold Lam; rw [hphi]; exact hx.2
      · rw [Function.update_idem]; conv_rhs => rw [← Function.update_eq_self i r, hr0]
    · intro z hz
      simp only [mem_filter] at hz
      change Function.update r i (z i) = z
      rw [← hz.2]; simp
    · intro x _; simp
  · intro z hz
    simp only [coe_filter, Set.mem_setOf_eq, Fintype.mem_piFinset] at hz
    simp only [Finset.mem_coe, Fintype.mem_piFinset]
    intro j
    by_cases hj : j = i
    · subst hj; simp
    · simpa [hj] using hz.1 j

lemma card_update {d : ℕ} (J : Fin d → Finset ℤ) (i : Fin d) :
    (Fintype.piFinset (Function.update J i {0})).card = ∏ j ∈ univ.erase i, (J j).card := by
  rw [Fintype.card_piFinset, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [Function.update_self, card_singleton, one_mul]
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

lemma count_le {d m : ℕ} (J : Fin d → Finset ℤ) (i : Fin d) (hi : ℕ)
    (h : ∀ r : ℤ, ((J i).filter
      (fun x => ((modE d m : ℕ) : ℤ) ∣ (m : ℤ) ^ (i : ℕ) * x + r)).card ≤ hi) :
    ((Fintype.piFinset J).filter (Lam m)).card ≤ (∏ j ∈ univ.erase i, (J j).card) * hi := by
  rw [count_fiber J i, ← card_update J i, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun r _ => h _

lemma le_count {d m : ℕ} (J : Fin d → Finset ℤ) (i : Fin d) (lo : ℕ)
    (h : ∀ r : ℤ, lo ≤ ((J i).filter
      (fun x => ((modE d m : ℕ) : ℤ) ∣ (m : ℤ) ^ (i : ℕ) * x + r)).card) :
    (∏ j ∈ univ.erase i, (J j).card) * lo ≤ ((Fintype.piFinset J).filter (Lam m)).card := by
  rw [count_fiber J i, ← card_update J i, ← smul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun r _ => h _

/-- Lattice points in a cube, by cells of side `m`. -/
lemma count_cube_le {d m : ℕ} (hm : 0 < m) (v : Fin d → ℤ) (n : ℕ) :
    ((Fintype.piFinset fun i => Ico (v i) (v i + n)).filter (Lam m)).card ≤ (n / m + 1) ^ d := by
  classical
  have hmz : (0 : ℤ) < m := by exact_mod_cast hm
  have : (Fintype.piFinset fun _ : Fin d => Finset.Icc (0 : ℤ) (n / m : ℕ)).card
      = (n / m + 1) ^ d := by
    rw [Fintype.card_piFinset]
    simp only [Int.card_Icc, prod_const, card_univ, Fintype.card_fin]
    congr 1
  rw [← this]
  refine Finset.card_le_card_of_injOn (fun z i => (z i - v i) / m) ?_ ?_
  · intro z hz
    simp only [coe_filter, Set.mem_setOf_eq, Fintype.mem_piFinset, mem_Ico] at hz
    simp only [Finset.mem_coe, Fintype.mem_piFinset, mem_Icc]
    intro i
    have := hz.1 i
    refine ⟨Int.ediv_nonneg (by omega) hmz.le, ?_⟩
    rw [Int.natCast_div]
    exact Int.ediv_le_ediv hmz (by omega)
  · intro x hx y hy hxy
    simp only [coe_filter, Set.mem_setOf_eq] at hx hy
    refine Lam.eq hm hx.2 hy.2 fun i => ?_
    have h1 : (x i - v i) / m = (y i - v i) / m := congrFun hxy i
    have a1 := Int.mul_ediv_add_emod (x i - v i) m
    have a2 := Int.mul_ediv_add_emod (y i - v i) m
    have b1 := Int.emod_nonneg (x i - v i) hmz.ne'
    have b2 := Int.emod_nonneg (y i - v i) hmz.ne'
    have c1 := Int.emod_lt_of_pos (x i - v i) hmz
    have c2 := Int.emod_lt_of_pos (y i - v i) hmz
    rw [h1] at a1
    rw [abs_lt]; constructor <;> linarith

end DensityShiftD

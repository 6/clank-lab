import Margins

/-! The three outer draws in the dyadic construction. Only the number of
speed indices depends on the stage. The extra sorting stage has no mass. -/

namespace Traffic.V2.DyadLaw
noncomputable section
open Finset

abbrev Sample := Σ _ : ℕ, Σ _ : ℕ, ℕ

def n (N : ℕ) : ℕ := 2 ^ (2 * N)
def k (N i : ℕ) : ℕ := 2 ^ (2 * N - i)
def L (R i : ℕ) : ℕ := 2 ^ i * R

/-- Block size for sorting, including the final index order. -/
def K (N i : ℕ) : ℕ := if i ≤ N then k N i else 1

variable {N R Z i j t : ℕ}

lemma n_pos (N : ℕ) : 0 < n N := Nat.pow_pos (by decide)
lemma k_pos (N i : ℕ) : 0 < k N i := Nat.pow_pos (by decide)
lemma L_pos (hR : 0 < R) (i : ℕ) : 0 < L R i :=
  Nat.mul_pos (Nat.pow_pos (by decide)) hR

def stages (N : ℕ) : Law ℕ :=
  Law.uniform (range (N + 1)) ⟨0, mem_range.mpr (Nat.succ_pos _)⟩

def speeds (hR : 0 < R) (i : ℕ) : Law ℕ :=
  Law.uniform (range (L R i)) ⟨0, mem_range.mpr (L_pos hR i)⟩

def shifts (hZ : 0 < Z) : Law ℕ :=
  Law.uniform (Ico Z (2 * Z)) ⟨Z, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩

def law (N : ℕ) (hR : 0 < R) (hZ : 0 < Z) : Law Sample :=
  (stages N).joint (β := fun _ => Σ _ : ℕ, ℕ) fun i =>
    (speeds hR i).joint (β := fun _ => ℕ) fun _ => shifts hZ

theorem mem {hR : 0 < R} {hZ : 0 < Z} {x : Sample} :
    x ∈ (law N hR hZ).S ↔
      x.1 ≤ N ∧ x.2.1 < L R x.1 ∧ Z ≤ x.2.2 ∧ x.2.2 < 2 * Z := by
  simp only [law, stages, speeds, shifts, Law.joint, Law.uniform,
    mem_sigma, mem_range, Nat.lt_succ_iff, mem_Ico]

theorem avg (N : ℕ) (hR : 0 < R) (hZ : 0 < Z) (f : Sample → ℝ) :
    (law N hR hZ).avg f = (stages N).avg fun i =>
      (speeds hR i).avg fun j => (shifts hZ).avg fun t => f ⟨i,j,t⟩ := by
  simp only [law, Law.joint_avg]

theorem avg_sum (N : ℕ) (hR : 0 < R) (hZ : 0 < Z) (f : Sample → ℝ) :
    (law N hR hZ).avg f =
      (∑ i ∈ range (N + 1),
        (∑ j ∈ range (L R i),
          (∑ t ∈ Ico Z (2 * Z), f ⟨i,j,t⟩) / Z) / L R i) / (↑N + 1 : ℝ) := by
  rw [avg]
  have hz : 2 * Z - Z = Z := by omega
  simp only [stages, speeds, shifts, Law.avg, Law.uniform, card_range,
    Nat.card_Ico, hz, Nat.cast_add, Nat.cast_one, ← mul_sum, mul_one,
    div_eq_inv_mul]

theorem blocks (hi : i ≤ N) : 2 ^ i * k N i = n N := by
  rw [k, n, ← pow_add, Nat.add_sub_of_le (show i ≤ 2 * N by omega)]

theorem min_k (hi : i ≤ N) : 2 ^ N ≤ k N i :=
  Nat.pow_le_pow_right (by decide) (by omega : N ≤ 2 * N - i)

theorem sizes {hR : 0 < R} {hZ : 0 < Z} {x : Sample} (hx : x ∈ (law N hR hZ).S) :
    2 ^ x.1 * k N x.1 = n N ∧ 2 ^ N ≤ k N x.1 :=
  ⟨blocks (mem.mp hx).1, min_k (mem.mp hx).1⟩

theorem L_next (R i : ℕ) : L R (i + 1) = L R i + L R i := by
  rw [L, L, pow_succ, Nat.mul_two, Nat.add_mul]

theorem k_half (hi : i < N) : k N i = 2 * k N (i + 1) := by
  rw [k, k, show 2 * N - i = 2 * N - (i + 1) + 1 by omega, pow_succ, Nat.mul_comm]

lemma K_eq (hi : i ≤ N) : K N i = k N i := by simp [K, hi]
@[simp] lemma K_zero (N : ℕ) : K N 0 = n N := by simp [K, k, n]
@[simp] lemma K_final (N : ℕ) : K N (N + 1) = 1 := by simp [K]

theorem K_dvd (N i : ℕ) : K N (i + 1) ∣ K N i := by
  by_cases hi : i < N
  · rw [K_eq hi, K_eq hi.le, k_half hi]
    exact dvd_mul_left _ _
  · rw [K, ite_eq_right (by omega)]
    exact one_dvd _

/-- The two step hypotheses for a sorting budget of length N+1. -/
theorem transitions (N R : ℕ) :
    (∀ i < N + 1, K N (i + 1) ∣ K N i) ∧
    (∀ i < N + 1, L R (i + 1) = L R i + L R i) :=
  ⟨fun i _ => K_dvd N i, fun i _ => L_next R i⟩

def ν (N R : ℕ) (δ : ℝ) : ℝ := δ ^ 2 / (2 * n N * R)
def speed (N R : ℕ) (δ : ℝ) (i j : ℕ) : ℝ := ↑(L R i + j) * ν N R δ
def s (Z : ℕ) : ℝ := 1 / (4 * Z)
def z (Z t : ℕ) : ℝ := ↑t * s Z

variable {δ : ℝ}

lemma ν_pos (N : ℕ) (hR : 0 < R) (hδ : 0 < δ) : 0 < ν N R δ := by
  have hn := n_pos N
  unfold ν
  positivity

lemma s_pos (hZ : 0 < Z) : 0 < s Z := by
  unfold s
  positivity

lemma L_mul_k (R : ℕ) (hi : i ≤ N) : L R i * k N i = n N * R := by
  rw [L, Nat.mul_right_comm, blocks hi]

theorem left_endpoint (hR : 0 < R) (hi : i ≤ N) (δ : ℝ) :
    (L R i : ℝ) * ν N R δ = δ ^ 2 / (2 * k N i) := by
  have hL : (L R i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (L_pos hR i).ne'
  have hd : (2 : ℝ) * n N * R = L R i * (2 * (k N i : ℝ)) := by
    rw [mul_assoc, ← Nat.cast_mul, ← L_mul_k R hi, Nat.cast_mul, mul_left_comm]
  rw [ν, hd, ← mul_div_assoc, mul_div_mul_left _ _ hL]

theorem right_endpoint (hR : 0 < R) (hi : i ≤ N) (δ : ℝ) :
    speed N R δ i (L R i) = δ ^ 2 / k N i := by
  rw [speed, Nat.cast_add, add_mul, left_endpoint hR hi, ← two_mul,
    ← mul_div_assoc, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

theorem speed_next (N R i : ℕ) (δ : ℝ) :
    speed N R δ i (L R i) = speed N R δ (i + 1) 0 := by
  simp [speed, L_next]

theorem speed_range (hR : 0 < R) (hδ : 0 < δ) (hi : i ≤ N) (hj : j < L R i) :
    δ ^ 2 / (2 * k N i) ≤ speed N R δ i j ∧ speed N R δ i j < δ ^ 2 / k N i := by
  rw [← right_endpoint hR hi, ← left_endpoint hR hi]
  have hv := ν_pos N hR hδ
  exact ⟨mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_right _ _)) hv.le,
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr (Nat.add_lt_add_left hj _)) hv⟩

theorem z_range (hZ : 0 < Z) (ht : Z ≤ t) (ht' : t < 2 * Z) :
    1 / 4 ≤ z Z t ∧ z Z t < 1 / 2 := by
  have h₀ := s_pos hZ
  have hz : (Z : ℝ) * s Z = 1 / 4 := by
    rw [s, mul_comm (4 : ℝ), ← mul_div_assoc,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hZ.ne')]
  have hu : ((2 * Z : ℕ) : ℝ) * s Z = 1 / 2 := by
    rw [Nat.cast_mul, mul_assoc, hz]
    norm_num
  rw [← hz, ← hu]
  exact ⟨mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ht) h₀.le,
    mul_lt_mul_of_pos_right (Nat.cast_lt.mpr ht') h₀⟩

theorem ranges {hR : 0 < R} {hZ : 0 < Z} {x : Sample}
    (hδ : 0 < δ) (hx : x ∈ (law N hR hZ).S) :
    (δ ^ 2 / (2 * k N x.1) ≤ speed N R δ x.1 x.2.1 ∧
      speed N R δ x.1 x.2.1 < δ ^ 2 / k N x.1) ∧
    (1 / 4 ≤ z Z x.2.2 ∧ z Z x.2.2 < 1 / 2) := by
  obtain ⟨hi,hj,ht,ht'⟩ := mem.mp hx
  exact ⟨speed_range hR hδ hi hj, z_range hZ ht ht'⟩

variable {m D B M b : ℕ} {ρ r η : ℝ}

/-- A single margin allowance, checked at the smallest block size, applies
to any decomposition with blocks at least that large. -/
theorem fraction (hb : 2 ^ N ≤ b) (hm : m = D + B * b)
    (hd : (D : ℝ) ≤ ρ * m) (hr : 2 * (M : ℝ) + 2 ≤ r * 2 ^ N)
    (hr0 : 0 ≤ r) (hη : 0 ≤ η) :
    ∑ a : Fin m, Law.flag (Margins.skip D b M ⌈η * b⌉₊ a) ≤ (ρ + r + η) * m := by
  have hp : 0 < b := lt_of_lt_of_le (Nat.pow_pos (by decide : 0 < 2)) hb
  have hl : (2 : ℝ) ^ N ≤ b := by exact_mod_cast hb
  exact Margins.fraction hp hm hd (hr.trans (mul_le_mul_of_nonneg_left hl hr0)) hr0 hη

theorem fraction_mem {hR : 0 < R} {hZ : 0 < Z} {x : Sample}
    (hx : x ∈ (law N hR hZ).S) (hm : m = D + n N)
    (hd : (D : ℝ) ≤ ρ * m) (hr : 2 * (M : ℝ) + 2 ≤ r * 2 ^ N)
    (hr0 : 0 ≤ r) (hη : 0 ≤ η) :
    ∑ a : Fin m, Law.flag (Margins.skip D (k N x.1) M ⌈η * k N x.1⌉₊ a) ≤
      (ρ + r + η) * m := by
  obtain ⟨he,hb⟩ := sizes hx
  exact fraction hb (B := 2 ^ x.1) (by rw [he, hm]) hd hr hr0 hη

/-- Averaging costs no further margin. -/
theorem fraction_avg (N : ℕ) (hR : 0 < R) (hZ : 0 < Z) (hm : m = D + n N)
    (hd : (D : ℝ) ≤ ρ * m) (hr : 2 * (M : ℝ) + 2 ≤ r * 2 ^ N)
    (hr0 : 0 ≤ r) (hη : 0 ≤ η) :
    (law N hR hZ).avg (fun x =>
      ∑ a : Fin m, Law.flag (Margins.skip D (k N x.1) M ⌈η * k N x.1⌉₊ a)) ≤
      (ρ + r + η) * m := by
  refine le_trans ((law N hR hZ).mono (g := fun _ => (ρ + r + η) * m) ?_)
    ((law N hR hZ).const _).le
  exact fun _ hx => fraction_mem hx hm hd hr hr0 hη

/-- Take r = (2M + 2) / 2^N independently of all three draws. -/
theorem fraction_exact (N M : ℕ) (hR : 0 < R) (hZ : 0 < Z) (hm : m = D + n N)
    (hd : (D : ℝ) ≤ ρ * m) (hη : 0 ≤ η) :
    (law N hR hZ).avg (fun x =>
      ∑ a : Fin m, Law.flag (Margins.skip D (k N x.1) M ⌈η * k N x.1⌉₊ a)) ≤
      (ρ + (2 * (M : ℝ) + 2) / 2 ^ N + η) * m :=
  fraction_avg N hR hZ hm hd (by rw [div_mul_cancel₀ _ (by positivity)])
    (by positivity) hη

end
end Traffic.V2.DyadLaw

#print axioms Traffic.V2.DyadLaw.law
#print axioms Traffic.V2.DyadLaw.mem
#print axioms Traffic.V2.DyadLaw.avg
#print axioms Traffic.V2.DyadLaw.avg_sum
#print axioms Traffic.V2.DyadLaw.blocks
#print axioms Traffic.V2.DyadLaw.min_k
#print axioms Traffic.V2.DyadLaw.sizes
#print axioms Traffic.V2.DyadLaw.L_next
#print axioms Traffic.V2.DyadLaw.k_half
#print axioms Traffic.V2.DyadLaw.K_final
#print axioms Traffic.V2.DyadLaw.K_dvd
#print axioms Traffic.V2.DyadLaw.transitions
#print axioms Traffic.V2.DyadLaw.L_mul_k
#print axioms Traffic.V2.DyadLaw.left_endpoint
#print axioms Traffic.V2.DyadLaw.right_endpoint
#print axioms Traffic.V2.DyadLaw.speed_next
#print axioms Traffic.V2.DyadLaw.speed_range
#print axioms Traffic.V2.DyadLaw.z_range
#print axioms Traffic.V2.DyadLaw.ranges
#print axioms Traffic.V2.DyadLaw.fraction
#print axioms Traffic.V2.DyadLaw.fraction_mem
#print axioms Traffic.V2.DyadLaw.fraction_avg
#print axioms Traffic.V2.DyadLaw.fraction_exact

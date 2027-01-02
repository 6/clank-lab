import RankThreshold

/-!
# Static merging identities

A merge retains the original label type. The first endpoint carries the combined
mass and the barycentre, and the second endpoint carries zero mass. Use `rep`
to interpret an original label after merging. `angular_sub_two_rank` and
`kinetic_two` take two distinct unordered edges in the original labelling.
-/

noncomputable section
namespace RankThreshold
namespace Merge

open Finset
variable {n d : ℕ}

/-- The label representing an original body after merging `j` into `i`. -/
def rep (i j k : Fin n) : Fin n := if k = j then i else k

def masses (m : Fin n → ℝ) (i j k : Fin n) : ℝ :=
  if k = i then m i + m j else if k = j then 0 else m k

def bary (a b : ℝ) (x y : Vec d) : Vec d :=
  (a + b)⁻¹ • (a • x + b • y)

def points (m : Fin n → ℝ) (q : Points n d) (i j k : Fin n) : Vec d :=
  if k = i then bary (m i) (m j) (q i) (q j) else q k

def state (m : Fin n → ℝ) (z : State n d) (i j : Fin n) : State n d :=
  (points m z.1 i j, points m z.2 i j)

def reduced (m : Fin n → ℝ) (i j : Fin n) : ℝ := m i * m j / (m i + m j)

def wedge (x y : Vec d) : Matrix (Fin d) (Fin d) ℝ :=
  fun a b => x a * y b - x b * y a

def internal (m : Fin n → ℝ) (z : State n d) (i j : Fin n) :=
  reduced m i j • wedge (z.1 i - z.1 j) (z.2 i - z.2 j)

def kinetic (m : Fin n → ℝ) (v : Points n d) : ℝ :=
  ∑ i, m i / 2 * ‖v i‖ ^ 2

def relative (m : Fin n → ℝ) (v : Points n d) (i j : Fin n) : ℝ :=
  reduced m i j / 2 * ‖v i - v j‖ ^ 2

variable {i j k l : Fin n} {m : Fin n → ℝ}

theorem binding_eq (m : Fin n → ℝ) (z : State n d) (i j : Fin n) :
    binding m z i j = m i * m j / ‖z.1 i - z.1 j‖ - relative m z.2 i j := by
  simp only [binding, relative, reduced, div_eq_mul_inv, mul_inv_rev]
  ring

theorem points_rep (i j : Fin n) (m : Fin n → ℝ) (q : Points n d) (k : Fin n) :
    points m q i j (rep i j k) =
      if k = i ∨ k = j then bary (m i) (m j) (q i) (q j) else q k := by
  by_cases hj : k = j
  · simp [rep, points, hj]
  · simp [rep, points, hj]

theorem rep_ne_retired (hij : i ≠ j) (k : Fin n) : rep i j k ≠ j := by
  unfold rep
  split <;> assumption

theorem rep_ne (hkl : k ≠ l) (h₁ : (k,l) ≠ (i,j)) (h₂ : (k,l) ≠ (j,i)) :
    rep i j k ≠ rep i j l := by
  unfold rep
  split_ifs <;> grind

theorem masses_pos (hm : ∀ t, 0 < m t) (hk : k ≠ j) (i : Fin n) :
    0 < masses m i j k := by
  simp only [masses, ite_eq_right hk]
  split
  · exact add_pos (hm _) (hm _)
  · exact hm _

private theorem sum_pair {A : Type*} [AddCommMonoid A] (hij : i ≠ j)
    (f g : Fin n → A) (c : A)
    (hoff : ∀ t, t ≠ i → t ≠ j → f t = g t)
    (hpair : f i + f j = g i + g j + c) :
    ∑ t, f t = (∑ t, g t) + c := by
  have he : ∑ t ∈ (univ.erase i).erase j, f t =
      ∑ t ∈ (univ.erase i).erase j, g t := by
    refine sum_congr rfl fun t ht => ?_
    simp only [mem_erase, mem_univ, and_true] at ht
    exact hoff t ht.2 ht.1
  have hj : j ∈ univ.erase i := by simp [hij.symm]
  rw [← add_sum_erase _ f (mem_univ i), ← add_sum_erase _ g (mem_univ i),
      ← add_sum_erase _ f hj, ← add_sum_erase _ g hj, ← add_assoc, hpair, he]
  ac_rfl

theorem sum_masses (hij : i ≠ j) (m : Fin n → ℝ) :
    ∑ t, masses m i j t = ∑ t, m t := by
  simpa using sum_pair hij (masses m i j) m 0
    (by intro t ht ht'; simp [masses, ht, ht'])
    (by simp [masses, hij.symm])

theorem center_points (hij : i ≠ j) (hp : m i + m j ≠ 0) (q : Points n d) :
    center (masses m i j) (points m q i j) = center m q := by
  unfold center
  rw [sum_masses hij]
  congr 1
  simpa using sum_pair hij (fun t => masses m i j t • points m q i j t)
    (fun t => m t • q t) 0
    (by intro t ht ht'; simp [masses, points, ht, ht'])
    (by simp [masses, points, hij.symm, bary, smul_inv_smul₀ hp])

private theorem pair_kinetic (a b : ℝ) (hp : a + b ≠ 0) (x y : Vec d) :
    a / 2 * ‖x‖ ^ 2 + b / 2 * ‖y‖ ^ 2 =
    (a+b) / 2 * ‖bary a b x y‖ ^ 2 + a*b/(a+b) / 2 * ‖x-y‖ ^ 2 := by
  simp only [bary, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, norm_add_sq_real,
    norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right]
  field_simp
  ring

/-- Decomposition in any inertial frame. -/
theorem kinetic_merge (hij : i ≠ j) (hp : m i + m j ≠ 0) (v : Points n d) :
    kinetic m v = kinetic (masses m i j) (points m v i j) + relative m v i j := by
  unfold kinetic
  apply sum_pair hij
  · intro t ht ht'
    simp [masses, points, ht, ht']
  · simpa [masses, points, hij.symm, relative, reduced] using
      pair_kinetic (m i) (m j) hp (v i) (v j)

theorem masses_nonneg (hm : ∀ t, 0 ≤ m t) (i j k : Fin n) : 0 ≤ masses m i j k := by
  unfold masses
  split_ifs
  · exact add_nonneg (hm _) (hm _)
  · exact le_rfl
  · exact hm _

theorem kinetic_nonneg (hm : ∀ t, 0 ≤ m t) (v : Points n d) : 0 ≤ kinetic m v := by
  exact sum_nonneg fun t _ => mul_nonneg (div_nonneg (hm t) (by norm_num)) (sq_nonneg _)

theorem relative_le_kinetic (hm : ∀ t, 0 ≤ m t) (hij : i ≠ j)
    (hp : m i + m j ≠ 0) (v : Points n d) : relative m v i j ≤ kinetic m v := by
  rw [kinetic_merge hij hp]
  exact le_add_of_nonneg_left (kinetic_nonneg (masses_nonneg hm i j) _)

/-- The exact kinetic remainder in terms of the original pair's binding. -/
theorem kinetic_merge_binding (hij : i ≠ j) (hp : m i + m j ≠ 0) (z : State n d) :
    kinetic (masses m i j) (points m z.2 i j) =
    kinetic m z.2 - m i * m j / ‖z.1 i - z.1 j‖ + binding m z i j := by
  rw [kinetic_merge hij hp z.2, binding_eq]
  ring

theorem abs_wedge_le (x y : Vec d) (a b : Fin d) :
    |wedge x y a b| ≤ 2 * ‖x‖ * ‖y‖ := by
  have h (s t : Fin d) : |x s * y t| ≤ ‖x‖ * ‖y‖ := by
    rw [abs_mul, ← Real.norm_eq_abs, ← Real.norm_eq_abs]
    exact mul_le_mul (PiLp.norm_apply_le x s) (PiLp.norm_apply_le y t)
      (norm_nonneg _) (norm_nonneg _)
  rw [mul_assoc, two_mul]
  exact (abs_sub _ _).trans (add_le_add (h a b) (h b a))

/-- Bound a removed entry using total mass, edge length and the kinetic energy
before this merge. Zero masses elsewhere are allowed, so this applies twice. -/
theorem internal_sq_le (hm : ∀ t, 0 ≤ m t) (hij : i ≠ j) (hp : 0 < m i + m j)
    (z : State n d) (a b : Fin d) :
    (internal m z i j a b) ^ 2 ≤
      8 * (∑ t, m t) * ‖z.1 i - z.1 j‖ ^ 2 * kinetic m z.2 := by
  have hμ : 0 ≤ reduced m i j := div_nonneg (mul_nonneg (hm i) (hm j)) hp.le
  have hM : reduced m i j ≤ ∑ t, m t := by
    refine le_trans (b := m i) ((div_le_iff₀ hp).mpr ?_)
      (single_le_sum (fun t _ => hm t) (mem_univ i))
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (hm i)) (hm i)
  have h : |internal m z i j a b| ≤
      reduced m i j * (2 * ‖z.1 i - z.1 j‖ * ‖z.2 i - z.2 j‖) := by
    rw [internal, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hμ]
    exact mul_le_mul_of_nonneg_left (abs_wedge_le _ _ _ _) hμ
  have hK := kinetic_nonneg hm z.2
  calc
    _ ≤ (reduced m i j * (2 * ‖z.1 i - z.1 j‖ * ‖z.2 i - z.2 j‖)) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = 8 * reduced m i j * ‖z.1 i - z.1 j‖ ^ 2 * relative m z.2 i j := by
      unfold relative
      ring
    _ ≤ 8 * reduced m i j * ‖z.1 i - z.1 j‖ ^ 2 * kinetic m z.2 :=
      mul_le_mul_of_nonneg_left (relative_le_kinetic hm hij hp.ne' _) (by positivity)
    _ ≤ _ := by gcongr

private theorem pair_cross (a b : ℝ) (hp : a + b ≠ 0) (x y u v c : ℝ) :
    a * ((x-c) * u) + b * ((y-c) * v) =
    (a+b) * (((a+b)⁻¹ * (a*x + b*y) - c) * ((a+b)⁻¹ * (a*u + b*v))) +
    a*b/(a+b) * ((x-y) * (u-v)) := by
  field_simp
  ring

/-- The centre in `angular` is unchanged and the removed wedge uses the original pair. -/
theorem angular_merge (hij : i ≠ j) (hp : m i + m j ≠ 0) (z : State n d) :
    angular m z = angular (masses m i j) (state m z i j) + internal m z i j := by
  ext a b
  simp only [angular, Matrix.add_apply, state, center_points hij hp]
  apply sum_pair hij
  · intro t ht ht'
    simp [masses, points, ht, ht']
  · simp only [internal, Matrix.smul_apply, reduced, smul_eq_mul, wedge, masses, points,
      ite_true, ite_eq_right hij.symm, zero_mul, add_zero, bary, PiLp.sub_apply,
      PiLp.smul_apply, PiLp.add_apply]
    linear_combination
      pair_cross (m i) (m j) hp (z.1 i a) (z.1 j a) (z.2 i b) (z.2 j b) (center m z.1 a)
      - pair_cross (m i) (m j) hp (z.1 i b) (z.1 j b) (z.2 i a) (z.2 j a) (center m z.1 b)

/-- A sum of weighted wedges factors through two copies of the index set. -/
theorem rank_wedge_sum (s : Finset (Fin n)) (m : Fin n → ℝ) (x y : Points n d) :
    Matrix.rank (fun a b : Fin d => ∑ t ∈ s, m t * (x t a * y t b - x t b * y t a)) ≤
      2 * s.card := by
  let A : Matrix (Fin d) (↥s ⊕ ↥s) ℝ :=
    fun a => Sum.elim (fun t => m t * x t a) (fun t => -m t * y t a)
  let B : Matrix (↥s ⊕ ↥s) (Fin d) ℝ :=
    Sum.elim (fun t b => y t b) (fun t b => x t b)
  have he : (fun a b : Fin d => ∑ t ∈ s, m t * (x t a * y t b - x t b * y t a)) =
      A * B := by
    funext a b
    rw [Matrix.mul_apply, Fintype.sum_sum_type, ← sum_add_distrib, ← sum_coe_sort s]
    refine sum_congr rfl fun t _ => ?_
    simp only [A, B, Sum.elim_inl, Sum.elim_inr]
    ring
  rw [he]
  exact (Matrix.rank_mul_le_left A B).trans (A.rank_le_card_width.trans (by
    simp [two_mul]))

theorem centered_sum (hm : ∑ t, m t ≠ 0) (q : Points n d) :
    ∑ t, m t • (q t - center m q) = 0 := by
  simp only [smul_sub, sum_sub_distrib, ← sum_smul, center, smul_inv_smul₀ hm, sub_self]

/-- Centring the positions makes an arbitrary velocity shift harmless. -/
theorem angular_shift (hm : ∑ t, m t ≠ 0) (z : State n d) (v : Vec d) (a b : Fin d) :
    angular m z a b = ∑ t, m t *
      ((z.1 t - center m z.1) a * (z.2 t - v) b -
       (z.1 t - center m z.1) b * (z.2 t - v) a) := by
  have hz (c : Fin d) : ∑ t, m t * (z.1 t - center m z.1) c = 0 := by
    let P : Vec d →ₗ[ℝ] ℝ := PiLp.projₗ 2 (fun _ : Fin d => ℝ) c
    have h := congrArg P (centered_sum hm z.1)
    rw [map_sum, map_zero] at h
    exact h
  unfold angular
  rw [← sub_zero (∑ t, _), ← zero_mul (v b), ← hz a, sum_mul,
    ← add_zero (_ - _), ← zero_mul (v a), ← hz b, sum_mul,
    ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun t _ => ?_
  simp only [PiLp.sub_apply]
  ring

/-- The angular matrix supported on `s` has rank at most `2 * (s.card - 1)`.
Only the total mass needs to be nonzero. -/
theorem angular_rank_support (hm : ∑ t, m t ≠ 0) (z : State n d)
    (s : Finset (Fin n)) (hs : ∀ t, t ∉ s → m t = 0) :
    (angular m z).rank ≤ 2 * (s.card - 1) := by
  obtain ⟨p, hp⟩ : s.Nonempty := by
    by_contra h
    exact hm (sum_eq_zero fun t _ => hs t fun ht => h ⟨t, ht⟩)
  let x := fun t => z.1 t - center m z.1
  let y := fun t => z.2 t - z.2 p
  have he : angular m z = (fun a b : Fin d =>
      ∑ t ∈ s.erase p, m t * (x t a * y t b - x t b * y t a)) := by
    funext a b
    rw [angular_shift hm z (z.2 p)]
    symm
    apply sum_subset (subset_univ _)
    intro t _ ht
    by_cases h : t = p
    · simp [h, y]
    · simp [hs t (by simpa [h] using ht)]
  rw [he, ← card_erase_of_mem hp]
  exact rank_wedge_sum _ m x y


/-- Moving to a positive-mass barycentre travels at most the pair distance. -/
theorem bary_dist_left {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x y : Vec d) :
    ‖bary a b x y - x‖ ≤ ‖x - y‖ := by
  have hp := add_pos ha hb
  have he : (a+b) • (bary a b x y - x) = b • (y-x) := by
    rw [smul_sub, bary, smul_inv_smul₀ hp.ne', add_smul, smul_sub]
    abel
  apply le_of_mul_le_mul_left _ hp
  calc
    _ = ‖(a+b) • (bary a b x y - x)‖ := by rw [norm_smul, Real.norm_of_nonneg hp.le]
    _ = b * ‖x-y‖ := by rw [he, norm_smul, Real.norm_of_nonneg hb.le, norm_sub_rev]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left ha.le) (norm_nonneg _)

theorem points_rep_dist (hm : ∀ t, 0 < m t) (q : Points n d) (i j k : Fin n) :
    ‖points m q i j (rep i j k) - q k‖ ≤ ‖q i - q j‖ := by
  rw [points_rep]
  split
  · rename_i h
    rcases h with h | h <;> subst k
    · exact bary_dist_left (hm _) (hm _) _ _
    · rw [show bary (m i) (m j) (q i) (q j) = bary (m j) (m i) (q j) (q i) by
        simp only [bary, add_comm], norm_sub_rev (q i)]
      exact bary_dist_left (hm _) (hm _) _ _
  · simp

/-- The adjusted second edge has length at most the sum of the original lengths. -/
theorem second_dist_le (hm : ∀ t, 0 < m t) (hkl : k ≠ l)
    (h₁ : (k,l) ≠ (i,j)) (h₂ : (k,l) ≠ (j,i)) (q : Points n d) :
    ‖points m q i j (rep i j k) - points m q i j (rep i j l)‖ ≤
      ‖q i - q j‖ + ‖q k - q l‖ := by
  have hne := rep_ne hkl h₁ h₂
  by_cases hk : k = i ∨ k = j
  · have hl : ¬ (l = i ∨ l = j) := by unfold rep at hne; grind
    rw [points_rep i j m q l, ite_eq_right hl]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (q k) _).trans
      (add_le_add_left (points_rep_dist hm q i j k) _)
  · rw [points_rep i j m q k, ite_eq_right hk, norm_sub_rev, norm_sub_rev (q k)]
    exact (norm_sub_le_norm_sub_add_norm_sub _ (q l) _).trans
      (add_le_add_left (points_rep_dist hm q i j l) _)

section Two

variable (hm : ∀ t, 0 < m t) (hij : i ≠ j) (hkl : k ≠ l)
  (h₁ : (k,l) ≠ (i,j)) (h₂ : (k,l) ≠ (j,i))

include hm hij hkl h₁ h₂

/-- Both edges use the initial labels. The second wedge uses the updated masses,
positions and velocities at the representatives of its endpoints. -/
theorem angular_sub_two (z : State n d) :
    angular m z - internal m z i j -
      internal (masses m i j) (state m z i j) (rep i j k) (rep i j l) =
    angular (masses (masses m i j) (rep i j k) (rep i j l))
      (state (masses m i j) (state m z i j) (rep i j k) (rep i j l)) := by
  have hp (t : Fin n) := masses_pos hm (rep_ne_retired hij t) i
  rw [angular_merge hij (add_pos (hm i) (hm j)).ne' z, add_sub_cancel_right,
      angular_merge (rep_ne hkl h₁ h₂) (add_pos (hp k) (hp l)).ne', add_sub_cancel_right]

/-- Residual rank bound for two distinct unoriented edges, including adjacent ones. -/
theorem angular_sub_two_rank (z : State n d) :
    (angular m z - internal m z i j -
      internal (masses m i j) (state m z i j) (rep i j k) (rep i j l)).rank ≤
      2 * (n - 3) := by
  rw [angular_sub_two hm hij hkl h₁ h₂]
  have hne := rep_ne hkl h₁ h₂
  have hmass : ∑ t, masses (masses m i j) (rep i j k) (rep i j l) t ≠ 0 := by
    rw [sum_masses hne, sum_masses hij]
    exact (sum_pos (fun t _ => hm t) ⟨i, mem_univ _⟩).ne'
  let s := (univ.erase j).erase (rep i j l)
  have hcard : s.card - 1 = n - 3 := by
    have hl : rep i j l ∈ univ.erase j := by simp [rep_ne_retired hij l]
    unfold s
    rw [card_erase_of_mem hl, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_fin]
    omega
  rw [← hcard]
  apply angular_rank_support hmass
  intro t ht
  by_cases ht' : t = rep i j l
  · simp [masses, ht', hne.symm]
  · have htj : t = j := by simpa [s, ht'] using ht
    simp [masses, htj, (rep_ne_retired hij k).symm, hij.symm]

/-- Energy after the two merges, with the two internal energies separated. -/
theorem kinetic_two (v : Points n d) :
    kinetic m v =
      kinetic (masses (masses m i j) (rep i j k) (rep i j l))
        (points (masses m i j) (points m v i j) (rep i j k) (rep i j l)) +
      relative (masses m i j) (points m v i j) (rep i j k) (rep i j l) +
      relative m v i j := by
  have hp (t : Fin n) := masses_pos hm (rep_ne_retired hij t) i
  rw [kinetic_merge hij (add_pos (hm i) (hm j)).ne' v,
    kinetic_merge (rep_ne hkl h₁ h₂) (add_pos (hp k) (hp l)).ne']

/-- Entrywise low-rank approximation with a common mass constant. The two
kinetic factors are taken before the first and second merges, respectively. -/
theorem angular_low_rank_approx (z : State n d) :
    ∃ A : Matrix (Fin d) (Fin d) ℝ, A.rank ≤ 2 * (n - 3) ∧
      ∀ a b, (angular m z a b - A a b) ^ 2 ≤ 16 * (∑ t, m t) *
        (‖z.1 i - z.1 j‖ ^ 2 * kinetic m z.2 +
         (‖z.1 i - z.1 j‖ + ‖z.1 k - z.1 l‖) ^ 2 *
           kinetic (masses m i j) (points m z.2 i j)) := by
  refine ⟨_, angular_sub_two_rank hm hij hkl h₁ h₂ z, ?_⟩
  intro a b
  have hm₀ (t) := (hm t).le
  have hp (t : Fin n) := masses_pos hm (rep_ne_retired hij t) i
  have hx := internal_sq_le hm₀ hij (add_pos (hm i) (hm j)) z a b
  have hy := internal_sq_le (masses_nonneg hm₀ i j) (rep_ne hkl h₁ h₂)
    (add_pos (hp k) (hp l)) (state m z i j) a b
  rw [sum_masses hij] at hy
  have hM : 0 ≤ ∑ t, m t := sum_nonneg fun t _ => hm₀ t
  have hK := kinetic_nonneg (masses_nonneg hm₀ i j) (points m z.2 i j)
  have hy' : (internal (masses m i j) (state m z i j) (rep i j k) (rep i j l) a b)^2 ≤
      8 * (∑ t, m t) * (‖z.1 i - z.1 j‖ + ‖z.1 k - z.1 l‖)^2 *
        kinetic (masses m i j) (points m z.2 i j) := by
    refine hy.trans ?_
    dsimp only [state]
    gcongr
    exact second_dist_le hm hkl h₁ h₂ z.1
  have hs := sq_nonneg (internal m z i j a b -
    internal (masses m i j) (state m z i j) (rep i j k) (rep i j l) a b)
  simp only [Matrix.sub_apply]
  linear_combination 2 * hx + 2 * hy' + hs

end Two
end Merge
end RankThreshold

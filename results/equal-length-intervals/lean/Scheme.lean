import Value

/-! Random gaps in time and in weight, and the approximation of the best ratio. -/

open Filter Topology
namespace IntervalScheduling
noncomputable section
open Classical

/-- Blocks of `q-1` slots between omitted slots, and bands of `L` octaves whose lowest `2a`
octaves are omitted. Weights in a band are rounded down to multiples of `g`. -/
def scale2 (q L o : ℕ) (z : ℤ) : ℝ := (2:ℝ)^(z*L - o) / q

theorem next_block {q c x y : ℕ} (hc : c < q) (hy : y % q ≠ c)
    (h : (x + (q-c))/q < (y + (q-c))/q) : x + 2 ≤ y := by
  have q0 : 0 < q := by omega
  have h1 : x + (q-c) < q * ((x + (q-c))/q + 1) := Nat.lt_mul_div_succ _ q0
  have h2 : q * ((x + (q-c))/q + 1) ≤ y + (q-c) :=
    (Nat.mul_le_mul_left q h).trans (Nat.mul_div_le _ _)
  have h3 : q * ((x + (q-c))/q + 1) ≠ y + (q-c) := by
    intro e
    apply hy
    have : y + (q-c) + c = q * ((x + (q-c))/q + 1) + c := by rw [e]
    have e2 : y + q = q * ((x + (q-c))/q + 1) + c := by omega
    have := congrArg (· % q) e2
    simp only [Nat.add_mod_right, Nat.mul_add_mod] at this
    rwa [Nat.mod_eq_of_lt hc] at this
  omega

variable {r w : ℕ → ℝ}

theorem two_zpow_pos (z : ℤ) : (0:ℝ) < 2^z := zpow_pos two_pos z

/-- The sieve with phases `ρ` and `o`. -/
def sieve (r w : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i) (a ρ o : ℕ) (ha : 1 ≤ a) :
    Sieve r w (2^a) (2^a * 2^(2*a*2^a)) :=
  have q0 : 0 < 2^a := Nat.two_pow_pos a
  have qR : (0:ℝ) < ((2^a : ℕ) : ℝ) := by exact_mod_cast q0
  have L0 : (0:ℤ) < ((2*a*2^a : ℕ) : ℤ) := by
    have : 0 < 2*a*2^a := by positivity
    exact_mod_cast this
  have hc : ρ % 2^a < 2^a := Nat.mod_lt _ q0
  have split : ∀ i, (Int.log 2 (w i) + o) / ((2*a*2^a : ℕ) : ℤ) * ((2*a*2^a : ℕ) : ℤ) - o +
      (Int.log 2 (w i) + o) % ((2*a*2^a : ℕ) : ℤ) = Int.log 2 (w i) := fun i => by
    have := Int.ediv_mul_add_emod (Int.log 2 (w i) + o) ((2*a*2^a : ℕ) : ℤ)
    omega
  have up : ∀ i, 0 < w i → w i < (2:ℝ)^((Int.log 2 (w i) + o) / ((2*a*2^a : ℕ) : ℤ) *
      ((2*a*2^a : ℕ) : ℤ) - o + ((2*a*2^a : ℕ) : ℤ)) := fun i hi => by
    have h1 := Int.lt_zpow_succ_log_self (b := 2) one_lt_two (w i)
    refine h1.trans_le (zpow_le_zpow_right₀ one_le_two ?_)
    have := Int.emod_lt_of_pos (Int.log 2 (w i) + o) L0
    have := split i
    omega
  { K := fun i => 0 < w i ∧ slot r i % 2^a ≠ ρ % 2^a ∧
      ((2*a : ℕ) : ℤ) ≤ (Int.log 2 (w i) + o) % ((2*a*2^a : ℕ) : ℤ)
    β := fun i => (slot r i + (2^a - ρ % 2^a)) / 2^a
    b := fun i => (Int.log 2 (w i) + o) / ((2*a*2^a : ℕ) : ℤ)
    m := fun i => ⌊w i / scale2 (2^a) (2*a*2^a) o ((Int.log 2 (w i) + o) / ((2*a*2^a : ℕ) : ℤ))⌋₊
    g := scale2 (2^a) (2*a*2^a) o
    q_pos := q0
    block_mono := fun i j h => Nat.div_le_div_right (Nat.add_le_add_right (slot_mono h) _)
    block_apart := fun i j _ hj h => by
      have := next_block hc hj.2.1 h
      by_contra! hcon
      have := slot_le_succ (hr i) hcon
      omega
    block_few := fun J hJ hb _ => by
      rcases J.eq_empty_or_nonempty with rfl | ⟨i0, hi0⟩
      · simp
      have key : J.card ≤ (Finset.Ico (2^a * ((slot r i0 + (2^a - ρ % 2^a)) / 2^a))
          (2^a * ((slot r i0 + (2^a - ρ % 2^a)) / 2^a) + 2^a)).card := by
        refine Finset.card_le_card_of_injOn (fun i => slot r i + (2^a - ρ % 2^a))
          (fun i hi => ?_) fun i hi j hj hij => ?_
        · have h1 := Nat.lt_mul_div_succ (slot r i + (2^a - ρ % 2^a)) q0
          have h2 := Nat.mul_div_le (slot r i + (2^a - ρ % 2^a)) (2^a)
          have e : (slot r i + (2^a - ρ % 2^a)) / 2^a = (slot r i0 + (2^a - ρ % 2^a)) / 2^a :=
            hb i hi i0 hi0
          rw [e] at h1 h2
          rw [Nat.mul_add, Nat.mul_one] at h1
          exact Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨h2, h1⟩)
        · have e : slot r i = slot r j := Nat.add_right_cancel hij
          rcases lt_trichotomy i j with c | c | c
          · have := slot_lt (hr i) (hJ i hi j hj c); omega
          · exact c
          · have := slot_lt (hr j) (hJ j hj i hi c); omega
      simpa using key
    m_low := fun i hi => by
      have g0 : 0 < scale2 (2^a) (2*a*2^a) o ((Int.log 2 (w i) + o) / ((2*a*2^a : ℕ) : ℤ)) :=
        div_pos (two_zpow_pos _) qR
      refine Nat.le_floor ?_
      rw [le_div_iff₀ g0]
      have h1 := Int.zpow_log_le_self (b := 2) one_lt_two hi.1
      refine le_trans ?_ h1
      have h2 : (2:ℝ)^((Int.log 2 (w i) + o) / ((2*a*2^a : ℕ) : ℤ) * ((2*a*2^a : ℕ) : ℤ) - o +
          ((2*a : ℕ) : ℤ)) ≤ ((2:ℕ):ℝ)^(Int.log 2 (w i)) := by
        rw [Nat.cast_two]
        refine zpow_le_zpow_right₀ one_le_two ?_
        have := split i
        have := hi.2.2
        omega
      refine le_trans (le_of_eq ?_) h2
      rw [zpow_add₀ two_ne_zero, zpow_natCast, show 2*a = a+a by ring, pow_add]
      unfold scale2
      push_cast
      have : ((2:ℝ)^a) ≠ 0 := by positivity
      field_simp
    m_high := fun i hi => by
      have g0 : 0 < scale2 (2^a) (2*a*2^a) o ((Int.log 2 (w i) + o) / ((2*a*2^a : ℕ) : ℤ)) :=
        div_pos (two_zpow_pos _) qR
      refine Nat.floor_le_of_le ?_
      rw [div_le_iff₀ g0]
      refine (up i hi.1).le.trans (le_of_eq ?_)
      rw [zpow_add₀ two_ne_zero, zpow_natCast]
      unfold scale2
      rw [show ((2^a * 2^(2*a*2^a) : ℕ):ℝ) = ((2^a : ℕ):ℝ) * (2:ℝ)^(2*a*2^a) by push_cast; ring]
      field_simp
    g_pos := fun z => div_pos (two_zpow_pos _) qR
    w_low := fun i hi => by
      have g0 : 0 < scale2 (2^a) (2*a*2^a) o ((Int.log 2 (w i) + o) / ((2*a*2^a : ℕ) : ℤ)) :=
        div_pos (two_zpow_pos _) qR
      exact (le_div_iff₀ g0).1 (Nat.floor_le (div_nonneg hi.1.le g0.le))
    w_high := fun i hi => by
      have g0 : 0 < scale2 (2^a) (2*a*2^a) o ((Int.log 2 (w i) + o) / ((2*a*2^a : ℕ) : ℤ)) :=
        div_pos (two_zpow_pos _) qR
      exact ((div_lt_iff₀ g0).1 (Nat.lt_floor_add_one _)).le
    w_band := fun i j hi _ h => by
      refine (up i hi.1).le.trans ?_
      unfold scale2
      rw [mul_div_cancel₀ _ qR.ne']
      refine zpow_le_zpow_right₀ one_le_two ?_
      have : (Int.log 2 (w i) + o) / ((2*a*2^a : ℕ) : ℤ) * ((2*a*2^a : ℕ) : ℤ) +
          ((2*a*2^a : ℕ) : ℤ) ≤ (Int.log 2 (w j) + o) / ((2*a*2^a : ℕ) : ℤ) *
            ((2*a*2^a : ℕ) : ℤ) := by
        have := mul_le_mul_of_nonneg_right (Int.add_one_le_iff.2 h) L0.le
        linarith
      omega }

section congr
variable {r' w' : ℕ → ℝ} {m m' : ℕ → ℕ} {n q B : ℕ}

theorem dead_congr (h : ∀ k < n, r k = r' k) {t t' : ℝ} (ht : t = t') {v : List ℕ}
    (hv : ∀ j ∈ v, j < n) : dead r t v = dead r' t' v := by
  subst ht
  refine List.filter_congr fun j hj => ?_
  rw [h j (hv j hj)]

theorem word_congr (h : ∀ k < n, r k = r' k ∧ m k = m' k) : ∀ {v : List ℕ},
    (∀ j ∈ v, j < n) → word r m v = word r' m' v
  | [], _ => rfl
  | i :: v, hv => by
    have hi := h i (hv i List.mem_cons_self)
    have hv' : ∀ j ∈ v, j < n := fun j hj => hv j (List.mem_cons_of_mem _ hj)
    rw [word, word, word_congr h hv', hi.2, dead_congr (fun k hk => (h k hk).1) hi.1 hv']

theorem run_congr {S : Sieve r w q B} {S' : Sieve r' w' q B} : ∀ {n : ℕ},
    (∀ k < n, r k = r' k ∧ (S.K k ↔ S'.K k) ∧ S.β k = S'.β k ∧ S.b k = S'.b k ∧ S.m k = S'.m k) →
    S.run n = S'.run n
  | 0, _ => rfl
  | n+1, h => by
    have ih := run_congr (S := S) (S' := S') (n := n) fun k hk => h k (by omega)
    have mem : ∀ k, ∀ j ∈ S'.run k, j < k := by
      intro k
      induction k with
      | zero => simp [Sieve.run]
      | succ k ihk =>
        intro j hj
        rcases S'.run_cases k with c | ⟨-, c⟩ | ⟨-, -, c⟩ <;> rw [c] at hj
        · have := ihk j hj; omega
        · rcases List.mem_cons.1 hj with rfl | hj
          · omega
          · have := ihk j hj; omega
        · rw [List.mem_singleton] at hj; omega
    have hv := mem n
    obtain ⟨h1, h2, h3, h4, h5⟩ := h n (by omega)
    have f : S.Fresh n (S'.run n) ↔ S'.Fresh n (S'.run n) := by
      unfold Sieve.Fresh
      refine forall_congr' fun j => forall_congr' fun hj => ?_
      obtain ⟨-, -, k3, k4, -⟩ := h j (by have := hv j hj; omega)
      rw [k3, k4, h3, h4]
    have p : S.Pass n (S'.run n) ↔ S'.Pass n (S'.run n) := by
      unfold Sieve.Pass best
      have rm : ∀ k < n, r k = r' k ∧ S.m k = S'.m k := fun k hk =>
        ⟨(h k (by omega)).1, (h k (by omega)).2.2.2.2⟩
      rw [word_congr rm hv, dead_congr (fun k hk => (rm k hk).1) h1 hv,
        word_congr rm fun j hj => hv j (dead_sub.1 hj).1, h5]
      refine and_congr_left fun _ => forall_congr' fun j => forall_congr' fun hj => ?_
      rw [(h j (by have := hv j hj; omega)).2.2.2.1, h4]
    rw [Sieve.run, Sieve.run, ih]
    simp only [h2, f, p]

theorem run_mem (S : Sieve r w q B) : ∀ k, ∀ j ∈ S.run k, j < k
  | 0, j, h => by simp [Sieve.run] at h
  | k+1, j, hj => by
    rcases S.run_cases k with c | ⟨-, c⟩ | ⟨-, -, c⟩ <;> rw [c] at hj
    · have := run_mem S k j hj; omega
    · rcases List.mem_cons.1 hj with rfl | hj
      · omega
      · have := run_mem S k j hj; omega
    · rw [List.mem_singleton] at hj; omega

theorem mass_congr' {S : Sieve r w q B} {S' : Sieve r' w' q B} {H : Word → ℕ → ℝ} {s : ℝ} :
    ∀ {n : ℕ}, (∀ k < n, r k = r' k ∧ (S.K k ↔ S'.K k) ∧ S.β k = S'.β k ∧ S.b k = S'.b k ∧
      S.m k = S'.m k) → ∀ i < n, S.mass H s n i = S'.mass H s n i
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n+1, h, i, hi => by
    rw [Sieve.mass, Sieve.mass, run_congr h, word_congr (n := n+1)
      (fun k hk => ⟨(h k hk).1, (h k hk).2.2.2.2⟩) (run_mem S' (n+1)), (h i hi).1,
      (h n (by omega)).1]
    split_ifs with h1 h2
    · rfl
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with c | rfl
      · exact mass_congr' (fun k hk => h k (by omega)) i c
      · linarith
    · rfl

end congr

/-- Number of phases `ρ` that keep a slot. -/
theorem count_slots (q x : ℕ) :
    ((q:ℝ) - 1) ≤ ∑ ρ ∈ Finset.range q, if x % q ≠ ρ % q then (1:ℝ) else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range q)
    (fun ρ => x % q ≠ ρ % q)
  have h1 : ((Finset.range q).filter fun ρ => ¬ x % q ≠ ρ % q).card ≤ 1 := by
    refine Finset.card_le_one.2 fun i hi j hj => ?_
    simp only [Finset.mem_filter, Finset.mem_range, not_not] at hi hj
    rw [← Nat.mod_eq_of_lt hi.1, ← Nat.mod_eq_of_lt hj.1, ← hi.2, ← hj.2]
  rw [Finset.card_range] at h
  have : (q:ℝ) ≤ ((Finset.range q).filter fun ρ => x % q ≠ ρ % q).card + 1 := by
    exact_mod_cast (by omega : q ≤ ((Finset.range q).filter fun ρ => x % q ≠ ρ % q).card + 1)
  linarith

/-- Number of phases `o` that keep an octave. -/
theorem count_octaves (L d : ℕ) (e : ℤ) :
    ((L:ℝ) - d) ≤ ∑ o ∈ Finset.range L, if (d:ℤ) ≤ (e + o) % (L:ℤ) then (1:ℝ) else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h := Finset.card_filter_add_card_filter_not (s := Finset.range L)
    (fun o : ℕ => (d:ℤ) ≤ (e + o) % (L:ℤ))
  have h1 : ((Finset.range L).filter fun o : ℕ => ¬ (d:ℤ) ≤ (e + o) % (L:ℤ)).card ≤ d := by
    refine le_trans (Finset.card_le_card_of_injOn (t := Finset.range d)
      (fun o => ((e + o) % (L:ℤ)).toNat) (fun o ho => ?_) fun i hi j hj hij => ?_)
        (Finset.card_range d).le
    · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, not_le] at ho
      have := Int.emod_nonneg (e + o) (by omega : (L:ℤ) ≠ 0)
      simp only [Finset.coe_range, Set.mem_Iio]; omega
    · simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq, not_le] at hi hj
      have L0 : (L:ℤ) ≠ 0 := by omega
      have h1 := Int.emod_nonneg (e + i) L0
      have h2 := Int.emod_nonneg (e + j) L0
      have hij : ((e + i) % (L:ℤ)).toNat = ((e + j) % (L:ℤ)).toNat := hij
      have e1 : (e + i) % (L:ℤ) = (e + j) % (L:ℤ) := by omega
      have e2 : ((L:ℤ)) ∣ (e + i) - (e + j) :=
        Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.1 e1)
      have : (i:ℤ) - j = 0 := Int.eq_zero_of_abs_lt_dvd (by simpa using e2) (by
        rw [abs_lt]; constructor <;> omega)
      omega
  rw [Finset.card_range] at h
  have : (L:ℝ) ≤ ((Finset.range L).filter fun o : ℕ => (d:ℤ) ≤ (e + o) % (L:ℤ)).card + d := by
    exact_mod_cast (by omega :
      L ≤ ((Finset.range L).filter fun o : ℕ => (d:ℤ) ≤ (e + o) % (L:ℤ)).card + d)
  linarith

/-- Largest weight and largest length in program `a`. -/
def maxWeight (a : ℕ) : ℕ := 2^a * 2^(2*a*2^a)
def maxLength (a : ℕ) : ℕ := 1 + (2^a)^2 * (2*a*2^a + 2*a)

theorem Solvable.one_le {B N : ℕ} {s : ℝ} (hB : 1 ≤ B) (hN : 1 ≤ N) (h : Solvable B N s) :
    1 ≤ s := by
  obtain ⟨H, h0, h⟩ := h
  obtain ⟨-, -, h1, h2⟩ := h (0,1) [] ⟨trivial, le_rfl, le_rfl, le_rfl, hB⟩ (by simpa using hN)
  simp [opt, wt] at h1 h2
  linarith

/-- The table of the averaged algorithm. -/
def average (a : ℕ) (H : Word → ℕ → ℝ) (s : ℝ) (ha : 1 ≤ a) (r w : ℕ → ℝ) (n i : ℕ) : ℝ :=
  if hr : ∀ i, 0 ≤ r i then
    (∑ ρ ∈ Finset.range (2^a), ∑ o ∈ Finset.range (2*a*2^a),
      (sieve r w hr a ρ o ha).mass H s n i) / ((2^a : ℕ) * (2*a*2^a : ℕ))
  else 0

theorem mass_short {a ρ o n : ℕ} (ha : 1 ≤ a) (O : Ordered r n) :
    ((sieve r w O.nonneg a ρ o ha).run n).length ≤ maxLength a := by
  refine (sieve r w O.nonneg a ρ o ha).run_short O (E := 2*a*2^a + 2*a) (le_of_eq ?_)
  rw [pow_add, pow_mul 2 2 a]
  have : (2^2)^a = 2^a * 2^a := by rw [← mul_pow]; norm_num
  rw [this]; ring

theorem average_table {a : ℕ} {H : Word → ℕ → ℝ} {s : ℝ} (ha : 1 ≤ a) (hs : 0 < s)
    (hH : Solves (maxWeight a) (maxLength a) s H) :
    Table fun h i => average a H s ha (release h) (weight h) h.length i := by
  have L0 : (0:ℝ) < ((2^a : ℕ):ℝ) * ((2*a*2^a : ℕ):ℝ) := by
    have h1 : 0 < 2^a := Nat.two_pow_pos a
    have h2 : 0 < 2*a*2^a := by positivity
    exact mul_pos (by exact_mod_cast h1) (by exact_mod_cast h2)
  refine ⟨fun h i => ?_, fun h j Hj i hi => ?_, fun h j Hj => ?_⟩
  · unfold average; split_ifs with hr
    · exact div_nonneg (Finset.sum_nonneg fun ρ _ => Finset.sum_nonneg fun o _ =>
        (sieve _ _ hr a ρ o ha).mass_nonneg hH hs _ _) L0.le
    · exact le_rfl
  · have O := Hj.ordered
    have O' := Hj.init.ordered
    rw [List.length_append, List.length_singleton] at O ⊢
    unfold average
    rw [dite_eq_left O.nonneg, dite_eq_left O'.nonneg]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun ρ _ => Finset.sum_le_sum fun o _ => ?_)
      L0.le
    refine ((sieve _ _ O.nonneg a ρ o ha).mass_anti hH hs O hi (mass_short ha O)).trans_eq ?_
    refine mass_congr' (fun k hk => ?_) i hi
    have e1 := release_append (j := j) hk
    have e2 := weight_append (j := j) hk
    simp only [sieve, slot, e1, e2, and_self]
  · have O := Hj.ordered
    rw [List.length_append, List.length_singleton] at O ⊢
    unfold average
    simp only [dite_eq_left O.nonneg]
    have key : ∀ ρ o, (∑ i ∈ (Finset.range h.length).filter (fun i => j.release < release h i + 1),
        (sieve (release (h ++ [j])) (weight (h ++ [j])) O.nonneg a ρ o ha).mass H s
          (h.length+1) i) +
        (sieve (release (h ++ [j])) (weight (h ++ [j])) O.nonneg a ρ o ha).mass H s
          (h.length+1) h.length ≤ 1 := by
      intro ρ o
      have := (sieve (release (h ++ [j])) (weight (h ++ [j])) O.nonneg a ρ o ha).mass_cap hH hs O
        (mass_short ha O)
      rw [release_last] at this
      refine le_trans (le_of_eq ?_) this
      rw [Finset.range_add_one, Finset.filter_insert, release_last, ite_eq_left (by linarith),
        Finset.sum_insert (by simp), add_comm]
      congr 1
      refine Finset.sum_congr (Finset.filter_congr fun i hi => ?_) fun _ _ => rfl
      rw [release_append (Finset.mem_range.1 hi)]
    rw [← Finset.sum_div, ← add_div, div_le_one L0, Finset.sum_comm, ← Finset.sum_add_distrib]
    calc _ ≤ ∑ _ρ ∈ Finset.range (2^a), ∑ _o ∈ Finset.range (2*a*2^a), (1:ℝ) := by
          refine Finset.sum_le_sum fun ρ _ => ?_
          rw [Finset.sum_comm, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun o _ => key ρ o
      _ = _ := by simp

/-- A solution of program `a` gives an algorithm. -/
theorem Solvable.competitive {a : ℕ} (ha : 1 ≤ a) {s : ℝ}
    (h : Solvable (maxWeight a) (maxLength a) s) :
    Competitive Input (s * ((1 + 1/(2:ℝ)^a)/(1 - 1/(2:ℝ)^a))^2) := by
  have s1 := h.one_le (Nat.mul_pos (Nat.two_pow_pos a) (Nat.two_pow_pos _))
    (by unfold maxLength; omega)
  have hs : 0 < s := by linarith
  obtain ⟨H, hH⟩ := h
  refine competitive_of_table (average_table ha hs hH) (by positivity) fun h Hj I hI => ?_
  have O := Hj.ordered
  have hw := Hj.weight_nonneg
  have q2 : (2:ℝ) ≤ (2:ℝ)^a := by
    calc (2:ℝ) = 2^1 := (pow_one 2).symm
      _ ≤ _ := pow_le_pow_right₀ one_le_two ha
  set q : ℝ := (2:ℝ)^a with hq
  have eq : ((2^a : ℕ):ℝ) = q := by push_cast; rfl
  have eL : ((2*a*2^a : ℕ):ℝ) = 2*a*q := by push_cast; rfl
  have a0 : (0:ℝ) < a := by exact_mod_cast ha
  let S := fun ρ o => sieve (release h) (weight h) O.nonneg a ρ o ha
  -- each phase
  have each : ∀ ρ o, ∑ i ∈ I, (if (S ρ o).K i then weight h i else 0) ≤
      (1 + 1/q)^2 * s * ∑ i ∈ Finset.range h.length, weight h i * (S ρ o).mass H s h.length i := by
    intro ρ o
    have sh : ∀ k ≤ h.length, ((S ρ o).run k).length ≤ maxLength a := fun k hk =>
      mass_short ha ⟨O.nonneg, fun i j hij hj => O.mono i j hij (by omega)⟩
    have := (S ρ o).value_of_early hH hs hw O (sh _ le_rfl)
      ((S ρ o).value hH hs hw h.length O sh) (J := I.filter (S ρ o).K)
      (fun i hi j hj => hI.2 i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1)
      fun i hi => ⟨hI.1 i (Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2⟩
    rw [eq, Finset.sum_filter] at this
    exact this
  -- the kept weight, summed over phases
  have kept : (q - 1) * (2*a*q - 2*a) * ∑ i ∈ I, weight h i ≤
      ∑ ρ ∈ Finset.range (2^a), ∑ o ∈ Finset.range (2*a*2^a),
        ∑ i ∈ I, (if (S ρ o).K i then weight h i else 0) := by
    have sw : ∑ ρ ∈ Finset.range (2^a), ∑ o ∈ Finset.range (2*a*2^a),
        ∑ i ∈ I, (if (S ρ o).K i then weight h i else 0) =
        ∑ i ∈ I, ∑ ρ ∈ Finset.range (2^a), ∑ o ∈ Finset.range (2*a*2^a),
          (if (S ρ o).K i then weight h i else 0) := by
      rw [Finset.sum_congr rfl fun ρ _ => Finset.sum_comm, Finset.sum_comm]
    rw [sw, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rcases (hw i).eq_or_lt with w0 | w0
    · rw [← w0, mul_zero]
      exact Finset.sum_nonneg fun ρ _ => Finset.sum_nonneg fun o _ => by split_ifs <;> simp
    · have c1 := count_slots (2^a) (slot (release h) i)
      have c2 := count_octaves (2*a*2^a) (2*a) (Int.log 2 (weight h i))
      rw [eq] at c1
      rw [eL] at c2
      have ec : ((2*a : ℕ):ℝ) = 2*a := by push_cast; rfl
      rw [ec] at c2
      have p2 : (0:ℝ) ≤ 2*a*q - 2*a := by nlinarith
      have := mul_le_mul c1 c2 p2 (le_trans (by linarith) c1)
      refine (mul_le_mul_of_nonneg_right this w0.le).trans_eq ?_
      rw [Finset.sum_mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun o _ => ?_
      have : (S ρ o).K i ↔ slot (release h) i % 2^a ≠ ρ % 2^a ∧
          ((2*a : ℕ) : ℤ) ≤ (Int.log 2 (weight h i) + o) % ((2*a*2^a : ℕ) : ℤ) :=
        ⟨fun c => c.2, fun c => ⟨w0, c⟩⟩
      by_cases x1 : slot (release h) i % 2^a ≠ ρ % 2^a <;>
        by_cases x2 : ((2*a : ℕ) : ℤ) ≤ (Int.log 2 (weight h i) + o) % ((2*a*2^a : ℕ) : ℤ) <;>
        simp only [this, x1, x2, and_true, and_false, ite_true, ite_false, ne_eq,
          not_false_eq_true, mul_one, mul_zero, zero_mul, one_mul]
  have sum : ∑ ρ ∈ Finset.range (2^a), ∑ o ∈ Finset.range (2*a*2^a),
      ∑ i ∈ Finset.range h.length, weight h i * (S ρ o).mass H s h.length i =
      q * (2*a*q) * ∑ i ∈ Finset.range h.length, weight h i *
        average a H s ha (release h) (weight h) h.length i := by
    rw [Finset.sum_congr rfl fun ρ _ => Finset.sum_comm, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold average
    rw [dite_eq_left O.nonneg, eq, eL]
    simp_rw [← Finset.mul_sum]
    have : q * (2*a*q) ≠ 0 := by positivity
    field_simp
    rfl
  have tot := kept.trans (Finset.sum_le_sum fun ρ _ => Finset.sum_le_sum fun o _ => each ρ o)
  simp_rw [← Finset.mul_sum] at tot
  rw [sum] at tot
  set V := ∑ i ∈ Finset.range h.length, weight h i *
        average a H s ha (release h) (weight h) h.length i
  have q1 : 0 < q - 1 := by linarith
  have e : s * ((1 + 1/q)/(1 - 1/q))^2 * V =
      ((1 + 1/q)^2 * s * (q * (2*a*q) * V)) / ((q - 1) * (2*a*q - 2*a)) := by
    have e1 : 1 - 1/q = (q-1)/q := by field_simp
    have e2 : 2*a*q - 2*a = 2*a*(q-1) := by ring
    rw [e1, e2]; field_simp
  rw [e, le_div_iff₀ (mul_pos q1 (by nlinarith))]
  linarith

/-- The optimal value of program `a`. -/
def program (a : ℕ) : ℝ := sInf {s | Solvable (maxWeight a) (maxLength a) s}

/-- Finite linear programs approximate the best ratio, with a known error. -/
theorem program_bounds {a : ℕ} (ha : 1 ≤ a) : program a ≤ ratio ∧
    ratio ≤ program a * ((1 + 1/(2:ℝ)^a)/(1 - 1/(2:ℝ)^a))^2 ∧
    ratio ≤ program a + 8*2^a/((2:ℝ)^a - 1)^2 := by
  have lowR : BddBelow {c | Competitive Input c} := ⟨_, fun _ h => lower h.distinct⟩
  have lowP : BddBelow {s | Solvable (maxWeight a) (maxLength a) s} :=
    ⟨1, fun s h => h.one_le (Nat.mul_pos (Nat.two_pow_pos a) (Nat.two_pow_pos _))
      (by unfold maxLength; omega)⟩
  have q2 : (2:ℝ) ≤ (2:ℝ)^a := by
    calc (2:ℝ) = 2^1 := (pow_one 2).symm
      _ ≤ _ := pow_le_pow_right₀ one_le_two ha
  set q : ℝ := (2:ℝ)^a
  have q1 : 0 < q - 1 := by linarith
  have h1 : program a ≤ ratio :=
    csInf_le_csInf lowP ⟨_, upper⟩ fun c h => h.distinct.solvable _ _
  have f0 : 0 < ((1 + 1/q)/(1 - 1/q))^2 := by
    have : 1 - 1/q = (q-1)/q := by field_simp
    rw [this]; positivity
  have h2 : ratio ≤ program a * ((1 + 1/q)/(1 - 1/q))^2 := by
    rw [← div_le_iff₀ f0]
    refine le_csInf ⟨_, upper.distinct.solvable _ _⟩ fun s hs => ?_
    rw [div_le_iff₀ f0]
    exact csInf_le lowR (hs.competitive ha)
  refine ⟨h1, h2, h2.trans ?_⟩
  have h3 : program a ≤ 2 := h1.trans ((csInf_le lowR upper).trans (by norm_num))
  have e : program a * ((1 + 1/q)/(1 - 1/q))^2 = program a + program a * (4*q/(q-1)^2) := by
    have : 1 - 1/q = (q-1)/q := by field_simp
    rw [this]; field_simp; ring
  rw [e]
  have : program a * (4*q/(q-1)^2) ≤ 2 * (4*q/(q-1)^2) := by gcongr
  linarith [show 2 * (4*q/(q-1)^2) = 8*q/(q-1)^2 by ring]

theorem program_tendsto : Tendsto program atTop (𝓝 ratio) := by
  have t : Tendsto (fun a : ℕ => (2:ℝ)^a) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have small : Tendsto (fun a : ℕ => ratio - 32/(2:ℝ)^a) atTop (𝓝 ratio) := by
    simpa using tendsto_const_nhds.sub (t.const_div_atTop 32)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' small tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with a ha
    have h := (program_bounds ha).2.2
    have q2 : (2:ℝ) ≤ (2:ℝ)^a := by
      calc (2:ℝ) = 2^1 := (pow_one 2).symm
        _ ≤ _ := pow_le_pow_right₀ one_le_two ha
    have : 8*2^a/((2:ℝ)^a - 1)^2 ≤ 32/(2:ℝ)^a := by
      rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
      nlinarith
    linarith
  · filter_upwards [eventually_ge_atTop 1] with a ha
    exact (program_bounds ha).1

end
end IntervalScheduling

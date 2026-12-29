import Et0l.Geometry.Families.Codes

/-!
# One choice of letters for all scales
-/

namespace Et0l.Families

/-- The radius that belongs to a size: the integer part of the hundredth root. -/
def rad (t : ℕ) : ℕ := Nat.findGreatest (fun R => R ^ 100 ≤ t) t

theorem rad_pow_le (t : ℕ) : rad t ^ 100 ≤ t :=
  Nat.findGreatest_spec (P := fun R => R ^ 100 ≤ t) (m := 0) (by omega) (by simp)

theorem le_rad {n t : ℕ} (h : n ^ 100 ≤ t) : n ≤ rad t :=
  Nat.le_findGreatest ((Nat.le_self_pow (by norm_num) n).trans h) h

theorem lt_rad_succ (t : ℕ) : t < (rad t + 1) ^ 100 := by
  by_contra h
  have := le_rad (not_lt.1 h)
  omega

/-- The index `i` with `mu (i + 1) ≤ t < mu (i + 2)`. -/
def szIdx (t : ℕ) : ℕ := Nat.findGreatest (fun i => mu (i + 1) ≤ t) t

theorem szIdx_le {t : ℕ} (ht : 11 ≤ t) : mu (szIdx t + 1) ≤ t :=
  Nat.findGreatest_spec (P := fun i => mu (i + 1) ≤ t) (m := 0) (by omega)
    (by simpa [mu, scale] using ht)

theorem lt_szIdx (t : ℕ) : t < mu (szIdx t + 2) := by
  by_contra h
  have h1 := not_lt.1 h
  have h2 : szIdx t + 1 ≤ t := by
    have : szIdx t + 2 ≤ mu (szIdx t + 2) := mu_strictMono.id_le _
    omega
  have h3 : szIdx t + 1 ≤ szIdx t :=
    Nat.le_findGreatest (P := fun i => mu (i + 1) ≤ t) h2 h1
  omega

theorem rad_six {i t : ℕ} (hi : 1 ≤ i) (ht : t < mu (i + 2)) : rad t ^ 6 + 2 ≤ mu i := by
  obtain ⟨i', rfl⟩ := Nat.exists_eq_add_of_le' hi
  have hm := mu_ge i'
  set M := mu (i' + 1) with hM
  by_contra hcon
  have h1 : M ≤ 2 * rad t ^ 6 := by omega
  have h2 : rad t ^ 100 < M ^ 9 := (rad_pow_le t).trans_lt (ht.trans_le (mu_succ2_le _ hi))
  have h3 : M ^ 9 ≤ 2 ^ 9 * rad t ^ 54 := by
    calc M ^ 9 ≤ (2 * rad t ^ 6) ^ 9 := Nat.pow_le_pow_left h1 9
      _ = _ := by rw [mul_pow, ← pow_mul]
  have h4 : 2 ≤ rad t := by
    by_contra h
    have h5 : rad t ^ 6 ≤ 1 := by
      calc rad t ^ 6 ≤ 1 ^ 6 := Nat.pow_le_pow_left (by omega) 6
        _ = 1 := by norm_num
    omega
  have h5 : 2 ^ 9 * rad t ^ 54 ≤ rad t ^ 100 := by
    calc 2 ^ 9 * rad t ^ 54 ≤ rad t ^ 9 * rad t ^ 54 :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h4 9)
      _ = rad t ^ 63 := by rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by norm_num)
  omega

theorem names_bound {a P t : ℕ} (ht : 11 ≤ t) (hat : a ≤ t) :
    (names a P (szIdx t)).card ≤ t ^ 10 + t ^ (3 * P + 3) ∧ scale (szIdx t + 1) ≤ t ^ 3 := by
  have h1 := szIdx_le ht
  have h2 : mu (szIdx t + 2) ≤ t ^ 3 :=
    (mu_succ_le (szIdx t + 1) (by omega)).trans (Nat.pow_le_pow_left h1 3)
  have h3 : mu (szIdx t + 3) ≤ t ^ 9 :=
    (mu_succ2_le (szIdx t + 1) (by omega)).trans (Nat.pow_le_pow_left h1 9)
  have h4 : scale (szIdx t + 1) ≤ t ^ 3 := by
    have : scale (szIdx t + 1) = mu (szIdx t + 2) - 1 := scale_eq _
    omega
  refine ⟨?_, h4⟩
  rw [card_names]
  refine Nat.add_le_add ?_ ?_
  · calc _ ≤ t ^ 9 * t := Nat.mul_le_mul h3 hat
      _ = _ := by ring
  · calc _ ≤ (t ^ 3) ^ P * t ^ 3 := Nat.mul_le_mul (Nat.pow_le_pow_left h4 P) h2
      _ = _ := by rw [← pow_mul, ← pow_add]

variable {G : Type} [Group G] {q : ℕ} {φ : Fin q → G} {a : ℕ} {st : Fin a → G}

theorem cval_congr_letter {ι : Type} {t : ℕ} {c c' : Fin t → ι ⊕ Fin a} {x : ι → Fin a}
    (h : ∀ r, letter x (c r) = letter x (c' r)) : cval st c x = cval st c' x := by
  unfold cval
  simp only [h]

theorem pow_aux (x e : ℕ) : ((x ^ 2) ^ 100) ^ e = x ^ (200 * e) := by
  rw [← pow_mul, ← pow_mul]
  congr 1
  ring

theorem count_bound {t N E P E₂ : ℕ} (ht : 3 ≤ t) (hr : 2 ≤ rad t) (hE : E₂ = E + 6 * P + 13)
    (h1 : N ≤ t ^ E * (t ^ 10 + t ^ (3 * P + 3)) + (t ^ 3) ^ P * (t ^ 3) ^ P) :
    N * t ^ 2 ≤ rad t ^ (200 * E₂) := by
  have hp : ∀ m, m ≤ E + 6 * P + 10 → t ^ m ≤ t ^ (E + 6 * P + 10) := fun m hm =>
    Nat.pow_le_pow_right (by omega) hm
  have h2 : N ≤ 3 * t ^ (E + 6 * P + 10) := by
    have e1 : t ^ E * t ^ 10 ≤ t ^ (E + 6 * P + 10) := by
      rw [← pow_add]; exact hp _ (by omega)
    have e2 : t ^ E * t ^ (3 * P + 3) ≤ t ^ (E + 6 * P + 10) := by
      rw [← pow_add]; exact hp _ (by omega)
    have e3 : (t ^ 3) ^ P * (t ^ 3) ^ P ≤ t ^ (E + 6 * P + 10) := by
      rw [← pow_mul, ← pow_add]; exact hp _ (by omega)
    rw [mul_add] at h1
    omega
  calc N * t ^ 2 ≤ t * t ^ (E + 6 * P + 10) * t ^ 2 :=
        Nat.mul_le_mul_right _ (h2.trans (Nat.mul_le_mul_right _ ht))
    _ = t ^ E₂ := by rw [hE]; ring
    _ ≤ ((rad t + 1) ^ 100) ^ E₂ := Nat.pow_le_pow_left (lt_rad_succ t).le _
    _ ≤ ((rad t ^ 2) ^ 100) ^ E₂ :=
        Nat.pow_le_pow_left (Nat.pow_le_pow_left (by nlinarith) _) _
    _ = _ := pow_aux _ _

/-- One choice of letters such that all long factors avoid the forbidden sets and different
words of one scale have different values. -/
theorem construct (hD : DoublingInput) (hφ : IsSymmGen φ) (hA : Allowed φ st) (P E s₀ : ℕ)
    (Fo : ℕ → Finset (G × G)) (hFo : ∀ t, s₀ ≤ t → (Fo t).card ≤ t ^ E) :
    ∃ (x : Pl → Fin a) (T₀ : ℕ),
      (∀ j k p t, T₀ ≤ t → k < scale j ^ P → p + t ≤ scale j → ∀ w ∈ Fo t,
        rad t < wlen φ (w.1 * cval st (fun r : Fin t => wcode j k (p + r)) x * w.2)) ∧
      ∀ j k k', T₀ ≤ scale j → k < scale j ^ P → k' < scale j ^ P → k ≠ k' →
        cval st (fun r : Fin (scale j) => wcode j k r) x ≠
          cval st (fun r : Fin (scale j) => wcode j k' r) x := by
  classical
  have ha := allowed_pos hA
  set E₂ := E + 6 * P + 13 with hE₂
  obtain ⟨n₀, hn₀⟩ := random_steps hD hφ hA (200 * E₂)
  clear_value E₂
  let I : ℕ → Finset ((G × G) × Nm a ⊕ ℕ × ℕ) := fun t =>
    (Fo t ×ˢ names a P (szIdx t)).disjSum
      (((Finset.range (scale (szIdx t + 1) ^ P)) ×ˢ (Finset.range (scale (szIdx t + 1) ^ P))).filter
        fun w => w.1 ≠ w.2)
  let Ev : ℕ → ((G × G) × Nm a ⊕ ℕ × ℕ) → Set (Pl → Fin a) := fun t => Sum.elim
    (fun w => {x | wlen φ (w.1.1 * cval st (fun r : Fin t => wc (szIdx t) w.2 r) x *
      (fun _ => w.1.2) (cval st (fun r : Fin 0 => r.elim0) x)) ≤ rad t})
    (fun w => {x | wlen φ (1 * cval st (fun r : Fin (scale (szIdx t + 1)) =>
      wcode (szIdx t + 1) w.1 r) x * (fun g => g⁻¹) (cval st (fun r : Fin (scale (szIdx t + 1)) =>
      wcode (szIdx t + 1) w.2 r) x)) ≤ rad t})
  set T₀ := s₀ + a + mu 2 + (n₀ + 2) ^ 100 with hT₀
  have hmu2 : 11 ≤ mu 2 := mu_ge 1
  have hT₁ : s₀ + a + mu 2 ≤ T₀ := by rw [hT₀]; exact Nat.le_add_right _ _
  have hT₂ : (n₀ + 2) ^ 100 ≤ T₀ := by rw [hT₀]; exact Nat.le_add_left _ _
  clear_value T₀
  have hrare : ∀ t, T₀ ≤ t → ∀ k ∈ I t, Rare ha (Ev t k) ((I t).card * t ^ 2) := by
    intro t ht k hk
    have ht11 : 11 ≤ t := by omega
    have hrn : n₀ + 2 ≤ rad t := le_rad (by omega)
    have hi1 := szIdx_le ht11
    have hi2 := lt_szIdx t
    have hi : 1 ≤ szIdx t := by
      by_contra h
      have h0 : szIdx t = 0 := by omega
      have hi3 : t < mu 2 := by simpa [h0] using hi2
      omega
    have h6 := rad_six hi hi2
    obtain ⟨hN1, hN2⟩ := names_bound (P := P) ht11 (by omega : a ≤ t)
    have hK : (I t).card * t ^ 2 ≤ rad t ^ (200 * E₂) := by
      refine count_bound (by omega) (by omega) hE₂ ?_
      simp only [I, Finset.card_disjSum, Finset.card_product]
      refine Nat.add_le_add (Nat.mul_le_mul (hFo t (by omega)) hN1) ?_
      refine (Finset.card_filter_le _ _).trans ?_
      rw [Finset.card_product, Finset.card_range]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hN2 P) (Nat.pow_le_pow_left hN2 P)
    have hR := hn₀ (rad t) (by omega)
    rcases k with ⟨⟨u, u'⟩, m⟩ | ⟨k, k'⟩
    · have hcard := card_lvl (start m) hi1
      have hle := le_ra (szIdx t)
      refine rare_window ha (code := fun r : Fin t => wc (szIdx t) m r) hR (single_lvl hi2 m)
        (by omega) hK u (fun r : Fin 0 => r.elim0) (fun _ _ r' => r'.elim0) (fun _ => u')
    · have hkk : k ≠ k' := by
        simp only [I, Finset.inr_mem_disjSum, Finset.mem_filter] at hk
        exact hk.2
      have hcard := card_fresh (szIdx t + 1)
      have hle := le_ra (szIdx t + 1)
      have hlt := mu_strictMono (Nat.lt_succ_self (szIdx t))
      simp only [Nat.succ_eq_add_one] at hlt
      exact rare_window ha (code := fun r : Fin (scale (szIdx t + 1)) => wcode (szIdx t + 1) k r) hR
        (single_fresh _ k) (by omega) hK 1
        (fun r : Fin (scale (szIdx t + 1)) => wcode (szIdx t + 1) k' r)
        (fun r hr r' => fresh_other hkk hr r') (fun g => g⁻¹)
  obtain ⟨x, hx⟩ := exists_avoid ha Ev I (T₀ := T₀) (by omega) hrare
  refine ⟨x, T₀, ?_, ?_⟩
  · intro j k p t ht hk hp w hw
    obtain ⟨m, hm, hm'⟩ := exists_name x ha (szIdx_le (by omega)) (lt_szIdx t) hk hp
    have h1 := hx t ht (Sum.inl (w, m)) (by
      simp only [I, Finset.inl_mem_disjSum, Finset.mem_product]
      exact ⟨hw, hm⟩)
    rw [cval_congr_letter (c' := fun r : Fin t => wc (szIdx t) m r) fun r => hm' r r.2]
    exact not_le.1 h1
  · intro j k k' ht hk hk' hkk heq
    have h1 := szIdx_le (t := scale j) (by omega)
    have h2 := lt_szIdx (scale j)
    have h3 := scale_eq j
    have h4 := mu_pos (j + 1)
    have hj : szIdx (scale j) + 1 = j := by
      have h5 := mu_strictMono.lt_iff_lt.1 (show mu (szIdx (scale j) + 1) < mu (j + 1) by omega)
      have h6 := mu_strictMono.le_iff_le.1 (show mu (j + 1) ≤ mu (szIdx (scale j) + 2) by omega)
      omega
    have h5 := hx (scale j) ht (Sum.inr (k, k')) (by
      simp only [I, Finset.inr_mem_disjSum, Finset.mem_filter, Finset.mem_product,
        Finset.mem_range, hj]
      exact ⟨⟨hk, hk'⟩, hkk⟩)
    apply h5
    change wlen φ (1 * cval st (fun r : Fin (scale (szIdx (scale j) + 1)) =>
      wcode (szIdx (scale j) + 1) k r) x * (cval st (fun r : Fin (scale (szIdx (scale j) + 1)) =>
      wcode (szIdx (scale j) + 1) k' r) x)⁻¹) ≤ rad (scale j)
    rw [hj, heq, one_mul, mul_inv_cancel, wlen_one]
    exact Nat.zero_le _

end Et0l.Families

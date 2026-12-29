import Et0l.Geometry.Families.Walk

/-!
# The estimate for random steps

For an allowed set of steps the value of a pattern with many free places lies in a given
translate of a small ball only for a small fraction of the fillings.
-/

namespace Et0l.Families

variable {G : Type} [Group G] {q : ℕ} {φ : Fin q → G} {a : ℕ} {st : Fin a → G}

open Classical in
/-- The part of a ball that two factors allow. -/
noncomputable def shifted (φ : Fin q → G) (n : ℕ) (u u' : G) : Finset G :=
  (ball φ n).image fun g => u⁻¹ * g * u'⁻¹

theorem mem_shifted (hφ : IsSymmGen φ) {n : ℕ} {u u' z : G} :
    z ∈ shifted φ n u u' ↔ wlen φ (u * z * u') ≤ n := by
  classical
  rw [shifted, Finset.mem_image]
  constructor
  · rintro ⟨g, hg, rfl⟩
    have : u * (u⁻¹ * g * u'⁻¹) * u' = g := by group
    rw [this]
    exact (mem_ball hφ).1 hg
  · intro h
    exact ⟨_, (mem_ball hφ).2 h, by group⟩

theorem card_shifted_le (n : ℕ) (u u' : G) : (shifted φ n u u').card ≤ (ball φ n).card := by
  classical
  exact Finset.card_image_le

open Classical in
/-- Different fillings of the free places have different values, so each value is rare. -/
theorem card_val_eq (hB : ∀ l l' : List (Fin a), l.length = l'.length →
      (l.map st).prod = (l'.map st).prod → l = l')
    {t : ℕ} (p : Fin t → Option (Fin a)) (g : G) :
    (Finset.univ.filter fun y => val st p y = g).card * a ^ free p ≤ a ^ t := by
  rcases (Finset.univ.filter fun y => val st p y = g).eq_empty_or_nonempty with h | ⟨y₀, h₀⟩
  · simp [h]
  have h0 : val st p y₀ = g := by simpa using h₀
  have key : ∀ y, val st p y = g → ∀ r, p r = none → y r = y₀ r := by
    intro y hy r hr
    have h1 := hB (List.ofFn (fill p y)) (List.ofFn (fill p y₀)) (by simp) (by
      rw [List.map_ofFn, List.map_ofFn]
      exact hy.trans h0.symm)
    have h2 := congrFun (List.ofFn_injective h1) r
    simpa [fill, hr] using h2
  have hsub : (Finset.univ.filter fun y => val st p y = g) ⊆
      Fintype.piFinset fun r => if p r = none then {y₀ r} else Finset.univ := by
    intro y hy
    rw [Fintype.mem_piFinset]
    intro r
    split_ifs with hr
    · exact Finset.mem_singleton.2 (key y (by simpa using hy) r hr)
    · exact Finset.mem_univ _
  have hcard : (Fintype.piFinset fun r => if p r = none then {y₀ r} else Finset.univ).card =
      a ^ (Finset.univ.filter fun r => ¬ p r = none).card := by
    rw [Fintype.card_piFinset, ← Finset.prod_const, Finset.prod_filter]
    refine Finset.prod_congr rfl fun r _ => ?_
    split_ifs with h <;> simp_all
  calc _ ≤ a ^ (Finset.univ.filter fun r => ¬ p r = none).card * a ^ free p :=
        Nat.mul_le_mul_right _ (hcard ▸ Finset.card_le_card hsub)
    _ = a ^ t := by
        rw [← pow_add, free, add_comm, Finset.card_filter_add_card_filter_not]
        simp

open Classical in
theorem steps_caseB (hφ : IsSymmGen φ) (ha : 2 ≤ a)
    (hB : ∀ l l' : List (Fin a), l.length = l'.length →
      (l.map st).prod = (l'.map st).prod → l = l') (Q : ℕ) :
    ∀ n, q + Q + 1 ≤ n → ∀ (t : ℕ) (p : Fin t → Option (Fin a)), n ^ 6 ≤ free p → ∀ u u' : G,
      (Finset.univ.filter fun y => wlen φ (u * val st p y * u') ≤ n).card * n ^ Q ≤ a ^ t := by
  intro n hn t p hp u u'
  have h1 : (Finset.univ.filter fun y => wlen φ (u * val st p y * u') ≤ n).card * a ^ free p ≤
      (ball φ n).card * a ^ t := by
    have : (Finset.univ.filter fun y => wlen φ (u * val st p y * u') ≤ n) =
        (shifted φ n u u').biUnion fun g => Finset.univ.filter fun y => val st p y = g := by
      ext y
      simp [mem_shifted hφ]
    rw [this]
    calc _ ≤ (∑ g ∈ shifted φ n u u', (Finset.univ.filter fun y => val st p y = g).card) *
          a ^ free p := Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ = ∑ g ∈ shifted φ n u u',
          (Finset.univ.filter fun y => val st p y = g).card * a ^ free p := Finset.sum_mul _ _ _
      _ ≤ ∑ g ∈ shifted φ n u u', a ^ t := Finset.sum_le_sum fun g _ => card_val_eq hB p g
      _ = (shifted φ n u u').card * a ^ t := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (card_shifted_le n u u')
  have h2 : (ball φ n).card * n ^ Q ≤ a ^ free p := by
    have h3 : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self
    have h4 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
    calc (ball φ n).card * n ^ Q ≤ (2 ^ q) ^ n * (2 ^ n) ^ Q :=
          Nat.mul_le_mul ((card_ball_le φ n).trans (Nat.pow_le_pow_left h3 n))
            (Nat.pow_le_pow_left h4 Q)
      _ = 2 ^ (n * (q + Q)) := by rw [← pow_mul, ← pow_mul, ← pow_add]; ring_nf
      _ ≤ 2 ^ (n ^ 6) := by
          refine Nat.pow_le_pow_right (by norm_num) ?_
          calc n * (q + Q) ≤ n * n := Nat.mul_le_mul_left _ (by omega)
            _ = n ^ 2 := by ring
            _ ≤ n ^ 6 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ 2 ^ free p := Nat.pow_le_pow_right (by norm_num) hp
      _ ≤ a ^ free p := Nat.pow_le_pow_left ha _
  have h5 : 0 < a ^ free p := Nat.pow_pos (by omega)
  refine Nat.le_of_mul_le_mul_right ?_ h5
  calc _ = (Finset.univ.filter fun y => wlen φ (u * val st p y * u') ≤ n).card * a ^ free p *
        n ^ Q := by ring
    _ ≤ (ball φ n).card * a ^ t * n ^ Q := Nat.mul_le_mul_right _ h1
    _ = (ball φ n).card * n ^ Q * a ^ t := by ring
    _ ≤ a ^ free p * a ^ t := Nat.mul_le_mul_right _ h2
    _ = _ := by ring

theorem steps_numeric (q Q a n : ℕ) (ha : 0 < a) (hn : 8 * a ^ 2 * (q + 2 * Q + 1) + 1 ≤ n) :
    ((q : ℝ) + 1) ^ n * (1 - 1 / (8 * a ^ 2 * ((n ^ 2 : ℕ) : ℝ) ^ 2)) ^ (n ^ 6) *
      (n : ℝ) ^ (2 * Q) * 2 ≤ 1 := by
  have hnn : 0 < n := by omega
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hnn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  set x : ℝ := 1 / (8 * a ^ 2 * ((n ^ 2 : ℕ) : ℝ) ^ 2) with hx
  have hx1 : x ≤ 1 := by
    rw [hx, div_le_one (by positivity)]
    have h1 : (1 : ℝ) ≤ a ^ 2 := one_le_pow₀ ha1
    have h2 : (1 : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) ^ 2 := by push_cast; exact one_le_pow₀ (one_le_pow₀ hn1)
    nlinarith
  have e1 : ((q : ℝ) + 1) ^ n ≤ Real.exp (n * q) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  have e2 : (1 - x) ^ (n ^ 6) ≤ Real.exp (-(n ^ 2 / (8 * a ^ 2))) := by
    have : (-(n ^ 2 / (8 * a ^ 2)) : ℝ) = ((n ^ 6 : ℕ) : ℝ) * (-x) := by
      rw [hx]; push_cast; field_simp
    rw [this, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg x) _
  have e3 : (n : ℝ) ^ (2 * Q) ≤ Real.exp (n * (2 * Q)) := by
    have h1 : (n : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
    calc (n : ℝ) ^ (2 * Q) ≤ Real.exp n ^ (2 * Q) := pow_le_pow_left₀ hn0.le h1 _
      _ = _ := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e4 : (2 : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
  calc _ ≤ Real.exp (n * q) * Real.exp (-(n ^ 2 / (8 * a ^ 2))) * Real.exp (n * (2 * Q)) *
        Real.exp n := by
        have : 0 ≤ 1 - x := by linarith
        gcongr
    _ = Real.exp (n * q + -(n ^ 2 / (8 * a ^ 2)) + n * (2 * Q) + n) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
    _ ≤ Real.exp 0 := by
        refine Real.exp_le_exp.2 ?_
        have h1 : (8 * a ^ 2 * (q + 2 * Q + 1) : ℝ) ≤ n := by
          exact_mod_cast (by omega : 8 * a ^ 2 * (q + 2 * Q + 1) ≤ n)
        have h2 : (n * (q + 2 * Q + 1) : ℝ) ≤ n ^ 2 / (8 * a ^ 2) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        linarith
    _ = 1 := Real.exp_zero

open Classical in
theorem steps_caseA (hD : DoublingInput) (hφ : IsSymmGen φ)
    (hst : Set.range st = insert 1 (Set.range φ)) (hnil : ¬ Group.IsVirtuallyNilpotent G)
    (Q : ℕ) : ∃ n₀, ∀ n, n₀ ≤ n → ∀ (t : ℕ) (p : Fin t → Option (Fin a)), n ^ 6 ≤ free p →
      ∀ u u' : G,
      (Finset.univ.filter fun y => wlen φ (u * val st p y * u') ≤ n).card * n ^ Q ≤ a ^ t := by
  obtain ⟨z₀, -⟩ : (1 : G) ∈ Set.range st := by rw [hst]; exact Or.inl rfl
  have ha : 0 < a := z₀.pos
  obtain ⟨n₁, hn₁⟩ := ball_sq hD hφ hnil (2 * Q + 1)
  refine ⟨n₁ + 8 * 2 ^ (2 * Q + 1) + (8 * a ^ 2 * (q + 2 * Q + 1) + 1), fun n hn t p hp u u' => ?_⟩
  have hn0 : 0 < n := by omega
  have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
  have ha1 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hdecay := dist_decay (st := st) hφ hst (r := n ^ 2) (by positivity) p
  set θ : ℝ := 1 - 1 / (8 * a ^ 2 * ((n ^ 2 : ℕ) : ℝ) ^ 2) with hθ
  have hθ0 : 0 ≤ θ := by
    have h1 : (1 : ℝ) ≤ a ^ 2 := one_le_pow₀ ha1
    have h2 : (1 : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ) ^ 2 := by
      push_cast; exact one_le_pow₀ (one_le_pow₀ (by exact_mod_cast hn0))
    rw [hθ, sub_nonneg, div_le_one (by positivity)]
    nlinarith
  have hθ1 : θ ≤ 1 := by rw [hθ]; have : 0 ≤ 1 / (8 * a ^ 2 * ((n ^ 2 : ℕ) : ℝ) ^ 2) := by positivity
                         linarith
  set B : ℝ := ((ball φ n).card : ℝ) with hB
  set V : ℝ := ((ball φ (n ^ 2)).card : ℝ) with hV
  have hV0 : 0 < V := by rw [hV]; exact_mod_cast card_ball_pos hφ _
  have hB0 : 0 ≤ B := by positivity
  have k1 : B * (4 / V) * n ^ (2 * Q) * 2 ≤ 1 := by
    have h1 : (n : ℝ) ^ (2 * Q + 1) * B ≤ 2 ^ (2 * Q + 1) * V := by
      rw [hB, hV]; exact_mod_cast hn₁ n (by omega)
    have h2 : (8 * 2 ^ (2 * Q + 1) : ℝ) ≤ n := by
      exact_mod_cast (by omega : 8 * 2 ^ (2 * Q + 1) ≤ n)
    have h3 : (n : ℝ) * (8 * (B * n ^ (2 * Q))) ≤ n * V := by
      calc (n : ℝ) * (8 * (B * n ^ (2 * Q))) = 8 * (n ^ (2 * Q + 1) * B) := by ring
        _ ≤ 8 * (2 ^ (2 * Q + 1) * V) := by gcongr
        _ = 8 * 2 ^ (2 * Q + 1) * V := by ring
        _ ≤ n * V := by gcongr
    have h4 := le_of_mul_le_mul_left h3 hn0'
    have h5 : B * (4 / V) * n ^ (2 * Q) * 2 = 8 * (B * n ^ (2 * Q)) / V := by ring
    rw [h5, div_le_one hV0]
    exact h4
  have k2 : B * θ ^ free p * n ^ (2 * Q) * 2 ≤ 1 := by
    refine le_trans ?_ (steps_numeric q Q a n ha (by omega))
    have h1 : B ≤ ((q : ℝ) + 1) ^ n := by rw [hB]; exact_mod_cast card_ball_le φ n
    have h2 : θ ^ free p ≤ θ ^ (n ^ 6) := pow_le_pow_of_le_one hθ0 hθ1 hp
    gcongr
  have k3 : B * ‖dist st p‖ ^ 2 * n ^ (2 * Q) ≤ 1 := by
    have : B * ‖dist st p‖ ^ 2 * n ^ (2 * Q) ≤ B * (4 / V + θ ^ free p) * n ^ (2 * Q) := by
      gcongr
    linarith
  have k4 : √B * ‖dist st p‖ * n ^ Q ≤ 1 := by
    refine (sq_le_one_iff₀ (by positivity)).1 ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hB0, ← pow_mul, mul_comm Q 2]
    exact k3
  have k5 := card_val_le (st := st) ha p (shifted φ n u u')
  have k6 : √((shifted φ n u u').card : ℝ) ≤ √B :=
    Real.sqrt_le_sqrt (by rw [hB]; exact_mod_cast card_shifted_le n u u')
  have k7 : (Finset.univ.filter fun y => wlen φ (u * val st p y * u') ≤ n) =
      Finset.univ.filter fun y => val st p y ∈ shifted φ n u u' := by
    ext y; simp [mem_shifted hφ]
  have k8 : ((Finset.univ.filter fun y => wlen φ (u * val st p y * u') ≤ n).card : ℝ) * n ^ Q ≤
      a ^ t := by
    rw [k7]
    calc _ ≤ (a : ℝ) ^ t * (√((shifted φ n u u').card : ℝ) * ‖dist st p‖) * n ^ Q := by gcongr
      _ ≤ (a : ℝ) ^ t * (√B * ‖dist st p‖) * n ^ Q := by gcongr
      _ = (a : ℝ) ^ t * (√B * ‖dist st p‖ * n ^ Q) := by ring
      _ ≤ (a : ℝ) ^ t * 1 := by gcongr
      _ = _ := mul_one _
  exact_mod_cast k8

open Classical in
/-- The estimate for random steps in both cases. -/
theorem random_steps (hD : DoublingInput) (hφ : IsSymmGen φ) (hA : Allowed φ st) (Q : ℕ) :
    ∃ n₀, ∀ n, n₀ ≤ n → ∀ (t : ℕ) (p : Fin t → Option (Fin a)), n ^ 6 ≤ free p → ∀ u u' : G,
      (Finset.univ.filter fun y => wlen φ (u * val st p y * u') ≤ n).card * n ^ Q ≤ a ^ t := by
  rcases hA with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact steps_caseA hD hφ h1 h2 Q
  · exact ⟨_, steps_caseB hφ h1 h2 Q⟩

theorem allowed_pos (hA : Allowed φ st) : 0 < a := by
  rcases hA with ⟨h1, -⟩ | ⟨h1, -⟩
  · obtain ⟨z₀, -⟩ : (1 : G) ∈ Set.range st := by rw [h1]; exact Or.inl rfl
    exact z₀.pos
  · omega

end Et0l.Families

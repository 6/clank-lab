import CommonDisk.Slice
open Real Set

/-- Among `m` evenly spaced angles, the number in the open arc `c < cos (θ - ψ)` differs by at most
one from `m` times the arc's share `arccos c / π` of the circle. -/
lemma count_arc {m : ℕ} (hm : 0 < m) (c ψ : ℝ) :
    m * (arccos c / π) - 1 ≤
      (((Finset.range m).filter fun j : ℕ => c < cos (2*π*j/m - ψ)).card : ℝ) ∧
    (((Finset.range m).filter fun j : ℕ => c < cos (2*π*j/m - ψ)).card : ℝ) ≤
      m * (arccos c / π) + 1 := by
  have hp := pi_pos
  have hm0 : (0:ℝ) < m := by exact_mod_cast hm
  rcases lt_or_ge c (-1) with hc | hc
  · have : (Finset.range m).filter (fun j : ℕ => c < cos (2*π*j/m - ψ)) = Finset.range m :=
      Finset.filter_true_of_mem fun j _ => hc.trans_le (neg_one_le_cos _)
    rw [this, arccos_of_le_neg_one hc.le, Finset.card_range, div_self hp.ne']
    constructor <;> linarith
  set t := arccos c with ht
  have ht0 : 0 ≤ t := arccos_nonneg c
  have htp : t ≤ π := arccos_le_pi c
  set s := m * (t/π) / 2 with hs
  have hs0 : 0 ≤ s := by positivity
  have hsm : 2*s ≤ m := by
    have : t/π ≤ 1 := (div_le_one hp).2 htp
    rw [hs]; nlinarith
  set u := m * ψ / (2*π) with hu
  -- an integer `i` within `s` of `u` has its angle in the arc
  have ang_eq : ∀ i : ℝ, 2*π*i/m - ψ = (2*π/m) * (i - u) := by
    intro i; rw [hu]; field_simp
  have hts : (2*π/m) * s = t := by rw [hs]; field_simp
  have hq : 0 < 2*π/m := by positivity
  have fwd : ∀ i : ℝ, |i - u| < s → c < cos (2*π*i/m - ψ) := by
    intro i hi
    have h1 : |2*π*i/m - ψ| < t := by
      rw [ang_eq, abs_mul, abs_of_pos hq, ← hts]; exact mul_lt_mul_of_pos_left hi hq
    have hc1 : c ≤ 1 := by
      by_contra h; push Not at h
      rw [ht, arccos_of_one_le h.le] at h1; exact absurd h1 (not_lt.2 (abs_nonneg _))
    have := cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) htp h1
    rwa [cos_abs, ht, cos_arccos hc hc1] at this
  have bwd : ∀ i : ℝ, c < cos (2*π*i/m - ψ) → ∃ l : ℤ, |i + l*m - u| < s := by
    intro i hi
    have hc1 : c ≤ 1 := hi.le.trans (cos_le_one _)
    obtain ⟨l, hl, -⟩ := existsUnique_add_zsmul_mem_Ioc (show 0 < 2*π by positivity)
      (2*π*i/m - ψ) (-π)
    refine ⟨l, ?_⟩
    rw [zsmul_eq_mul] at hl
    have e : 2*π*i/m - ψ + l*(2*π) = (2*π/m) * (i + l*m - u) := by
      rw [ang_eq]; field_simp; ring
    have h2 : cos ((2*π/m) * (i + l*m - u)) = cos (2*π*i/m - ψ) := by
      rw [← e, cos_add_int_mul_two_pi]
    rw [e] at hl
    have h3 : |(2*π/m) * (i + l*m - u)| < t := by
      by_contra h; push Not at h
      have := cos_le_cos_of_nonneg_of_le_pi ht0 (abs_le.2 ⟨hl.1.le, by linarith [hl.2]⟩) h
      rw [cos_abs, h2, ht, cos_arccos hc hc1] at this; linarith
    rw [abs_mul, abs_of_pos hq, ← hts] at h3
    exact lt_of_mul_lt_mul_left h3 hq.le
  -- the integers within `s` of `u`
  set S := Finset.Ioo ⌊u-s⌋ ⌈u+s⌉ with hS
  have memS : ∀ i : ℤ, i ∈ S ↔ |(i:ℝ) - u| < s := by
    intro i
    rw [hS, Finset.mem_Ioo, Int.floor_lt, Int.lt_ceil, abs_lt]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have cardS : (2*s - 1 ≤ (S.card:ℝ)) ∧ ((S.card:ℝ) ≤ 2*s + 1) := by
    have f1 := Int.floor_le (u-s); have f2 := Int.lt_floor_add_one (u-s)
    have c1 := Int.le_ceil (u+s); have c2 := Int.ceil_lt_add_one (u+s)
    rw [hS, Int.card_Ioo]
    have h1 : ((⌈u+s⌉ - ⌊u-s⌋ - 1 : ℤ) : ℝ) ≤ ((⌈u+s⌉ - ⌊u-s⌋ - 1).toNat : ℝ) := by
      exact_mod_cast Int.self_le_toNat _
    push_cast at h1
    refine ⟨by linarith, ?_⟩
    rcases le_total 0 (⌈u+s⌉ - ⌊u-s⌋ - 1) with h | h
    · have h2 : ((⌈u+s⌉ - ⌊u-s⌋ - 1).toNat : ℝ) = ((⌈u+s⌉ - ⌊u-s⌋ - 1 : ℤ) : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg h
      rw [h2]; push_cast; linarith
    · rw [Int.toNat_of_nonpos h]; push_cast; linarith
  have hmz : (0:ℤ) < m := by exact_mod_cast hm
  -- reduction modulo `m`
  have hr : ∀ i : ℤ, (((i % (m:ℤ)).toNat : ℕ) : ℤ) = i % m := fun i =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hmz.ne')
  have lower : S.card ≤ ((Finset.range m).filter fun j : ℕ => c < cos (2*π*j/m - ψ)).card := by
    refine Finset.card_le_card_of_injOn (fun i : ℤ => (i % (m:ℤ)).toNat) ?_ ?_
    · intro i hi
      have hi' := fwd i ((memS i).1 hi)
      simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq]
      have hlt : (i % (m:ℤ)).toNat < m := by
        have := Int.emod_lt_of_pos i hmz
        have := hr i; omega
      refine ⟨hlt, ?_⟩
      have e1 : (((i % (m:ℤ)).toNat : ℕ) : ℝ) = i - (m:ℝ) * ((i / (m:ℤ) : ℤ) : ℝ) := by
        have h1 : (((i % (m:ℤ)).toNat : ℕ) : ℤ) = i - m * (i / m) := by
          rw [hr, Int.emod_def]
        exact_mod_cast h1
      have e2 : 2*π*(((i % (m:ℤ)).toNat : ℕ) : ℝ)/m - ψ
          = (2*π*i/m - ψ) - ((i / (m:ℤ) : ℤ) : ℝ) * (2*π) := by
        rw [e1]; field_simp; ring
      rw [e2, cos_sub_int_mul_two_pi]; exact hi'
    · intro i hi j hj hij
      have hi' := abs_lt.1 ((memS i).1 hi); have hj' := abs_lt.1 ((memS j).1 hj)
      have h1 : i % (m:ℤ) = j % m := by
        rw [← hr i, ← hr j]; exact_mod_cast hij
      have h2 : (m:ℤ) ∣ i - j := Int.ModEq.dvd (h1.symm)
      have h3 : |i - j| < (m:ℤ) := by
        have : |(i:ℝ) - j| < m := by rw [abs_lt]; constructor <;> linarith [hi'.1, hi'.2, hj'.1, hj'.2]
        exact_mod_cast this
      have := Int.eq_zero_of_abs_lt_dvd h2 h3
      omega
  have upper : ((Finset.range m).filter fun j : ℕ => c < cos (2*π*j/m - ψ)).card ≤ S.card := by
    refine Finset.card_le_card_of_surjOn (fun i : ℤ => (i % (m:ℤ)).toNat) ?_
    intro j hj
    simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq] at hj
    obtain ⟨l, hl⟩ := bwd j hj.2
    refine ⟨(j:ℤ) + l*m, ?_, ?_⟩
    · rw [Finset.mem_coe, memS]; push_cast; exact hl
    · show (((j:ℤ) + l*m) % (m:ℤ)).toNat = j
      rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by exact_mod_cast hj.1)]
      simp
  have e : m * (t/π) = 2*s := by rw [hs]; ring
  have l' : (S.card:ℝ) ≤ _ := Nat.cast_le.2 lower
  have u' : _ ≤ (S.card:ℝ) := Nat.cast_le.2 upper
  rw [e]; exact ⟨cardS.1.trans l', u'.trans cardS.2⟩

/-- `m` evenly spaced points on the circle of radius `r` about `0`. -/
noncomputable def ngon (r : ℝ) (m : ℕ) : Finset ℂ :=
  (Finset.range m).image fun j : ℕ => pt r (2*π*j/m)

lemma ngon_inj {r : ℝ} (hr : 0 < r) {m : ℕ} :
    InjOn (fun j : ℕ => pt r (2*π*j/m)) (Finset.range m : Set ℕ) := by
  have hp := pi_pos
  intro i hi j hj h
  rw [Finset.mem_coe, Finset.mem_range] at hi hj
  have hm0 : (0:ℝ) < m := by exact_mod_cast (Nat.zero_le i).trans_lt hi
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp only [pt_re, pt_im] at h1 h2
  have c1 := mul_left_cancel₀ hr.ne' h1
  have s1 := mul_left_cancel₀ hr.ne' h2
  have hd : cos (2*π*i/m - 2*π*j/m) = 1 := by
    rw [cos_sub, c1, s1]; nlinarith [sin_sq_add_cos_sq (2*π*j/m)]
  obtain ⟨l, hl⟩ := (cos_eq_one_iff _).1 hd
  have e : ((i:ℝ) - j) = l * m := by
    have : 2*π*i/m - 2*π*j/m = 2*π*(((i:ℝ)-j)/m) := by ring
    rw [this] at hl
    have : ((i:ℝ)-j)/m = l := by
      have h2p : (2*π) ≠ 0 := by positivity
      apply mul_left_cancel₀ h2p; rw [← hl]; ring
    rw [← this]; field_simp
  have e' : (i:ℤ) - j = l * m := by exact_mod_cast e
  have := Int.eq_zero_of_abs_lt_dvd (Dvd.intro_left _ e'.symm)
    (abs_lt.2 ⟨by omega, by omega⟩)
  omega

lemma card_ngon {r : ℝ} (hr : 0 < r) (m : ℕ) : (ngon r m).card = m := by
  rw [ngon, Finset.card_image_of_injOn (ngon_inj hr), Finset.card_range]

lemma norm_ngon {r : ℝ} (hr : 0 < r) {m : ℕ} {z : ℂ} (hz : z ∈ ngon r m) : ‖z‖ = r := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hz; exact norm_pt hr _

/-- A disk not centered at `0`, in polar coordinates about `0`. -/
lemma mem_ball_pt {c : ℂ} (hc : c ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    pt r θ ∈ Metric.ball c ρ ↔
      (1/(2*‖c‖) * r^2 + (‖c‖^2-ρ^2)/(2*‖c‖)) / r < cos (θ - c.arg) := by
  have hc0 : 0 < ‖c‖ := norm_pos_iff.2 hc
  have h1 : c.re = ‖c‖ * cos c.arg := (Complex.norm_mul_cos_arg c).symm
  have h2 : c.im = ‖c‖ * sin c.arg := (Complex.norm_mul_sin_arg c).symm
  rw [Metric.mem_ball, Complex.dist_eq,
    ← sq_lt_sq₀ (norm_nonneg _) hρ.le, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im, pt_re, pt_im, h1, h2, cos_sub, div_lt_iff₀ hr]
  have e : 1/(2*‖c‖) * r^2 + (‖c‖^2-ρ^2)/(2*‖c‖) = (r^2 + ‖c‖^2 - ρ^2)/(2*‖c‖) := by ring
  rw [e, div_lt_iff₀ (by positivity)]
  have k1 := sin_sq_add_cos_sq θ
  have k2 := sin_sq_add_cos_sq c.arg
  have e2 : (r * cos θ - ‖c‖ * cos c.arg) * (r * cos θ - ‖c‖ * cos c.arg)
      + (r * sin θ - ‖c‖ * sin c.arg) * (r * sin θ - ‖c‖ * sin c.arg)
      = r^2 + ‖c‖^2 - (cos θ * cos c.arg + sin θ * sin c.arg) * r * (2*‖c‖) := by
    linear_combination r^2 * k1 + ‖c‖^2 * k2
  rw [e2]; constructor <;> intro h <;> linarith

/-- A circle not centered at `0` has inside it nearly the expected number of evenly spaced points. -/
lemma count_ngon {c : ℂ} (hc : c ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) {r : ℝ} (hr : 0 < r) {m : ℕ}
    (hm : 0 < m) :
    let p := (1/(2*‖c‖) * r^2 + (‖c‖^2-ρ^2)/(2*‖c‖)) / r
    m * (arccos p / π) - 1 ≤ ((Metric.ball c ρ ∩ ngon r m).ncard : ℝ) ∧
      ((Metric.ball c ρ ∩ ngon r m).ncard : ℝ) ≤ m * (arccos p / π) + 1 := by
  classical
  intro p
  have e : (Metric.ball c ρ ∩ ngon r m : Set ℂ) = ((((Finset.range m).filter
      fun j : ℕ => p < cos (2*π*j/m - c.arg)).image fun j : ℕ => pt r (2*π*j/m) : Finset ℂ) : Set ℂ) := by
    ext z
    simp only [ngon, Finset.coe_image, Finset.coe_filter, mem_inter_iff, mem_image,
      Finset.mem_coe, Finset.mem_range, mem_ofPred_eq]
    constructor
    · rintro ⟨h, j, hj, rfl⟩; exact ⟨j, ⟨hj, (mem_ball_pt hc hρ hr _).1 h⟩, rfl⟩
    · rintro ⟨j, ⟨hj, h⟩, rfl⟩; exact ⟨(mem_ball_pt hc hρ hr _).2 h, j, hj, rfl⟩
  rw [e, Set.ncard_coe_finset, Finset.card_image_of_injOn
    ((ngon_inj hr).mono (by intro j hj; exact Finset.filter_subset _ _ hj))]
  exact count_arc hm p c.arg

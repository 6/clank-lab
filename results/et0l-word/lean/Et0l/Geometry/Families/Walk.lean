import Et0l.Geometry.Families.Ball

/-!
# Random steps with fixed steps between them
-/

namespace Et0l.Families

open scoped ENNReal

variable {G : Type} [Group G]

/-- Square summable functions on the group. -/
abbrev L2 (G : Type) := lp (fun _ : G => ℝ) 2

theorem two_toReal_pos : 0 < (2 : ℝ≥0∞).toReal := by norm_num

/-- Left translation. -/
noncomputable def tr (g : G) : L2 G →ₗᵢ[ℝ] L2 G where
  toFun f := ⟨fun h => f (g⁻¹ * h), by
    have hf := (memℓp_gen_iff two_toReal_pos).1 (lp.memℓp f)
    exact (memℓp_gen_iff two_toReal_pos).2
      ((Equiv.mulLeft g⁻¹).summable_iff (f := fun h => ‖f h‖ ^ (2 : ℝ≥0∞).toReal) |>.2 hf)⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  norm_map' f := by
    rw [lp.norm_eq_tsum_rpow two_toReal_pos, lp.norm_eq_tsum_rpow two_toReal_pos]
    congr 1
    exact (Equiv.mulLeft g⁻¹).tsum_eq (fun h => ‖f h‖ ^ (2 : ℝ≥0∞).toReal)

theorem tr_apply (g : G) (f : L2 G) (h : G) : tr g f h = f (g⁻¹ * h) := rfl

theorem tr_mul (g h : G) (f : L2 G) : tr (g * h) f = tr g (tr h f) := by
  ext x
  simp [tr_apply, mul_assoc]

theorem tr_one (f : L2 G) : tr 1 f = f := by
  ext x
  simp [tr_apply]

open Classical in
/-- The unit vector at `g`. -/
noncomputable def dl (g : G) : L2 G := lp.single 2 g (1 : ℝ)

omit [Group G] in
open Classical in
theorem dl_apply (g h : G) : dl g h = if h = g then (1 : ℝ) else 0 := by
  unfold dl
  rw [lp.single_apply]
  simp [Pi.single_apply]

theorem tr_dl (g h : G) : tr g (dl h) = dl (g * h) := by
  classical
  ext x
  rw [tr_apply, dl_apply, dl_apply]
  simp [inv_mul_eq_iff_eq_mul]

omit [Group G] in
theorem inner_dl (g : G) (f : L2 G) : inner ℝ (dl g) f = f g := by
  classical
  unfold dl
  rw [lp.inner_single_left]
  simp

omit [Group G] in
theorem norm_sum_dl (F : Finset G) : ‖∑ g ∈ F, dl g‖ = √(F.card : ℝ) := by
  classical
  rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (by positivity) (norm_nonneg _),
    ← real_inner_self_eq_norm_mul_norm, sum_inner]
  simp only [inner_dl, lp.coeFn_sum, Finset.sum_apply, dl_apply]
  simp

section decay

variable {q : ℕ} {φ : Fin q → G} {a : ℕ} {st : Fin a → G}

/-- A vector whose translates average out over finite sets. -/
def Flat (v : L2 G) : Prop := ∀ F : Finset G, ‖∑ g ∈ F, tr g v‖ ≤ √(F.card : ℝ)

theorem flat_dl (h : G) : Flat (dl h) := by
  classical
  intro F
  simp only [tr_dl]
  rw [← Finset.sum_image (f := dl) (g := fun g => g * h) (s := F)
    (fun x _ y _ hxy => mul_right_cancel hxy), norm_sum_dl,
    Finset.card_image_of_injective _ (mul_left_injective h)]

theorem Flat.avg {ι : Type*} [Fintype ι] (hc : 0 < Fintype.card ι) (v : ι → L2 G)
    (hv : ∀ i, Flat (v i)) : Flat ((Fintype.card ι : ℝ)⁻¹ • ∑ i, v i) := by
  intro F
  have h1 : ∑ g ∈ F, tr g ((Fintype.card ι : ℝ)⁻¹ • ∑ i, v i) =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i, ∑ g ∈ F, tr g (v i) := by
    simp only [map_smul, map_sum]
    rw [← Finset.smul_sum, Finset.sum_comm]
  have hc' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hc
  rw [h1, norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hc']
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => hv i F).trans ?_)
  simp

/-- The variance identity, as an inequality. -/
theorem norm_avg_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {a : ℕ}
    (hn : 0 < a) (v : Fin a → H) {N : ℝ} (hv : ∀ i, ‖v i‖ = N) (i j : Fin a) :
    ‖(a : ℝ)⁻¹ • ∑ k, v k‖ ^ 2 ≤ N ^ 2 - ‖v i - v j‖ ^ 2 / (2 * a ^ 2) := by
  have ha : (0 : ℝ) < a := by exact_mod_cast hn
  have e1 : ‖∑ k, v k‖ ^ 2 = ∑ k, ∑ l, inner ℝ (v k) (v l) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp only [inner_sum]
  have e2 : ∀ k l, inner ℝ (v k) (v l) = N ^ 2 - ‖v k - v l‖ ^ 2 / 2 := by
    intro k l
    have := norm_sub_sq_real (v k) (v l)
    rw [hv, hv] at this
    linarith
  have e3 : ‖∑ k, v k‖ ^ 2 = a ^ 2 * N ^ 2 - (∑ k, ∑ l, ‖v k - v l‖ ^ 2) / 2 := by
    rw [e1]
    simp only [e2, Finset.sum_sub_distrib, Finset.sum_div]
    simp
    ring
  have e4 : ‖v i - v j‖ ^ 2 ≤ ∑ k, ∑ l, ‖v k - v l‖ ^ 2 :=
    (Finset.single_le_sum (f := fun l => ‖v i - v l‖ ^ 2) (fun _ _ => by positivity)
      (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun k => ∑ l, ‖v k - v l‖ ^ 2) (fun _ _ => by positivity)
        (Finset.mem_univ i))
  rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, e3]
  have : (a : ℝ)⁻¹ ^ 2 * (a ^ 2 * N ^ 2 - (∑ k, ∑ l, ‖v k - v l‖ ^ 2) / 2) =
      N ^ 2 - (∑ k, ∑ l, ‖v k - v l‖ ^ 2) / (2 * a ^ 2) := by field_simp
  rw [this]
  gcongr

/-- A flat vector that is not small is moved by some step. -/
theorem exists_step (hφ : IsSymmGen φ) (hst : Set.range st = insert 1 (Set.range φ))
    {v : L2 G} (hv : Flat v) {r : ℕ} (hr : 0 < r)
    (hbig : 4 / ((ball φ r).card : ℝ) < ‖v‖ ^ 2) :
    ∃ z, ‖v‖ / (2 * r) ≤ ‖v - tr (st z) v‖ := by
  by_contra hcon
  push Not at hcon
  have hV : (0 : ℝ) < (ball φ r).card := by exact_mod_cast card_ball_pos hφ r
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hv0 : 0 < ‖v‖ := by
    rcases (norm_nonneg v).eq_or_lt with h | h
    · rw [← h] at hbig
      have : 0 < 4 / ((ball φ r).card : ℝ) := by positivity
      norm_num at hbig
      linarith
    · exact h
  have hgen : ∀ c, ‖v - tr (φ c) v‖ ≤ ‖v‖ / (2 * r) := by
    intro c
    have : φ c ∈ Set.range st := by rw [hst]; exact Or.inr ⟨c, rfl⟩
    obtain ⟨z, hz⟩ := this
    rw [← hz]
    exact (hcon z).le
  have hword : ∀ w : List (Fin q), ‖v - tr (eval φ w) v‖ ≤ w.length * (‖v‖ / (2 * r)) := by
    intro w
    induction w with
    | nil => simp [eval, tr_one]
    | cons c w ih =>
      have h1 : eval φ (c :: w) = φ c * eval φ w := by simp [eval]
      have h2 : v - tr (φ c * eval φ w) v =
          (v - tr (φ c) v) + tr (φ c) (v - tr (eval φ w) v) := by
        rw [map_sub, tr_mul]; abel
      rw [h1, h2]
      refine (norm_add_le _ _).trans ?_
      rw [LinearIsometry.norm_map]
      have := hgen c
      push_cast [List.length_cons]
      linarith
  have hball : ∀ g ∈ ball φ r, ‖v - tr g v‖ ≤ ‖v‖ / 2 := by
    intro g hg
    obtain ⟨w, hw, rfl⟩ := wlen_spec hφ g
    refine (hword w).trans ?_
    have h1 : (w.length : ℝ) ≤ r := by exact_mod_cast hw.le.trans ((mem_ball hφ).1 hg)
    calc (w.length : ℝ) * (‖v‖ / (2 * r)) ≤ r * (‖v‖ / (2 * r)) := by gcongr
      _ = ‖v‖ / 2 := by field_simp
  have h1 : ((ball φ r).card : ℝ) • v = ∑ g ∈ ball φ r, (v - tr g v) + ∑ g ∈ ball φ r, tr g v := by
    rw [← Finset.sum_add_distrib]
    simp [Nat.cast_smul_eq_nsmul]
  have h2 : (ball φ r).card * ‖v‖ ≤ (ball φ r).card * (‖v‖ / 2) + √((ball φ r).card : ℝ) := by
    calc ((ball φ r).card : ℝ) * ‖v‖ = ‖((ball φ r).card : ℝ) • v‖ := by
          rw [norm_smul, Real.norm_of_nonneg hV.le]
      _ ≤ _ := by
          rw [h1]
          refine (norm_add_le _ _).trans (add_le_add ?_ (hv _))
          refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hball).trans ?_)
          simp
  have h3 : √((ball φ r).card : ℝ) * √((ball φ r).card : ℝ) = (ball φ r).card :=
    Real.mul_self_sqrt hV.le
  have h4 : 0 < √((ball φ r).card : ℝ) := Real.sqrt_pos.2 hV
  have h5 : √((ball φ r).card : ℝ) * ‖v‖ ≤ 2 := by
    have : √((ball φ r).card : ℝ) * (√((ball φ r).card : ℝ) * ‖v‖) ≤
        √((ball φ r).card : ℝ) * 2 := by
      rw [← mul_assoc, h3]; linarith
    exact le_of_mul_le_mul_left this h4
  have h6 : ((ball φ r).card : ℝ) * ‖v‖ ^ 2 ≤ 4 := by
    have := mul_self_le_mul_self (by positivity) h5
    nlinarith
  rw [div_lt_iff₀ hV] at hbig
  linarith

/-- The letter of a pattern: a fixed one, or the free choice. -/
def fill {t : ℕ} (p : Fin t → Option (Fin a)) (y : Fin t → Fin a) (r : Fin t) : Fin a :=
  (p r).getD (y r)

/-- The value of a filled pattern. -/
def val (st : Fin a → G) {t : ℕ} (p : Fin t → Option (Fin a)) (y : Fin t → Fin a) : G :=
  (List.ofFn fun r => st (fill p y r)).prod

/-- The number of free places. -/
def free {t : ℕ} (p : Fin t → Option (Fin a)) : ℕ :=
  (Finset.univ.filter fun r => p r = none).card

/-- The distribution of the value of a pattern. -/
noncomputable def dist (st : Fin a → G) {t : ℕ} (p : Fin t → Option (Fin a)) : L2 G :=
  (Fintype.card (Fin t → Fin a) : ℝ)⁻¹ • ∑ y, dl (val st p y)

theorem flat_dist (ha : 0 < a) {t : ℕ} (p : Fin t → Option (Fin a)) : Flat (dist st p) := by
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  exact Flat.avg Fintype.card_pos _ fun y => flat_dl _

theorem dist_succ {t : ℕ} (p : Fin (t + 1) → Option (Fin a)) :
    dist st p = (a : ℝ)⁻¹ • ∑ z, tr (st ((p 0).getD z)) (dist st (Fin.tail p)) := by
  unfold dist
  rw [← (Fin.consEquiv fun _ => Fin a).sum_comp, Fintype.sum_prod_type]
  simp only [map_smul, map_sum, tr_dl]
  rw [← Finset.smul_sum, smul_smul]
  congr 1
  · simp [pow_succ, mul_comm]
  · refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun y _ => ?_
    simp [val, fill, List.ofFn_succ, Fin.consEquiv, Fin.tail]

theorem free_succ {t : ℕ} (p : Fin (t + 1) → Option (Fin a)) :
    free p = (if p 0 = none then 1 else 0) + free (Fin.tail p) := by
  unfold free
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
  rfl

/-- The decay of the norm. -/
theorem dist_decay (hφ : IsSymmGen φ) (hst : Set.range st = insert 1 (Set.range φ))
    {r : ℕ} (hr : 0 < r) {t : ℕ} (p : Fin t → Option (Fin a)) :
    ‖dist st p‖ ^ 2 ≤ 4 / ((ball φ r).card : ℝ) + (1 - 1 / (8 * a ^ 2 * r ^ 2)) ^ free p := by
  obtain ⟨z₀, hz₀⟩ : (1 : G) ∈ Set.range st := by rw [hst]; exact Or.inl rfl
  have ha : 0 < a := z₀.pos
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hV : (0 : ℝ) < (ball φ r).card := by exact_mod_cast card_ball_pos hφ r
  have hV' : (0 : ℝ) < 4 / ((ball φ r).card : ℝ) := by positivity
  set θ : ℝ := 1 - 1 / (8 * a ^ 2 * r ^ 2) with hθ
  have hx : 1 / (8 * (a : ℝ) ^ 2 * r ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]
    nlinarith [mul_le_mul (one_le_pow₀ ha' (n := 2)) (one_le_pow₀ hr' (n := 2)) zero_le_one
      (by positivity)]
  have hx0 : 0 < 1 / (8 * (a : ℝ) ^ 2 * r ^ 2) := by positivity
  have hθ0 : 0 ≤ θ := by rw [hθ]; linarith
  have hθ1 : θ ≤ 1 := by rw [hθ]; linarith
  induction t with
  | zero =>
    have h1 : dist st p = dl 1 := by simp [dist, val]
    have h2 : ‖dl (1 : G)‖ = 1 := by simpa using norm_sum_dl ({1} : Finset G)
    have h3 : free p = 0 := by simp [free]
    rw [h1, h2, h3]
    simp only [pow_zero, one_pow]
    linarith
  | succ t ih =>
    have ih := ih (Fin.tail p)
    set v := dist st (Fin.tail p) with hv
    have hnorm : ∀ z, ‖tr (st ((p 0).getD z)) v‖ = ‖v‖ := fun z => LinearIsometry.norm_map _ _
    have hle : ∀ i j, ‖dist st p‖ ^ 2 ≤ ‖v‖ ^ 2 -
        ‖tr (st ((p 0).getD i)) v - tr (st ((p 0).getD j)) v‖ ^ 2 / (2 * a ^ 2) := by
      intro i j
      rw [dist_succ]
      exact norm_avg_sq ha _ hnorm i j
    have hle0 : ‖dist st p‖ ^ 2 ≤ ‖v‖ ^ 2 := by simpa using hle z₀ z₀
    rw [free_succ]
    split_ifs with h0
    · by_cases hbig : 4 / ((ball φ r).card : ℝ) < ‖v‖ ^ 2
      · obtain ⟨z, hz⟩ := exists_step hφ hst (flat_dist ha (Fin.tail p)) hr hbig
        have h1 := hle z₀ z
        rw [h0] at h1
        simp only [Option.getD_none, hz₀, tr_one] at h1
        have h2 : (‖v‖ / (2 * r)) ^ 2 ≤ ‖v - tr (st z) v‖ ^ 2 := by gcongr
        have h3 : ‖dist st p‖ ^ 2 ≤ θ * ‖v‖ ^ 2 := by
          have : (‖v‖ / (2 * r)) ^ 2 / (2 * a ^ 2) = 1 / (8 * a ^ 2 * r ^ 2) * ‖v‖ ^ 2 := by
            field_simp; norm_num
          have h4 : (‖v‖ / (2 * r)) ^ 2 / (2 * a ^ 2) ≤ ‖v - tr (st z) v‖ ^ 2 / (2 * a ^ 2) := by
            gcongr
          rw [hθ, sub_mul, one_mul]
          linarith
        have h5 := mul_le_mul_of_nonneg_left ih hθ0
        rw [pow_add, pow_one]
        nlinarith [mul_le_mul_of_nonneg_right hθ1 hV'.le]
      · have : 0 ≤ θ ^ (1 + free (Fin.tail p)) := by positivity
        linarith [not_lt.1 hbig]
    · rw [zero_add]
      exact hle0.trans ih

open Classical in
/-- The number of fillings with value in a finite set. -/
theorem card_val_le (ha : 0 < a) {t : ℕ} (p : Fin t → Option (Fin a)) (S : Finset G) :
    ((Finset.univ.filter fun y => val st p y ∈ S).card : ℝ) ≤
      (a : ℝ) ^ t * (√(S.card : ℝ) * ‖dist st p‖) := by
  have h1 : inner ℝ (∑ g ∈ S, dl g) (dist st p) =
      ((a : ℝ) ^ t)⁻¹ * (Finset.univ.filter fun y => val st p y ∈ S).card := by
    rw [sum_inner]
    simp only [inner_dl, dist, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_sum, Finset.sum_apply,
      dl_apply, smul_eq_mul]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp
  have h2 := real_inner_le_norm (∑ g ∈ S, dl g) (dist st p)
  rw [h1, norm_sum_dl, inv_mul_le_iff₀ (by positivity)] at h2
  exact h2

end decay

end Et0l.Families

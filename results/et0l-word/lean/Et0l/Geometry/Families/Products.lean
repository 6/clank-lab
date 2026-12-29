import Et0l.Geometry.Families.Ball

/-!
# Products of terms, and the statement (F3)
-/

namespace Et0l.Families

variable {G : Type} [Group G] {q : ℕ} {φ : Fin q → G} {P m : ℕ}

theorem Fam.Term.inv {f : Fam G P} {N : Set ℕ} {s : ℕ} {g : G} (h : f.Term N s g) :
    f.Term N s g⁻¹ := by
  obtain ⟨n, hn, k, i, j, h1, h2, h3, h4⟩ := h
  refine ⟨n, hn, k, i, j, h1, h2, h3, ?_⟩
  rcases h4 with rfl | rfl
  · right; group
  · left; group

/-- The value of a factor, as a product of steps. -/
theorem Fam.factor_eq (f : Fam G P) {n : ℕ} (k : Fin (n ^ P)) {i j : ℕ} (h : i ≤ j) :
    (f.U n k i)⁻¹ * f.U n k j = ((List.range (j - i)).map fun r => f.st (f.w n k (i + r))).prod := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  unfold Fam.U
  rw [List.range_add, List.map_append, List.prod_append, inv_mul_cancel_left, List.map_map]
  rfl

theorem wlen_prod_le (hφ : IsSymmGen φ) {σ : ℕ} (l : List G) (h : ∀ g ∈ l, wlen φ g ≤ σ) :
    wlen φ l.prod ≤ σ * l.length := by
  induction l with
  | nil => simp [wlen_one]
  | cons g l ih =>
    rw [List.prod_cons, List.length_cons, mul_add, mul_one]
    have h1 := h g (by simp)
    have h2 := ih fun x hx => h x (by simp [hx])
    exact (wlen_mul hφ _ _).trans (by omega)

/-- The length of a term is at most a constant times its size. -/
theorem Fam.exists_step (hφ : IsSymmGen φ) (f : Fam G P) :
    ∃ σ : ℕ, ∀ N s g, f.Term N s g → wlen φ g ≤ σ * s := by
  refine ⟨∑ z, wlen φ (f.st z), fun N s g h => ?_⟩
  have key : ∀ (n : ℕ) (k : Fin (n ^ P)) (i j : ℕ), i ≤ j → s = j - i →
      wlen φ ((f.U n k i)⁻¹ * f.U n k j) ≤ (∑ z, wlen φ (f.st z)) * s := by
    intro n k i j hij hs
    rw [f.factor_eq k hij]
    refine (wlen_prod_le hφ (σ := ∑ z, wlen φ (f.st z)) _ ?_).trans (by simp [hs])
    intro x hx
    obtain ⟨r, -, rfl⟩ := List.mem_map.1 hx
    exact Finset.single_le_sum (f := fun z => wlen φ (f.st z)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ _)
  obtain ⟨n, -, k, i, j, h1, -, h3, h4⟩ := h
  rcases h4 with rfl | rfl
  · exact key n k i j h1 h3
  · have h5 : (f.U n k j)⁻¹ * f.U n k i = ((f.U n k i)⁻¹ * f.U n k j)⁻¹ := by group
    rw [h5, wlen_inv hφ]
    exact key n k i j h1 h3

theorem exists_steps (hφ : IsSymmGen φ) (F : Fin m → Fam G P) :
    ∃ σ : ℕ, ∀ c N s g, (F c).Term N s g → wlen φ g ≤ σ * s := by
  choose σ hσ using fun c => (F c).exists_step hφ
  refine ⟨∑ c, σ c, fun c N s g h => (hσ c N s g h).trans (Nat.mul_le_mul_right _ ?_)⟩
  exact Finset.single_le_sum (f := σ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)

variable {F : Fin m → Fam G P} {N : Set ℕ}

theorem IsProd.mono_rho {ρ ρ' : ℕ} (h : ρ ≤ ρ') : ∀ {l : List (Fin m)} {s : ℕ} {g : G},
    IsProd φ F N ρ l s g → IsProd φ F N ρ' l s g
  | [], _, _, hp => ⟨hp.1, hp.2.trans h⟩
  | _ :: _, _, _, ⟨b, t, g', s₁, s₂, h1, h2, h3, h4⟩ =>
      ⟨b, t, g', s₁, s₂, h1.trans h, h2, IsProd.mono_rho h h3, h4⟩

theorem IsProd.of_ball {ρ : ℕ} {g : G} (h : wlen φ g ≤ ρ) : IsProd φ F N ρ [] 0 g := ⟨rfl, h⟩

/-- A short element in front. -/
theorem IsProd.ball_mul (hφ : IsSymmGen φ) {ρ ρ' : ℕ} {b : G} (hb : wlen φ b ≤ ρ') :
    ∀ {l : List (Fin m)} {s : ℕ} {g : G}, IsProd φ F N ρ l s g →
      IsProd φ F N (ρ' + ρ) l s (b * g)
  | [], _, _, hp => ⟨hp.1, (wlen_mul hφ _ _).trans (Nat.add_le_add hb hp.2)⟩
  | _ :: _, _, _, ⟨b', t, g', s₁, s₂, h1, h2, h3, h4, h5⟩ =>
      ⟨b * b', t, g', s₁, s₂, (wlen_mul hφ _ _).trans (Nat.add_le_add hb h1), h2,
        h3.mono_rho (Nat.le_add_left _ _), h4, by rw [h5]; group⟩

theorem IsProd.append (hφ : IsSymmGen φ) {ρ ρ' : ℕ} {l' : List (Fin m)} {s' : ℕ} {g' : G}
    (h' : IsProd φ F N ρ' l' s' g') : ∀ {l : List (Fin m)} {s : ℕ} {g : G},
      IsProd φ F N ρ l s g → IsProd φ F N (ρ + ρ') (l ++ l') (max s s') (g * g')
  | [], s, _, hp => by
      have h0 : s = 0 := hp.1
      subst h0
      simpa using h'.ball_mul hφ hp.2
  | _ :: _, _, _, ⟨b, t, g₂, s₁, s₂, h1, h2, h3, h4, h5⟩ =>
      ⟨b, t, g₂ * g', s₁, max s₂ s', h1.trans (Nat.le_add_right _ _), h2,
        IsProd.append hφ h' h3, by rw [h4, max_assoc], by rw [h5]; group⟩

theorem IsProd.split : ∀ {l l' : List (Fin m)} {ρ s : ℕ} {g : G},
    IsProd φ F N ρ (l ++ l') s g → ∃ g₁ g₂ s₁ s₂, IsProd φ F N ρ l s₁ g₁ ∧
      IsProd φ F N ρ l' s₂ g₂ ∧ s = max s₁ s₂ ∧ g = g₁ * g₂
  | [], _, _, s, g, h => ⟨1, g, 0, s, ⟨rfl, by simp [wlen_one]⟩, h, by simp, by simp⟩
  | _ :: _, _, _, _, _, ⟨b, t, g', s₁, s₂, h1, h2, h3, h4, h5⟩ => by
      obtain ⟨g₁, g₂, r₁, r₂, h6, h7, h8, h9⟩ := IsProd.split h3
      exact ⟨b * t * g₁, g₂, max s₁ r₁, r₂, ⟨b, t, g₁, s₁, r₁, h1, h2, h6, rfl, rfl⟩, h7,
        by rw [h4, h8, max_assoc], by rw [h5, h9]; group⟩

theorem IsProd.inv (hφ : IsSymmGen φ) {ρ : ℕ} : ∀ {l : List (Fin m)} {s : ℕ} {g : G},
    IsProd φ F N ρ l s g → IsProd φ F N ((l.length + 1) * ρ) l.reverse s g⁻¹
  | [], _, _, hp => ⟨hp.1, by simpa [wlen_inv hφ] using hp.2⟩
  | c :: l, _, _, ⟨b, t, g', s₁, s₂, h1, h2, h3, h4, h5⟩ => by
      have h6 : IsProd φ F N ρ [c] s₁ (t⁻¹ * b⁻¹) :=
        ⟨1, t⁻¹, b⁻¹, s₁, 0, by simp [wlen_one], h2.inv, ⟨rfl, by rwa [wlen_inv hφ]⟩,
          by simp, by simp⟩
      rw [List.reverse_cons, h4, max_comm, h5]
      have h8 : (b * t * g')⁻¹ = g'⁻¹ * (t⁻¹ * b⁻¹) := by group
      have h9 : ((c :: l).length + 1) * ρ = (l.length + 1) * ρ + ρ := by
        rw [List.length_cons]; ring
      rw [h8, h9]
      exact IsProd.append hφ h6 (IsProd.inv hφ h3)

theorem IsProd.rotate (hφ : IsSymmGen φ) {ρ : ℕ} {l l' : List (Fin m)} {s : ℕ}
    (h : IsProd φ F N ρ (l ++ l') s 1) : IsProd φ F N (2 * ρ) (l' ++ l) s 1 := by
  obtain ⟨g₁, g₂, s₁, s₂, h1, h2, h3, h4⟩ := h.split
  have h5 := h1.append hφ h2
  have h6 : g₂ * g₁ = 1 := by
    rw [eq_comm, mul_eq_one_iff_eq_inv] at h4
    rw [h4]; simp
  rw [h6, max_comm, ← h3, ← two_mul] at h5
  exact h5

theorem IsProd.wlen_le (hφ : IsSymmGen φ) {σ : ℕ}
    (hσ : ∀ c N s g, (F c).Term N s g → wlen φ g ≤ σ * s) {ρ : ℕ} :
    ∀ {l : List (Fin m)} {s : ℕ} {g : G}, IsProd φ F N ρ l s g →
      wlen φ g ≤ (l.length + 1) * (ρ + σ * s)
  | [], _, _, hp => by have := hp.2; simp only [List.length_nil]; nlinarith
  | c :: l, s, _, ⟨b, t, g', s₁, s₂, h1, h2, h3, h4, h5⟩ => by
      have h6 := IsProd.wlen_le hφ hσ h3
      have h7 := hσ c N s₁ t h2
      have h8 : σ * s₁ ≤ σ * s := Nat.mul_le_mul_left _ (by omega)
      have h9 : σ * s₂ ≤ σ * s := Nat.mul_le_mul_left _ (by omega)
      have h10 : (l.length + 1) * (ρ + σ * s₂) ≤ (l.length + 1) * (ρ + σ * s) :=
        Nat.mul_le_mul_left _ (by omega)
      have h11 := wlen_mul hφ (b * t) g'
      have h12 := wlen_mul hφ b t
      have h13 : ((c :: l).length + 1) * (ρ + σ * s) =
        (l.length + 1) * (ρ + σ * s) + (ρ + σ * s) := by rw [List.length_cons]; ring
      rw [h5, h13]
      omega

/-- (F3). -/
theorem finiteStatement : FiniteStatement := by
  intro G _ q φ hφ P m F N hF l l' hnd hside ρ
  obtain ⟨σ, hσ⟩ := exists_steps hφ F
  obtain ⟨e, he⟩ := hF.long
  obtain ⟨C, hC⟩ := he (8 * ρ)
  obtain ⟨C', hC'⟩ := hF.cyclic (8 * ρ)
  have hlong : ∀ l, Admits3 l → ∀ s ρ', ρ' ≤ 8 * ρ → IsProd φ F N ρ' l s 1 → s ≤ C := by
    intro l hl s ρ' hρ h
    simpa [wlen_one] using hC l hl s 1 (h.mono_rho hρ)
  have hsize : ∀ g s s', IsProd φ F N ρ l s g → IsProd φ F N ρ l' s' g → s ≤ C + C' := by
    intro g s s' h h'
    have h1 : IsProd φ F N (ρ + (l'.length + 1) * ρ) (l ++ l'.reverse) (max s s') 1 := by
      simpa using (h'.inv hφ).append hφ h
    refine (le_max_left s s').trans ?_
    match l, l', hnd, hside, h1 with
    | [x], [y], hnd, _, h1 =>
      simp at hnd
      exact (hlong [x, y] hnd _ _ (by simp only [List.length]; omega) h1).trans (by omega)
    | [x], [y, z], hnd, _, h1 =>
      simp at hnd
      by_cases hz : z < x ∨ z < y
      · exact (hlong [x, z, y] ⟨by tauto, by tauto, by tauto, hz⟩ _ _
          (by simp only [List.length]; omega) h1).trans (by omega)
      · have h2 : IsProd φ F N _ ([z, y] ++ [x]) (max s s') 1 :=
          IsProd.rotate hφ (l := [x]) (l' := [z, y]) h1
        refine (hlong [z, y, x] ⟨by tauto, by tauto, by tauto, ?_⟩ _ _
          (by simp only [List.length]; omega) h2).trans (by omega)
        left; omega
    | [x, y], [z], hnd, _, h1 =>
      simp at hnd
      by_cases hz : y < x ∨ y < z
      · exact (hlong [x, y, z] ⟨by tauto, by tauto, by tauto, hz⟩ _ _
          (by simp only [List.length]; omega) h1).trans (by omega)
      · have h2 : IsProd φ F N _ ([y, z] ++ [x]) (max s s') 1 :=
          IsProd.rotate hφ (l := [x]) (l' := [y, z]) h1
        refine (hlong [y, z, x] ⟨by tauto, by tauto, by tauto, ?_⟩ _ _
          (by simp only [List.length]; omega) h2).trans (by omega)
        left; omega
    | [x, y], [z, w], hnd, hside, h1 =>
      simp only [SameSide] at hside
      refine (hC' [x, y, w, z] ⟨?_, ?_, ?_⟩ _ (h1.mono_rho (by
        simp only [List.length]; omega))).trans (by omega)
      · simp at hnd ⊢; tauto
      · simp only [max_lt_iff, lt_min_iff]; omega
      · simp only [max_lt_iff, lt_min_iff]; omega
  refine (Finset.finite_toSet (ball φ ((l.length + 1) * (ρ + σ * (C + C'))))).subset ?_
  rintro g ⟨s, s', h, h'⟩
  refine Finset.mem_coe.2 ((mem_ball hφ).2 ((h.wlen_le hφ hσ).trans ?_))
  gcongr
  exact hsize g s s' h h'

end Et0l.Families

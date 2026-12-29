import Et0l.Geometry.Families.Construct
import Et0l.Geometry.Families.Products

/-!
# The new family
-/

namespace Et0l.Families

variable {G : Type} [Group G] {q : ℕ} {φ : Fin q → G} {a : ℕ} {st : Fin a → G}

open Classical in
/-- The lists of words given by a choice of letters. -/
noncomputable def words (ha : 0 < a) (P : ℕ) (x : Pl → Fin a) (n : ℕ) (k : Fin (n ^ P)) (r : ℕ) :
    Fin a :=
  if h : ∃ j, scale j = n then letter x (wcode h.choose k r) else ⟨0, ha⟩

theorem words_scale (ha : 0 < a) (P : ℕ) (x : Pl → Fin a) (j : ℕ) (k : Fin (scale j ^ P)) (r : ℕ) :
    words ha P x (scale j) k r = letter x (wcode j k r) := by
  have h : ∃ j', scale j' = scale j := ⟨j, rfl⟩
  rw [words, dite_eq_left h, scale_strictMono.injective h.choose_spec]

theorem prod_range_eq (g : ℕ → G) (s : ℕ) :
    ((List.range s).map g).prod = (List.ofFn fun r : Fin s => g r).prod := by
  congr 1
  apply List.ext_getElem <;> simp

theorem factor_words (ha : 0 < a) (P : ℕ) (x : Pl → Fin a) (j : ℕ) (k : Fin (scale j ^ P))
    {i i' : ℕ} (h : i ≤ i') :
    (Fam.U ⟨a, st, words ha P x⟩ (scale j) k i)⁻¹ * Fam.U ⟨a, st, words ha P x⟩ (scale j) k i' =
      cval st (fun r : Fin (i' - i) => wcode j k (i + r)) x := by
  rw [Fam.factor_eq _ k h, prod_range_eq]
  simp only [words_scale]
  rfl

open Classical in
/-- A finite set that contains the values of all factors of size `s`. -/
noncomputable def vals (st : Fin a → G) (P : ℕ) (x : Pl → Fin a) (s : ℕ) : Finset G :=
  if s < 11 + a then Finset.univ.image fun y : Fin s → Fin a => (List.ofFn fun r => st (y r)).prod
  else (names a P (szIdx s)).image fun m => cval st (fun r : Fin s => wc (szIdx s) m r) x

theorem card_vals_le (ha : 0 < a) (P : ℕ) (x : Pl → Fin a) (s : ℕ) :
    (vals st P x s).card ≤ (a ^ (11 + a) + 2) * (s + 1) ^ (3 * P + 10) := by
  classical
  unfold vals
  have h0 : 1 ≤ (s + 1) ^ (3 * P + 10) := Nat.one_le_pow _ _ (by omega)
  split_ifs with h
  · refine Finset.card_image_le.trans ?_
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    have h1 : a ^ s ≤ a ^ (11 + a) := Nat.pow_le_pow_right ha h.le
    calc a ^ s ≤ (a ^ (11 + a) + 2) * 1 := by omega
      _ ≤ _ := Nat.mul_le_mul_left _ h0
  · refine Finset.card_image_le.trans ((names_bound (by omega) (by omega)).1.trans ?_)
    have h1 : s ^ 10 ≤ (s + 1) ^ (3 * P + 10) :=
      (Nat.pow_le_pow_left (Nat.le_succ s) 10).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h2 : s ^ (3 * P + 3) ≤ (s + 1) ^ (3 * P + 10) :=
      (Nat.pow_le_pow_left (Nat.le_succ s) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    have h3 : 0 ≤ a ^ (11 + a) * (s + 1) ^ (3 * P + 10) := Nat.zero_le _
    rw [add_mul]
    omega

theorem factor_mem_vals (ha : 0 < a) (P : ℕ) (x : Pl → Fin a) {j k i s : ℕ}
    (hk : k < scale j ^ P) (hp : i + s ≤ scale j) :
    cval st (fun r : Fin s => wcode j k (i + r)) x ∈ vals st P x s := by
  classical
  unfold vals
  split_ifs with h
  · exact Finset.mem_image.2 ⟨fun r => letter x (wcode j k (i + r)), Finset.mem_univ _, rfl⟩
  · obtain ⟨m, hm, hm'⟩ := exists_name x ha (szIdx_le (by omega)) (lt_szIdx s) hk hp
    exact Finset.mem_image.2 ⟨m, hm, cval_congr_letter fun r => (hm' r r.2).symm⟩

/-- A new family that avoids given sets. -/
theorem new_family (hD : DoublingInput) (hφ : IsSymmGen φ) (hA : Allowed φ st) (P E s₀ : ℕ)
    (Fo : ℕ → Finset (G × G)) (hFo : ∀ t, s₀ ≤ t → (Fo t).card ≤ t ^ E)
    (hsym : ∀ t, ∀ u ∈ Fo t, (u.2⁻¹, u.1⁻¹) ∈ Fo t) :
    ∃ (w : (n : ℕ) → Fin (n ^ P) → ℕ → Fin a) (T₀ : ℕ), ∀ N : Set ℕ, N ⊆ Set.range scale →
      (∀ n ∈ N, T₀ ≤ n) →
      (∀ s g, T₀ ≤ s → Fam.Term ⟨a, st, w⟩ N s g → ∀ u ∈ Fo s, rad s < wlen φ (u.1 * g * u.2)) ∧
      (∃ D : ℕ, ∀ t : ℕ, {g | ∃ s ≤ t, Fam.Term ⟨a, st, w⟩ N s g}.encard ≤
        (D * (t + 1) ^ D : ℕ)) ∧
      (∀ n ∈ N, Function.Injective fun k => Fam.U ⟨a, st, w⟩ n k n) ∧
      ∃ ω : ℕ → Fin a, ∀ r, ∃ n₀, ∀ n ∈ N, n₀ ≤ n → ∀ k, ∀ i < r, w n k i = ω i := by
  classical
  obtain ⟨x, T₀, hx, hx'⟩ := construct hD hφ hA P E s₀ Fo hFo
  have ha := allowed_pos hA
  refine ⟨words ha P x, T₀, fun N hN hNT => ⟨?_, ?_, ?_, ?_⟩⟩
  · rintro s g hs ⟨n, hn, k, i, i', h1, h2, h3, h4⟩ u hu
    obtain ⟨j, rfl⟩ := hN hn
    have h5 : ∀ v ∈ Fo s, rad s < wlen φ (v.1 * ((Fam.U ⟨a, st, words ha P x⟩ (scale j) k i)⁻¹ *
        Fam.U ⟨a, st, words ha P x⟩ (scale j) k i') * v.2) := by
      intro v hv
      rw [factor_words ha P x j k h1]
      subst h3
      exact hx j k i _ hs k.2 (by omega) v hv
    rcases h4 with rfl | rfl
    · exact h5 u hu
    · have h6 := h5 _ (hsym s u hu)
      rw [← wlen_inv hφ] at h6
      convert h6 using 2
      group
  · refine ⟨2 * (a ^ (11 + a) + 2) + (3 * P + 11), fun t => ?_⟩
    set C := a ^ (11 + a) + 2 with hC
    let V : Finset G := (Finset.range (t + 1)).biUnion fun s =>
      vals st P x s ∪ (vals st P x s).image fun g => g⁻¹
    have hsub : {g | ∃ s ≤ t, Fam.Term ⟨a, st, words ha P x⟩ N s g} ⊆ (V : Set G) := by
      rintro g ⟨s, hs, n, hn, k, i, i', h1, h2, h3, h4⟩
      obtain ⟨j, rfl⟩ := hN hn
      subst h3
      have h5 := factor_mem_vals (st := st) ha P x (i := i) (s := i' - i) k.2 (by omega)
      rw [← factor_words ha P x j k h1] at h5
      refine Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨i' - i, Finset.mem_range.2 (by omega), ?_⟩)
      rcases h4 with rfl | rfl
      · exact Finset.mem_union_left _ h5
      · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨_, h5, by group⟩)
    refine (Set.encard_le_encard hsub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    have hcard : V.card ≤ (t + 1) * (2 * (C * (t + 1) ^ (3 * P + 10))) := by
      refine Finset.card_biUnion_le.trans ?_
      refine (Finset.sum_le_card_nsmul _ _ (2 * (C * (t + 1) ^ (3 * P + 10))) ?_).trans (by simp)
      intro s hs
      have h6 : (vals st P x s).card ≤ C * (t + 1) ^ (3 * P + 10) :=
        (card_vals_le ha P x s).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
          (by have := Finset.mem_range.1 hs; omega) _))
      have h7 := Finset.card_union_le (vals st P x s) ((vals st P x s).image fun g => g⁻¹)
      have h8 := Finset.card_image_le (s := vals st P x s) (f := fun g => g⁻¹)
      omega
    have h9 : V.card ≤ (2 * C + (3 * P + 11)) * (t + 1) ^ (2 * C + (3 * P + 11)) := by
      calc V.card ≤ 2 * C * (t + 1) ^ (3 * P + 11) := hcard.trans (le_of_eq (by ring))
        _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
    exact_mod_cast h9
  · intro n hn k k' hkk
    obtain ⟨j, rfl⟩ := hN hn
    by_contra hne
    have h1 : ∀ k : Fin (scale j ^ P), Fam.U ⟨a, st, words ha P x⟩ (scale j) k (scale j) =
        cval st (fun r : Fin (scale j) => wcode j k r) x := by
      intro k
      unfold Fam.U cval
      rw [prod_range_eq]
      simp only [words_scale]
    simp only [h1] at hkk
    exact hx' j k k' (hNT _ hn) k.2 k'.2 (fun h => hne (Fin.ext h)) hkk
  · refine ⟨fun i => x (Sum.inl (kap i)), fun r => ⟨scale (r + 1), fun n hn hr k i hi => ?_⟩⟩
    obtain ⟨j, rfl⟩ := hN hn
    have h1 := scale_strictMono.le_iff_le.1 hr
    have h2 : j ≤ mu j := mu_strictMono.id_le j
    rw [words_scale]
    have h3 : ¬ mu j ∣ i + 1 := fun h => by
      have := Nat.le_of_dvd (by omega) h
      omega
    rw [wcode, ite_eq_right h3]
    rfl

end Et0l.Families

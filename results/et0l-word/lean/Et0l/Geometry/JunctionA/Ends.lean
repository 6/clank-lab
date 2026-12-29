import Et0l.Geometry.JunctionA.Rays

/-!
# Junctions in Case A: the ends of the edges

Appendix H.1 and H.2 in Case A. The piece `L` consists of the first points of a ray, and the
terminals are its first and its last point.
-/

namespace Et0l.JunctionA

open Et0l.Families Et0l.Edge

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G} {K : ℕ} {ω : Fin K → ℕ → G}

/-- The first points of a ray. -/
def seg (ω : Fin K → ℕ → G) (j : Fin K) (I : ℕ) : Set G := {g | ∃ i ≤ I, g = ω j i}

theorem link_seg (hφ : IsSymmGen φ) (h : Rays φ ω) (j : Fin K) {I : ℕ} :
    ∀ i ≤ I, Link (cay φ) (seg ω j I) 1 (ω j i) := by
  intro i
  induction i with
  | zero => intro _; rw [h.zero]; exact Link.refl ⟨0, Nat.zero_le _, (h.zero j).symm⟩
  | succ i ih =>
    intro hi
    by_cases he : ω j i = ω j (i + 1)
    · rw [← he]; exact ih (by omega)
    · exact (ih (by omega)).trans (Link.cons ((cay_adj hφ).2 ⟨he, h.step j i⟩)
        ⟨i, by omega, rfl⟩ (Link.refl ⟨i + 1, hi, rfl⟩))

omit [Group G] in
theorem seg_encard (j : Fin K) (I : ℕ) : (seg ω j I).encard ≤ (I + 1 : ℕ) := by
  have : seg ω j I ⊆ ω j '' (Finset.range (I + 1) : Set ℕ) := by
    rintro g ⟨i, hi, rfl⟩
    exact ⟨i, by simpa using Nat.lt_succ_of_le hi, rfl⟩
  refine (Set.encard_le_encard this).trans ((Set.encard_image_le _ _).trans ?_)
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

/-- `SeesOne` for the whole group. -/
theorem sees_of_oneEnded (hφ : IsSymmGen φ) (h1 : OneEnded φ) (r Δ₀ : ℕ) :
    ∃ Δ, r ≤ Δ ∧ Δ₀ ≤ Δ ∧ SeesOne φ (⊤ : Subgroup G) r Δ := by
  obtain ⟨Δ, hΔ⟩ := h1.2 r
  refine ⟨max Δ (max r Δ₀), by omega, by omega, fun x g h _ h' _ h2 h3 => ?_⟩
  have h4 := link_of_joined hφ (hΔ (x⁻¹ * (g * h)) (x⁻¹ * (g * h')) (by omega) (by omega))
  have := hΔ (x⁻¹ * (g * h)) (x⁻¹ * (g * h')) (by omega) (by omega)
  clear h4 h2 h3
  -- translate by `x`
  have key : ∀ u v, Joined φ 1 r u v → Joined φ x r (x * u) (x * v) := by
    intro u v H
    induction H with
    | refl => exact .refl
    | tail _ h ih =>
      obtain ⟨a1, a2, c, rfl⟩ := h
      exact ih.tail ⟨by simpa using a1, by simpa using a2, c, by group⟩
  simpa using key _ _ this

/-- The ends for all rays, and the halves. -/
theorem exists_ends (hφ : IsSymmGen φ) (h1 : OneEnded φ) {P M a : ℕ} {F : Fin M → Fam G P}
    {N : Set ℕ} (hF : Good φ F N) {st : Fin a → G} (hst : ∀ c, wlen φ (st c) ≤ 1)
    {b : Fin K → Fin M} {w : Fin K → (n : ℕ) → Fin (n ^ P) → ℕ → Fin a}
    (hw : ∀ j, F (b j) = ⟨a, st, w j⟩) (hω : Rays φ ω) {T : ℕ} (hT : 1 ≤ T) (Δ₀ : ℕ) :
    ∃ E : Fin K → EndFam φ,
      (∀ j, (E j).H = ⊤ ∧ (E j).β.s = 1000 * T ∧ Δ₀ ≤ (E j).β.Δ) ∧
      (∀ j, Subsingleton (E j).ι) ∧
      ∀ j i, ∀ n ∈ N, ∀ x, IsHalf φ (E j).H (E j).β ((E j).L i) ((E j).D i) n ((F (b j)).U n x) := by
  obtain ⟨Δ, h2, h3, h4⟩ := sees_of_oneEnded hφ h1 (4000 * (1000 * T)) Δ₀
  obtain ⟨I₀, hI₀⟩ := hω.index (2 * Δ + 10000 * (1000 * T))
  set I := I₀ + 1
  have hI : ∀ j, 2 * Δ + 10000 * (1000 * T) < dst φ 1 (ω j I) := fun j => by
    by_contra h
    have := hI₀ j I (not_lt.1 h)
    omega
  obtain ⟨C, e, h5, -⟩ := exists_long hF
  let β : Bd := ⟨1000 * T, Δ, 1, C * 2 ^ e + I + 1, e, I, fun r => C * (r + I + 1) ^ e⟩
  let D : Fin K → Bool → Set G := fun j b => bif b then {ω j I} else {1}
  have hD : ∀ j b, ∃ x, D j b = {x} := fun j b => by cases b <;> exact ⟨_, rfl⟩
  have hDs : ∀ j b, D j b ⊆ seg ω j I := by
    rintro j (_ | _) g (rfl : g = _)
    · exact ⟨0, Nat.zero_le _, (hω.zero j).symm⟩
    · exact ⟨I, le_rfl, rfl⟩
  have big : ∀ t : ℕ, C * 2 ^ e + I + 1 ≤ (C * 2 ^ e + I + 1) * (t + 1) ^ e := fun t =>
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos t))
  have hE : ∀ j, IsEnd φ ⊤ β (seg ω j I) (D j) := by
    intro j
    refine ⟨⟨0, Nat.zero_le _, (hω.zero j).symm⟩, ?_, hDs j, ?_, ?_, ?_, ?_, ?_, fun b =>
      Or.inl (hD j b)⟩
    · rintro g ⟨i, hi, rfl⟩; exact link_seg hφ hω j i hi
    · intro b; obtain ⟨x, hx⟩ := hD j b; rw [hx]; exact ⟨x, rfl⟩
    · intro b g hg h hh
      obtain ⟨x, hx⟩ := hD j b
      rw [hx] at hg hh ⊢
      obtain rfl : g = x := hg
      obtain rfl : h = g := hh
      exact Link.refl rfl
    · intro x t
      refine (Set.encard_le_encard fun g hg => hg.1).trans ((seg_encard j I).trans ?_)
      have := big t
      exact_mod_cast (show I + 1 ≤ C * 2 ^ e + I + 1 by omega).trans this
    · rintro g (rfl : g = _) h (rfl : h = _)
      have := hI j
      rw [dst_comm hφ]
      change 10000 * (1000 * T) < _
      omega
    · intro x
      by_cases h : Δ < dst φ x 1
      · refine ⟨1, trivial, Link.refl ⟨⟨0, Nat.zero_le _, (hω.zero j).symm⟩, by simp [dst_self]⟩, h,
          false, 1, rfl, Link.refl ⟨⟨0, Nat.zero_le _, (hω.zero j).symm⟩, h2.trans_lt h⟩⟩
      · have h6 := dst_tri hφ 1 x (ω j I)
        rw [dst_comm hφ 1 x] at h6
        have h7 := hI j
        have h8 : Δ < dst φ x (ω j I) := by omega
        refine ⟨ω j I, trivial, (link_seg hφ hω j I le_rfl).mono ?_, h8, true, ω j I, rfl,
          Link.refl ⟨⟨I, le_rfl, rfl⟩, h2.trans_lt h8⟩⟩
        rintro _ ⟨i, hi, rfl⟩
        exact ⟨⟨i, hi, rfl⟩, (hω.norm_le hφ j i).trans hi⟩
  refine ⟨fun j => ⟨β, ⊤, Unit, ⟨()⟩, fun _ => seg ω j I, fun _ => D j, ?_, h2, h4, fun _ => hE j⟩,
    fun j => ⟨rfl, rfl, h3⟩, fun j => ⟨fun _ _ => rfl⟩, ?_⟩
  · change 0 < 1000 * T; omega
  · intro j _ n hn x
    refine ⟨by simp [Fam.U], trivial, fun i _ => ?_, fun g t => ?_, fun r i hi g hg h => ?_,
      fun b => Or.inl (hD j b)⟩
    · rw [Fam.U_eq, Fam.U_eq, val_succ]
      unfold dst
      rw [inv_mul_cancel_left, hw]
      exact hst _
    · -- two indices in a ball of radius `t` differ by at most `C (2 t + 1) ^ e`
      set A := {i | i ≤ n ∧ dst φ g ((F (b j)).U n x i) ≤ t}
      rcases A.eq_empty_or_nonempty with h | h
      · rw [h]; simp
      · have h6 := Nat.sInf_mem h
        set i₀ := sInf A
        have : A ⊆ (Finset.Icc i₀ (i₀ + C * (2 * t + 1) ^ e) : Set ℕ) := by
          intro i hi
          have h7 : i₀ ≤ i := Nat.sInf_le hi
          have h8 := h5 (b j) n hn x i₀ i h7 hi.1
          have h9 := dst_tri hφ ((F (b j)).U n x i₀) g ((F (b j)).U n x i)
          rw [dst_comm hφ _ g] at h9
          have h10 : C * (dst φ ((F (b j)).U n x i₀) ((F (b j)).U n x i) + 1) ^ e ≤
              C * (2 * t + 1) ^ e :=
            Nat.mul_le_mul_left C (Nat.pow_le_pow_left (by have := h6.2; have := hi.2; omega) e)
          simp only [Finset.coe_Icc, Set.mem_Icc]
          omega
        refine (Set.encard_le_encard this).trans ?_
        rw [Set.encard_coe_eq_coe_finsetCard, Nat.card_Icc]
        have h11 : (2 * t + 1) ^ e ≤ 2 ^ e * (t + 1) ^ e := by
          rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) e
        have h12 : 1 ≤ (t + 1) ^ e := Nat.pow_pos (Nat.succ_pos t)
        have h13 := Nat.mul_le_mul_left C h11
        have h14 : i₀ + C * (2 * t + 1) ^ e + 1 - i₀ ≤ (C * 2 ^ e + I + 1) * (t + 1) ^ e := by
          have : (C * 2 ^ e + I + 1) * (t + 1) ^ e =
            C * (2 ^ e * (t + 1) ^ e) + (I + 1) * (t + 1) ^ e := by ring
          have := Nat.mul_le_mul (show 1 ≤ I + 1 by omega) h12
          omega
        exact_mod_cast h14
    · obtain ⟨i', hi', rfl⟩ := hg
      have h6 := h5 (b j) n hn x 0 i (Nat.zero_le _) hi
      have h7 := dst_tri hφ ((F (b j)).U n x 0) (ω j i') ((F (b j)).U n x i)
      have h8 := hω.norm_le hφ j i'
      rw [show (F (b j)).U n x 0 = 1 by simp [Fam.U]] at h6 h7
      have h9 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left
        (show dst φ 1 ((F (b j)).U n x i) + 1 ≤ r + I + 1 by omega) e)
      change i ≤ C * (r + I + 1) ^ e
      omega

end Et0l.JunctionA

import Et0l.Geometry.CaseB.Line
import Et0l.Geometry.JunctionB.Connect

/-!
# The anchors, the window and the return walk

The line of Lemma G.2 has short steps and is a quasi-geodesic of `G`. By recurrence the ports get
positions with a given window and large gaps. A long geodesic that contains the window of all
positions, with a walk that returns far from it, gives a `Frame`.
-/

namespace Et0l.JunctionB

open Et0l.Families Et0l.Edge Et0l.Junction Et0l.CaseB

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G}

/-! ## Positions -/

theorem ln_zero (Λ : ℤ → G) (κ : ℤ) : ln Λ κ 0 = 1 := by simp [ln]

theorem ln_steps {Λ : ℤ → G} {μ : ℕ} (h : Steps φ Λ μ) (κ : ℤ) : Steps φ (ln Λ κ) μ := fun m => by
  unfold ln; rw [dst_mul, ← add_assoc]; exact h _

theorem ln_qg {Λ : ℤ → G} {C : ℕ} (h : Qg φ Λ Set.univ C) (κ : ℤ) :
    Qg φ (ln Λ κ) Set.univ C := fun m _ m' _ => by
  unfold ln; rw [dst_mul]
  have := h (κ + m) trivial (κ + m') trivial
  rwa [add_sub_add_left_eq_sub] at this

/-- Equal windows give equal sets in a ball. -/
theorem agree_ln (hφ : IsSymmGen φ) {Λ : ℤ → G} {μ C m W : ℕ} {κ κ' : ℤ} (hs : Steps φ Λ μ)
    (hq : Qg φ Λ Set.univ C) (hW : C * (m + 2 * μ + 1) + 1 ≤ W)
    (h : ∀ j : ℤ, |j| ≤ W → ln Λ κ j = ln Λ κ' j) {I : Set ℤ} {g : G} (hg : dst φ 1 g ≤ m) :
    g ∈ Seg hφ (ln Λ κ) I ↔ g ∈ Seg hφ (ln Λ κ') I := by
  have key : ∀ κ κ' : ℤ, (∀ j : ℤ, |j| ≤ W → ln Λ κ j = ln Λ κ' j) →
      g ∈ Seg hφ (ln Λ κ) I → g ∈ Seg hφ (ln Λ κ') I := by
    rintro κ κ' h ⟨j, hj, hgj⟩
    have h1 := (ln_qg hq κ).gap' hφ (ln_steps hs κ) (m' := 0) (r := m) trivial trivial
      hgj (by rw [ln_zero]; exact hg)
    refine ⟨j, hj, ?_⟩
    rwa [← sg_congr hφ (h j (abs_le.2 ⟨by omega, by omega⟩))
      (h (j + 1) (abs_le.2 ⟨by omega, by omega⟩))]
  exact ⟨key κ κ' h, key κ' κ fun j hj => (h j hj).symm⟩

/-- Positions with given windows and large gaps. -/
theorem exists_positions {Λ : ℤ → G} (hrec : ∀ (n : ℕ) (i : ℤ), ∃ g : ℕ, ∀ k : ℤ, ∃ k',
    k ≤ k' ∧ k' ≤ k + g ∧ ∀ j : ℤ, |j| ≤ n → ln Λ k' j = ln Λ i j) {d : ℕ} (W : Fin d → ℕ)
    (i₀ : Fin d → ℤ) (Γ : ℕ) : ∃ κ : Fin d → ℤ, (∀ p q, p < q → κ p + Γ ≤ κ q) ∧
      ∀ p, ∀ j : ℤ, |j| ≤ W p → ln Λ (κ p) j = ln Λ (i₀ p) j := by
  choose g hg using fun p => hrec (W p) (i₀ p)
  set M : ℕ := ∑ p, g p with hM
  choose κ h1 h2 h3 using fun p : Fin d => hg p ((p : ℤ) * (M + Γ))
  refine ⟨κ, fun p q hpq => ?_, h3⟩
  have h4 : g p ≤ M := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  have h5 := h2 p
  have h6 := h1 q
  have h7 : ((p : ℤ) + 1) * (M + Γ) ≤ (q : ℤ) * (M + Γ) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hpq) (by positivity)
  rw [add_mul, one_mul] at h7
  omega

/-! ## Words of `J` as maps -/

variable {J : Subgroup G} {m : ℕ} {σ : Fin m → J}

/-- The prefixes of a word of `J`, moved by `x`. -/
def pre (σ : Fin m → J) (x : J) (w : List (Fin m)) (s : ℤ) (i : ℤ) : G :=
  ((x * eval σ (w.take (i + s).toNat) : J) : G)

theorem pre_steps {μ : ℕ} (hμ : ∀ a, wlen φ (σ a : G) ≤ μ) (x : J)
    (w : List (Fin m)) (s : ℤ) : Steps φ (pre σ x w s) μ := by
  intro i
  have e : (pre σ x w s i)⁻¹ * pre σ x w s (i + 1) = 1 ∨
      ∃ a, (pre σ x w s i)⁻¹ * pre σ x w s (i + 1) = (σ a : G) := by
    unfold pre
    by_cases h : 0 ≤ i + s
    · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le h
      rw [show i + 1 + s = ((j + 1 : ℕ) : ℤ) by push_cast; omega, hj, Int.toNat_natCast,
        Int.toNat_natCast]
      by_cases hl : j < w.length
      · right
        refine ⟨w[j], ?_⟩
        rw [List.take_succ_eq_append_getElem hl, eval_append]
        simp [eval, mul_assoc]
      · left
        rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        simp
    · left
      rw [show (i + s).toNat = 0 by omega, show (i + 1 + s).toNat = 0 by omega]
      simp
  unfold dst
  rcases e with e | ⟨a, e⟩
  · rw [e, wlen_one]; exact Nat.zero_le _
  · rw [e]; exact hμ a

theorem pre_qg {C : ℕ} (hσ : IsSymmGen σ) (hC : ∀ h : J, wlen σ h ≤ C * (wlen φ (h : G) + 1))
    (hφ : IsSymmGen φ) (x : J) {w : List (Fin m)} (hw : Geod σ w) (s : ℤ) :
    Qg φ (pre σ x w s) (Set.Icc (-s) (w.length - s)) C := by
  have key : ∀ i j : ℤ, -s ≤ i → i ≤ j → j ≤ w.length - s →
      (i - j).natAbs ≤ C * (dst φ (pre σ x w s i) (pre σ x w s j) + 1) := by
    intro i j h1 h2 h3
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ i + s by omega)
    obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ j + s by omega)
    have h4 : w = w.take a ++ (w.take b).drop a ++ w.drop b := by
      conv_lhs => rw [← List.take_append_drop b w, ← List.take_append_drop a (w.take b),
        List.take_take, min_eq_left (by omega : a ≤ b)]
    have h5 : Geod σ ((w.take b).drop a) := Geod.mid hσ (by rwa [← h4])
    have h6 : eval σ (w.take b) = eval σ (w.take a) * eval σ ((w.take b).drop a) := by
      rw [← eval_append]
      conv_lhs => rw [← List.take_append_drop a (w.take b), List.take_take,
        min_eq_left (by omega : a ≤ b)]
    have h7 := hC (eval σ ((w.take b).drop a))
    unfold Geod at h5
    rw [← h5, List.length_drop, List.length_take, min_eq_left (by omega)] at h7
    have h8 : (pre σ x w s i)⁻¹ * pre σ x w s j = ((eval σ ((w.take b).drop a) : J) : G) := by
      unfold pre
      rw [ha, hb, Int.toNat_natCast, Int.toNat_natCast, h6]
      simp [mul_assoc]
    unfold dst
    rw [h8]
    omega
  intro i hi j hj
  rcases le_total i j with h | h
  · exact key i j hi.1 h hj.2
  · rw [dst_comm hφ, show (i - j).natAbs = (j - i).natAbs by omega]
    exact key j i hj.1 h hi.2

/-! ## The line in `G` -/

theorem line_steps {μ : ℕ} {Λ : ℤ → J} (hμ : ∀ a, wlen φ (σ a : G) ≤ μ) (hΛ : Line φ J σ Λ) :
    Steps φ (fun i => (Λ i : G)) μ := fun i => by
  obtain ⟨a, ha⟩ := hΛ.step i
  simp only [dst, ha]
  simpa using hμ a

theorem line_qg {C : ℕ} {Λ : ℤ → J} (hC : ∀ h : J, wlen σ h ≤ C * (wlen φ (h : G) + 1))
    (hΛ : Line φ J σ Λ) : Qg φ (fun i => (Λ i : G)) Set.univ C := fun i _ j _ => by
  have h1 := hC ((Λ i)⁻¹ * Λ j)
  rw [hΛ.geod] at h1
  rw [show (i - j).natAbs = (j - i).natAbs by omega]
  exact h1

theorem line_recur {Λ : ℤ → J} (hΛ : Line φ J σ Λ) (n : ℕ) (i : ℤ) : ∃ g : ℕ, ∀ k : ℤ, ∃ k',
    k ≤ k' ∧ k' ≤ k + g ∧ ∀ j : ℤ, |j| ≤ n →
      ln (fun i => (Λ i : G)) k' j = ln (fun i => (Λ i : G)) i j := by
  obtain ⟨g, hg⟩ := hΛ.recur n i
  refine ⟨g, fun k => ?_⟩
  obtain ⟨k', h1, h2, h3⟩ := hg k
  exact ⟨k', h1, h2, fun j hj => by simpa [ln] using congrArg Subtype.val (h3 j hj)⟩

/-- The window and the return walk. -/
theorem exists_frame (hφ : IsSymmGen φ) (hσ : IsSymmGen σ) {μ C : ℕ} {Λ : ℤ → J}
    (hμ : ∀ a, wlen φ (σ a : G) ≤ μ) (hC : ∀ h : J, wlen σ h ≤ C * (wlen φ (h : G) + 1))
    (hΛ : Line φ J σ Λ) {D A B T Rm : ℕ} (ρ : ℕ) {κ : Fin (D + 2) → ℤ}
    (gaps : Gaps (2 * A + B + 2) κ) (hA : C * (T + 2 * μ + 1) < A)
    (hB : C * (Rm + 2 * μ + 1) ≤ B) :
    ∃ (n len : ℕ) (lo hi : ℤ) (P W : ℤ → G),
      Frame φ J D A B n T Rm μ C len lo hi (fun i => (Λ i : G)) P W κ ∧
      ∀ i : ℤ, 0 ≤ i → i ≤ len → ∀ m : ℤ, -(n : ℤ) ≤ m → m ≤ n → ρ ≤ dst φ (W i) (Λ m) := by
  set n : ℕ := (∑ p, (κ p).natAbs) + A + B + 2 with hn
  have hκ : ∀ p, (κ p).natAbs + A + B + 2 ≤ n := fun p => by
    have := Finset.single_le_sum (f := fun p => (κ p).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ p)
    omega
  obtain ⟨w, w', a, y, h1, h2, h3, h4, h5⟩ := hΛ.detour n ρ
  refine ⟨n, w'.length, -((n + a : ℕ) : ℤ), w.length - ((n + a : ℕ) : ℤ),
    pre σ y⁻¹ w ((n + a : ℕ) : ℤ), pre σ y⁻¹ w' 0, ⟨line_steps hμ hΛ, pre_steps hμ _ _ _,
      pre_steps hμ _ _ _, line_qg hC hΛ, pre_qg hσ hC hφ _ h1 _, fun m => (Λ m).2,
      fun m => Subtype.property _, fun m => Subtype.property _, ?_, by omega, by omega, ?_, ?_,
      gaps, fun p => ?_, fun p => ?_, hA, hB⟩, ?_⟩
  · intro m hm hm'
    have h6 := h4 (m + n).toNat (by omega)
    unfold pre
    rw [show (m + ((n + a : ℕ) : ℤ)).toNat = a + (m + n).toNat by omega, h6,
      show (((m + n).toNat : ℕ) : ℤ) - n = m by omega, inv_mul_cancel_left]
  · unfold pre; simp
  · unfold pre; simp [h2]
  · have := hκ p; omega
  · have := hκ p; omega
  · intro i hi hi' m hm hm'
    have h6 := h5 i.toNat (by omega) (m + n).toNat (by omega)
    rw [show (((m + n).toNat : ℕ) : ℤ) - n = m by omega] at h6
    unfold pre dst
    simpa [mul_assoc] using h6

/-- The connections are bounded. -/
theorem Frame.bounded (hφ : IsSymmGen φ) {D A B n T Rm μ C len : ℕ} {lo hi : ℤ} {Λ P W : ℤ → G}
    {κ : Fin (D + 2) → ℤ} (F : Frame φ J D A B n T Rm μ C len lo hi Λ P W κ) :
    ∃ Q, ∀ q, ∀ g ∈ Psi hφ A len lo hi P W κ q, dst φ 1 g ≤ Q := by
  refine ⟨dst φ 1 (P lo) + (hi - lo).toNat * μ + len * μ + μ, ?_⟩
  rintro q g (⟨m, hm, hg⟩ | ⟨-, m, ⟨h1, h2⟩, hg⟩)
  · have h3 := Iq_sub F hm
    have h4 := (F.sP.dst_abs hφ lo m).trans (Nat.mul_le_mul_right μ
      (by omega : (lo - m).natAbs ≤ (hi - lo).toNat))
    have := sg_near hφ F.sP hg
    have := dst_tri hφ 1 (P lo) (P m)
    have := dst_tri hφ 1 (P m) g
    omega
  · have h4 := (F.sW.dst_abs hφ 0 m).trans (Nat.mul_le_mul_right μ
      (by omega : (0 - m).natAbs ≤ len))
    rw [F.W0] at h4
    have := sg_near hφ F.sW hg
    have := dst_tri hφ 1 (P lo) (W m)
    have := dst_tri hφ 1 (W m) g
    omega

end Et0l.JunctionB

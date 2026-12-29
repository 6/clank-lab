import Et0l.Geometry.Families

/-!
# Balls and word length
-/

namespace Et0l.Families

open Pointwise

variable {G : Type} [Group G] {q : ℕ} {φ : Fin q → G}

theorem wlen_le_of_eval {A : Type*} {φ : A → G} (w : List A) : wlen φ (eval φ w) ≤ w.length :=
  Nat.sInf_le ⟨w, rfl, rfl⟩

theorem eval_append {A : Type*} (φ : A → G) (v w : List A) :
    eval φ (v ++ w) = eval φ v * eval φ w := by
  simp [eval]

theorem eval_inv (hφ : IsSymmGen φ) (w : List (Fin q)) :
    ∃ v : List (Fin q), v.length = w.length ∧ eval φ v = (eval φ w)⁻¹ := by
  induction w with
  | nil => exact ⟨[], rfl, by simp [eval]⟩
  | cons c w ih =>
    obtain ⟨v, hv, hv'⟩ := ih
    obtain ⟨b, hb⟩ := hφ.symm c
    refine ⟨v ++ [b], by simp [hv], ?_⟩
    rw [eval_append, hv']
    simp [eval, hb]

theorem exists_word (hφ : IsSymmGen φ) (g : G) : ∃ w : List (Fin q), eval φ w = g := by
  have hg : g ∈ Subgroup.closure (Set.range φ) := by rw [hφ.gen]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx => obtain ⟨c, rfl⟩ := hx; exact ⟨[c], by simp [eval]⟩
  | one => exact ⟨[], rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨v, rfl⟩ := hx; obtain ⟨w, rfl⟩ := hy
    exact ⟨v ++ w, eval_append _ _ _⟩
  | inv x _ hx =>
    obtain ⟨v, rfl⟩ := hx
    obtain ⟨w, _, hw⟩ := eval_inv hφ v
    exact ⟨w, hw⟩

theorem wlen_spec (hφ : IsSymmGen φ) (g : G) :
    ∃ w : List (Fin q), w.length = wlen φ g ∧ eval φ w = g :=
  Nat.sInf_mem (s := {k | ∃ w : List (Fin q), w.length = k ∧ eval φ w = g})
    (by obtain ⟨w, hw⟩ := exists_word hφ g; exact ⟨_, w, rfl, hw⟩)

theorem wlen_one (φ : Fin q → G) : wlen φ (1 : G) = 0 :=
  Nat.le_zero.1 (wlen_le_of_eval (φ := φ) [])

theorem wlen_mul (hφ : IsSymmGen φ) (g h : G) : wlen φ (g * h) ≤ wlen φ g + wlen φ h := by
  obtain ⟨v, hv, hv'⟩ := wlen_spec hφ g
  obtain ⟨w, hw, hw'⟩ := wlen_spec hφ h
  have := wlen_le_of_eval (φ := φ) (v ++ w)
  rw [eval_append, hv', hw', List.length_append, hv, hw] at this
  exact this

theorem wlen_inv_le (hφ : IsSymmGen φ) (g : G) : wlen φ g⁻¹ ≤ wlen φ g := by
  obtain ⟨v, hv, hv'⟩ := wlen_spec hφ g
  obtain ⟨w, hw, hw'⟩ := eval_inv hφ v
  have := wlen_le_of_eval (φ := φ) w
  rwa [hw', hv', hw, hv] at this

theorem wlen_inv (hφ : IsSymmGen φ) (g : G) : wlen φ g⁻¹ = wlen φ g :=
  le_antisymm (wlen_inv_le hφ g) (by simpa using wlen_inv_le hφ g⁻¹)

open Classical in
/-- The ball of radius `r` as a finite set. -/
noncomputable def ball (φ : Fin q → G) : ℕ → Finset G
  | 0 => {1}
  | r + 1 => ((Finset.univ : Finset (Option (Fin q))) ×ˢ ball φ r).image
      fun x => x.1.elim 1 φ * x.2

theorem card_ball_le (φ : Fin q → G) (r : ℕ) : (ball φ r).card ≤ (q + 1) ^ r := by
  classical
  induction r with
  | zero => simp [ball]
  | succ r ih =>
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, pow_succ, mul_comm]
    simpa using Nat.mul_le_mul_right (q + 1) ih

theorem mem_ball (hφ : IsSymmGen φ) {r : ℕ} {g : G} : g ∈ ball φ r ↔ wlen φ g ≤ r := by
  classical
  constructor
  · intro h
    induction r generalizing g with
    | zero => rw [ball, Finset.mem_singleton] at h; simp [h, wlen_one]
    | succ r ih =>
      simp only [ball, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
        Prod.exists] at h
      obtain ⟨o, g', h', rfl⟩ := h
      refine (wlen_mul hφ _ _).trans ?_
      have h1 := ih h'
      have h2 : wlen φ (o.elim 1 φ) ≤ 1 := by
        cases o with
        | none => simp [wlen_one]
        | some c => simpa [eval] using wlen_le_of_eval (φ := φ) [c]
      omega
  · intro h
    obtain ⟨w, hw, rfl⟩ := wlen_spec hφ g
    rw [← hw] at h
    clear hw
    induction r generalizing w with
    | zero => simp [List.length_eq_zero_iff.1 (Nat.le_zero.1 h), ball, eval]
    | succ r ih =>
      simp only [ball, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
        Prod.exists]
      cases w with
      | nil => exact ⟨none, 1, by simpa [eval] using ih [] (by simp), by simp [eval]⟩
      | cons c w =>
        exact ⟨some c, eval φ w, ih w (by simpa using h), by simp [eval]⟩

theorem ball_mono (hφ : IsSymmGen φ) : Monotone (ball φ) := fun _ _ h _ hg =>
  (mem_ball hφ).2 (((mem_ball hφ).1 hg).trans h)

theorem one_mem_ball (hφ : IsSymmGen φ) (r : ℕ) : (1 : G) ∈ ball φ r :=
  (mem_ball hφ).2 (by simp [wlen_one])

theorem card_ball_pos (hφ : IsSymmGen φ) (r : ℕ) : 0 < (ball φ r).card :=
  Finset.card_pos.2 ⟨1, one_mem_ball hφ r⟩

theorem fg_of_symmGen (hφ : IsSymmGen φ) : Group.FG G :=
  Group.fg_iff.2 ⟨Set.range φ, hφ.gen, Set.finite_range φ⟩

/-- Doubling the radius multiplies the size of balls by any given factor in the end. -/
theorem ball_double (hD : DoublingInput) (hφ : IsSymmGen φ) (hn : ¬ Group.IsVirtuallyNilpotent G)
    (K : ℕ) : ∃ r₀, ∀ r, r₀ ≤ r → K * (ball φ r).card ≤ (ball φ (2 * r)).card := by
  by_contra hcon
  push Not at hcon
  choose f hf hf' using hcon
  have := fg_of_symmGen hφ
  let u : ℕ → ℕ := fun n => Nat.rec (f 0) (fun _ x => f (x + 1)) n
  have hu : ∀ n, u n + 1 ≤ u (n + 1) := fun n => hf (u n + 1)
  have hmono : StrictMono u := strictMono_nat_of_lt_succ hu
  have hb : ∀ n, (ball φ (2 * u n)).card < K * (ball φ (u n)).card := by
    intro n
    cases n with
    | zero => exact hf' 0
    | succ n => exact hf' (u n + 1)
  refine hn (hD G (K + 1 : ℕ) (by simp) (fun n => (ball φ (u n) : Set G))
    (fun n => Finset.finite_toSet _) ?_ ?_ ?_)
  · intro m n h
    exact Finset.coe_subset.2 (ball_mono hφ (hmono.monotone h))
  · intro g
    exact ⟨wlen φ g, Finset.mem_coe.2 ((mem_ball hφ).2 (hmono.id_le _))⟩
  · intro n
    have h1 : ((ball φ (u n) : Set G) * (ball φ (u n) : Set G)) ⊆ (ball φ (2 * u n) : Set G) := by
      rintro _ ⟨x, hx, y, hy, rfl⟩
      have hx' := (mem_ball hφ).1 (Finset.mem_coe.1 hx)
      have hy' := (mem_ball hφ).1 (Finset.mem_coe.1 hy)
      refine Finset.mem_coe.2 ((mem_ball hφ).2 ((wlen_mul hφ x y).trans ?_))
      omega
    have h2 := Set.ncard_le_ncard h1 (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h2
    simp only [Set.ncard_coe_finset]
    have h3 := hb n
    have h4 : ((ball φ (u n) : Set G) * (ball φ (u n) : Set G)).ncard ≤
        (K + 1) * (ball φ (u n)).card := by nlinarith
    exact_mod_cast h4

/-- Balls of radius `n ^ 2` are larger than balls of radius `n` by more than any power. -/
theorem ball_sq (hD : DoublingInput) (hφ : IsSymmGen φ) (hn : ¬ Group.IsVirtuallyNilpotent G)
    (Q : ℕ) : ∃ n₀, ∀ n, n₀ ≤ n → n ^ Q * (ball φ n).card ≤ 2 ^ Q * (ball φ (n ^ 2)).card := by
  obtain ⟨r₀, hr⟩ := ball_double hD hφ hn (2 ^ Q)
  refine ⟨r₀ + 1, fun n hn => ?_⟩
  have key : ∀ j, (2 ^ Q) ^ j * (ball φ n).card ≤ (ball φ (2 ^ j * n)).card := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : r₀ ≤ 2 ^ j * n := by
        have := Nat.one_le_two_pow (n := j)
        nlinarith
      have h2 := hr _ h1
      calc (2 ^ Q) ^ (j + 1) * (ball φ n).card = 2 ^ Q * ((2 ^ Q) ^ j * (ball φ n).card) := by ring
        _ ≤ 2 ^ Q * (ball φ (2 ^ j * n)).card := Nat.mul_le_mul_left _ ih
        _ ≤ _ := h2
        _ = _ := by congr 2; ring
  have h0 : n ≠ 0 := by omega
  have h1 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 h0
  have h2 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h3 : n ^ Q ≤ 2 ^ Q * (2 ^ Q) ^ Nat.log 2 n := by
    calc n ^ Q ≤ (2 ^ (Nat.log 2 n + 1)) ^ Q := Nat.pow_le_pow_left h2.le Q
      _ = _ := by rw [← pow_succ', ← pow_mul, ← pow_mul]; ring_nf
  calc n ^ Q * (ball φ n).card ≤ 2 ^ Q * (2 ^ Q) ^ Nat.log 2 n * (ball φ n).card :=
        Nat.mul_le_mul_right _ h3
    _ = 2 ^ Q * ((2 ^ Q) ^ Nat.log 2 n * (ball φ n).card) := by ring
    _ ≤ 2 ^ Q * (ball φ (2 ^ Nat.log 2 n * n)).card := Nat.mul_le_mul_left _ (key _)
    _ ≤ _ := Nat.mul_le_mul_left _ (Finset.card_le_card (ball_mono hφ (by nlinarith)))

end Et0l.Families

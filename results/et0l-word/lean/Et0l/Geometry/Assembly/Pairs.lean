import Et0l.Geometry.Assembly.Joints

/-!
# The two tracks of an edge, with symmetric ends

`Edge.Statement` orders the two ends by the time of their choice. Here the ends are `false` for the
upper vertex and `true` for the lower one.
-/

namespace Et0l.Assembly

open Et0l.Families Et0l.Edge

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G} {P : ℕ}

/-- The two tracks of an edge, for ends in any order. The number `s₀` is the smaller width. -/
structure Trk (φ : Fin k → G) (n t Rg s₀ : ℕ) (s R : Bool → ℕ) (D : Bool → Bool → Set G)
    (y : Bool → G) (u : Bool → ℕ → G) (σ : Bool → Bool) (T : Bool → Set G) : Prop where
  finite : ∀ τ, (T τ).Finite
  link : ∀ τ, ∃ a : Bool → G, ∀ v, (a v ∈ D v (xor (σ v) τ) ∧ dst φ 1 (a v) ≤ R v) ∧
    Link (cay φ) (T τ) (y v * a v) (y (!v) * a (!v))
  tube : ∀ τ, ∀ g ∈ T τ, ∃ v, ∃ i ≤ n, dst φ (y v * u v i) g ≤ Rg
  tube_near : ∀ τ v, ∀ g ∈ T τ, dst φ (y v) g ≤ t → ∃ i ≤ n, dst φ (y v * u v i) g ≤ R v
  apart : ∀ g ∈ T false, ∀ h ∈ T true, s₀ < dst φ g h
  apart_near : ∀ v, ∀ g ∈ T false, ∀ h ∈ T true, dst φ (y v) g ≤ t → s v < dst φ g h
  apart_term : ∀ τ v, ∀ g ∈ T τ, dst φ (y v) g ≤ t → ∀ d ∈ D v (xor (σ v) !τ),
    s v < dst φ g (y v * d)

/-- An edge has tracks at all large scales in `N`. -/
def EOK (φ : Fin k → G) (N : Set ℕ) (Rg s₀ : ℕ) (s R : Bool → ℕ) (D : Bool → Bool → Set G)
    (f : Bool → Fam G P) : Prop :=
  ∀ t, ∃ n₀, ∀ n ∈ N, n₀ ≤ n → ∀ (x : Bool → Fin (n ^ P)) (y : Bool → G),
    y false * (f false).U n (x false) n = y true * (f true).U n (x true) n →
    ∃ σ T, Trk φ n t Rg s₀ s R D y (fun v => (f v).U n (x v)) σ T

theorem EOK.mono {N N' : Set ℕ} {Rg s₀ : ℕ} {s R : Bool → ℕ} {D : Bool → Bool → Set G}
    {f : Bool → Fam G P} (hN : N' ⊆ N) (h : EOK φ N Rg s₀ s R D f) :
    EOK φ N' Rg s₀ s R D f := fun t => by
  obtain ⟨n₀, h1⟩ := h t
  exact ⟨n₀, fun n hn => h1 n (hN hn)⟩

theorem Trk.flip {n t Rg s₀ : ℕ} {s R : Bool → ℕ} {D : Bool → Bool → Set G} {y : Bool → G}
    {u : Bool → ℕ → G} {σ : Bool → Bool} {T : Bool → Set G}
    (h : Trk φ n t Rg s₀ (fun v => s (!v)) (fun v => R (!v)) (fun v => D (!v)) (fun v => y (!v))
      (fun v => u (!v)) σ T) : Trk φ n t Rg s₀ s R D y u (fun v => σ (!v)) T where
  finite := h.finite
  link τ := by
    obtain ⟨a, ha⟩ := h.link τ
    exact ⟨fun v => a (!v), fun v => by simpa using ha (!v)⟩
  tube τ g hg := by
    obtain ⟨v, h1⟩ := h.tube τ g hg
    exact ⟨!v, h1⟩
  tube_near τ v g hg := by simpa using h.tube_near τ (!v) g hg
  apart := h.apart
  apart_near v := by simpa using h.apart_near (!v)
  apart_term τ v := by simpa using h.apart_term τ (!v)

theorem EOK.flip {N : Set ℕ} {Rg s₀ : ℕ} {s R : Bool → ℕ} {D : Bool → Bool → Set G}
    {f : Bool → Fam G P} (h : EOK φ N Rg s₀ (fun v => s (!v)) (fun v => R (!v)) (fun v => D (!v))
      (fun v => f (!v))) : EOK φ N Rg s₀ s R D f := fun t => by
  obtain ⟨n₀, h1⟩ := h t
  refine ⟨n₀, fun n hn hn' x y hy => ?_⟩
  obtain ⟨σ, T, h2⟩ := h1 n hn hn' (fun v => x (!v)) (fun v => y (!v)) hy.symm
  exact ⟨_, T, h2.flip⟩

theorem trk_of_tracks {n t Rg : ℕ} {β : Bool → Bd} {R : Bool → ℕ}
    {D : Bool → Bool → Set G} {y : Bool → G} {u : Bool → ℕ → G} {σ : Bool → Bool}
    {T : Bool → Set G} (h : Tracks φ n t Rg β R D y u σ T) :
    Trk φ n t Rg (β false).s (fun v => (β v).s) R D y u σ T where
  finite := h.finite
  link τ := by
    obtain ⟨a, h1, h2⟩ := h.link τ
    refine ⟨a, fun v => ⟨h1 v, ?_⟩⟩
    cases v
    exacts [h2, h2.symm]
  tube := h.tube
  tube_near := h.tube_near
  apart := h.apart
  apart_near := h.apart_near
  apart_term := h.apart_term

/-- One and two terms, without inserted elements. -/
theorem exists_two {m : ℕ} {F : Fin m → Fam G P} {N : Set ℕ} (hF : Good φ F N) (ρ : ℕ) :
    ∃ C e : ℕ, ∀ c c', c ≠ c' → ∀ n ∈ N, ∀ x x', ∀ i j i' j', i ≤ j → j ≤ n → i' ≤ j' → j' ≤ n →
      ∀ b₀ b₁ b₂, wlen φ b₀ ≤ ρ → wlen φ b₁ ≤ ρ → wlen φ b₂ ≤ ρ →
      max (j - i) (j' - i') ≤ C * (wlen φ (b₀ * (((F c).U n x i)⁻¹ * (F c).U n x j) * b₁ *
        (((F c').U n x' j')⁻¹ * (F c').U n x' i') * b₂) + 1) ^ e ∧
      max (j - i) (j' - i') ≤ C * (wlen φ (b₀ * (((F c).U n x j)⁻¹ * (F c).U n x i) * b₁ *
        (((F c').U n x' i')⁻¹ * (F c').U n x' j') * b₂) + 1) ^ e := by
  obtain ⟨e, he⟩ := hF.long
  obtain ⟨C, hC⟩ := he ρ
  refine ⟨C, e, fun c c' hc n hn x x' i j i' j' h1 h2 h3 h4 b₀ b₁ b₂ hb0 hb1 hb2 => ⟨?_, ?_⟩⟩
  · exact hC [c, c'] hc _ _ ⟨b₀, _, _, j - i, j' - i', hb0, ⟨n, hn, x, i, j, h1, h2, rfl, Or.inl rfl⟩,
      ⟨b₁, _, b₂, j' - i', 0, hb1, ⟨n, hn, x', i', j', h3, h4, rfl, Or.inr rfl⟩, ⟨rfl, hb2⟩,
        by simp, rfl⟩, rfl, by group⟩
  · exact hC [c, c'] hc _ _ ⟨b₀, _, _, j - i, j' - i', hb0, ⟨n, hn, x, i, j, h1, h2, rfl, Or.inr rfl⟩,
      ⟨b₁, _, b₂, j' - i', 0, hb1, ⟨n, hn, x', i', j', h3, h4, rfl, Or.inl rfl⟩, ⟨rfl, hb2⟩,
        by simp, rfl⟩, rfl, by group⟩

/-- The function `κ` of an edge: the halves of the two ends are close to each other only near the
point where they meet. -/
theorem exists_kappa {m : ℕ} {F : Fin m → Fam G P} {N : Set ℕ} (hF : Good φ F N) :
    ∃ κ : ℕ → ℕ, ∀ c c', c ≠ c' → ∀ n ∈ N, ∀ x x' (y y' : G),
      y * (F c).U n x n = y' * (F c').U n x' n → ∀ r, ∀ a ≤ n, ∀ b ≤ n,
      dst φ (y * (F c).U n x a) (y' * (F c').U n x' b) ≤ r → (n - a) + (n - b) ≤ κ r := by
  obtain ⟨C, e, h⟩ := exists_two hF 0
  have h1 : wlen φ (1 : G) ≤ 0 := (wlen_one φ).le
  refine ⟨fun r => 2 * (C * (r + 1) ^ e), fun c c' hc n hn x x' y y' hy r a ha b hb hr => ?_⟩
  have h2 := (h c c' hc n hn x x' a n b n ha le_rfl hb le_rfl 1 1 1 h1 h1 h1).1
  have h3 : (1 : G) * (((F c).U n x a)⁻¹ * (F c).U n x n) * 1 *
      (((F c').U n x' n)⁻¹ * (F c').U n x' b) * 1 =
      (y * (F c).U n x a)⁻¹ * (y' * (F c').U n x' b) := by
    have h4 : y = y' * (F c').U n x' n * ((F c).U n x n)⁻¹ := by rw [← hy]; group
    rw [h4]; group
  rw [h3] at h2
  have h5 : C * (wlen φ ((y * (F c).U n x a)⁻¹ * (y' * (F c').U n x' b)) + 1) ^ e ≤
      C * (r + 1) ^ e := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.succ_le_succ hr) e)
  have := h2.trans h5
  simp only
  omega

/-- The two ends of an edge are far from each other at large scales. -/
theorem exists_far {m : ℕ} {F : Fin m → Fam G P} {N : Set ℕ} (hF : Good φ F N) (ρ L : ℕ) :
    ∃ n₀, ∀ n ∈ N, n₀ ≤ n → ∀ c c', c ≠ c' → ∀ x x' (a a' : G), wlen φ a ≤ ρ → wlen φ a'⁻¹ ≤ ρ →
      L < wlen φ (a * (F c).U n x n * ((F c').U n x' n)⁻¹ * a'⁻¹) := by
  obtain ⟨C, e, h⟩ := exists_two hF ρ
  refine ⟨C * (L + 1) ^ e + 1, fun n hn hn' c c' hc x x' a a' ha ha' => ?_⟩
  by_contra hL
  have h2 := (h c c' hc n hn x x' 0 n 0 n (Nat.zero_le _) le_rfl (Nat.zero_le _) le_rfl a 1 a'⁻¹
    ha (by rw [wlen_one]; exact Nat.zero_le _) ha').1
  have h0 : ∀ c x, (F c).U n x 0 = 1 := fun c x => by simp [Fam.U]
  rw [h0, h0] at h2
  simp only [inv_one, one_mul, mul_one] at h2
  have h5 : C * (wlen φ (a * (F c).U n x n * ((F c').U n x' n)⁻¹ * a'⁻¹) + 1) ^ e ≤
      C * (L + 1) ^ e :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.succ_le_succ (not_lt.1 hL)) e)
  omega

/-- The condition `near` of `Families`. -/
theorem exists_near (hφ : IsSymmGen φ) {m : ℕ} {F : Fin m → Fam G P} {N : Set ℕ}
    (hF : Good φ F N) {l A : ℕ} (hl : ∀ c, ∀ n ∈ N, ∀ x, ∀ i, wlen φ ((F c).U n x i) ≤ l * i)
    (ρ : ℕ) :
    ∃ t, ∀ c c', c ≠ c' → ∀ n ∈ N, ∀ x x' (a a' : G), wlen φ a ≤ A → wlen φ a' ≤ A →
      ∀ i ≤ n, ∀ i' ≤ n, ∀ b b', wlen φ b ≤ ρ → wlen φ b' ≤ ρ →
      wlen φ ((a * (F c).U n x i * b)⁻¹ * (a' * (F c').U n x' i' * b')) ≤ ρ →
      wlen φ (a * (F c).U n x i * b) ≤ t ∧ wlen φ (a' * (F c').U n x' i' * b') ≤ t := by
  obtain ⟨C, e, h⟩ := exists_two hF (2 * A + ρ)
  refine ⟨A + l * (C * (ρ + 1) ^ e) + ρ, fun c c' hc n hn x x' a a' ha ha' i hi i' hi' b b' hb hb'
    hr => ?_⟩
  have h2 := (h c c' hc n hn x x' 0 i 0 i' (Nat.zero_le _) hi (Nat.zero_le _) hi' b⁻¹ (a⁻¹ * a') b'
    (by rw [wlen_inv hφ]; omega)
    (by have := wlen_mul hφ a⁻¹ a'; rw [wlen_inv hφ a] at this; omega) (by omega)).2
  have h0 : ∀ c x, (F c).U n x 0 = 1 := fun c x => by simp [Fam.U]
  rw [h0, h0] at h2
  have h3 : b⁻¹ * (((F c).U n x i)⁻¹ * 1) * (a⁻¹ * a') * (1⁻¹ * (F c').U n x' i') * b' =
      (a * (F c).U n x i * b)⁻¹ * (a' * (F c').U n x' i' * b') := by group
  rw [h3] at h2
  have h5 : C * (wlen φ ((a * (F c).U n x i * b)⁻¹ * (a' * (F c').U n x' i' * b')) + 1) ^ e ≤
      C * (ρ + 1) ^ e := Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.succ_le_succ hr) e)
  have key : ∀ (c : Fin m) (x : Fin (n ^ P)) (i : ℕ) (a b : G), i ≤ C * (ρ + 1) ^ e →
      wlen φ a ≤ A → wlen φ b ≤ ρ →
      wlen φ (a * (F c).U n x i * b) ≤ A + l * (C * (ρ + 1) ^ e) + ρ := fun c x i a b h6 h7 h8 => by
    have := wlen_mul hφ (a * (F c).U n x i) b
    have := wlen_mul hφ a ((F c).U n x i)
    have := hl c n hn x i
    have := Nat.mul_le_mul_left l h6
    omega
  exact ⟨key c x i a b (by omega) ha hb, key c' x' i' a' b' (by omega) ha' hb'⟩

/-- Prefixes of the words of finitely many families have at most linear length. -/
theorem exists_step (hφ : IsSymmGen φ) (F : ℕ → Fam G P) (m : ℕ) :
    ∃ l, ∀ c < m, ∀ n x i, wlen φ ((F c).U n x i) ≤ l * i := by
  have one : ∀ c, ∃ l, ∀ n x i, wlen φ ((F c).U n x i) ≤ l * i := fun c => by
    refine ⟨∑ r, wlen φ ((F c).st r), fun n x i => ?_⟩
    induction i with
    | zero => simp [Fam.U, wlen_one]
    | succ i ih =>
      have h1 : (F c).U n x (i + 1) = (F c).U n x i * (F c).st ((F c).w n x i) := by
        simp [Fam.U, List.range_succ]
      have h2 := Finset.single_le_sum (f := fun r => wlen φ ((F c).st r))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ ((F c).w n x i))
      have h3 := wlen_mul hφ ((F c).U n x i) ((F c).st ((F c).w n x i))
      rw [h1, Nat.mul_succ]
      omega
  choose l hl using one
  refine ⟨∑ c ∈ Finset.range m, l c, fun c hc n x i => (hl c n x i).trans ?_⟩
  exact Nat.mul_le_mul_right i (Finset.single_le_sum (f := l) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.2 hc))

end Et0l.Assembly

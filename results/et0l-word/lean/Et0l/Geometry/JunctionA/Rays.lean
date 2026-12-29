import Et0l.Geometry.JunctionA.Walks

/-!
# Junctions in Case A: rays

The infinite words of the families give rays. Two different rays diverge, and so does one ray from
itself. The bounds come from the comparison properties of the families.
-/

namespace Et0l.JunctionA

open Et0l.Families Et0l.Edge

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G}

/-- Rays from `1` that diverge. -/
structure Rays {ι : Type} (φ : Fin k → G) (ω : ι → ℕ → G) : Prop where
  zero : ∀ j, ω j 0 = 1
  step : ∀ j i, dst φ (ω j i) (ω j (i + 1)) ≤ 1
  self : ∀ r, ∃ C, ∀ j i i', dst φ (ω j i) (ω j i') ≤ r → i' ≤ i + C
  sep : ∀ r, ∃ C, ∀ j j', j ≠ j' → ∀ i i', dst φ (ω j i) (ω j' i') ≤ r → i ≤ C

variable {ι κ : Type} {ω : ι → ℕ → G}

theorem Rays.comp (h : Rays φ ω) {f : κ → ι} (hf : Function.Injective f) :
    Rays φ fun j => ω (f j) where
  zero _ := h.zero _
  step _ _ := h.step _ _
  self r := by obtain ⟨C, hC⟩ := h.self r; exact ⟨C, fun _ _ _ => hC _ _ _⟩
  sep r := by obtain ⟨C, hC⟩ := h.sep r; exact ⟨C, fun _ _ hj => hC _ _ (hf.ne hj)⟩

theorem Rays.dst_le (hφ : IsSymmGen φ) (h : Rays φ ω) (j : ι) (i l : ℕ) :
    dst φ (ω j i) (ω j (i + l)) ≤ l := by
  induction l with
  | zero => simp [dst_self]
  | succ l ih =>
    have := dst_tri hφ (ω j i) (ω j (i + l)) (ω j (i + (l + 1)))
    have := h.step j (i + l)
    rw [add_assoc] at this
    omega

theorem Rays.norm_le (hφ : IsSymmGen φ) (h : Rays φ ω) (j : ι) (i : ℕ) :
    dst φ 1 (ω j i) ≤ i := by
  have := h.dst_le hφ j 0 i
  rwa [h.zero, zero_add] at this

/-- Points of a ball have bounded index. -/
theorem Rays.index (h : Rays φ ω) (r : ℕ) : ∃ C, ∀ j i, dst φ 1 (ω j i) ≤ r → i ≤ C := by
  obtain ⟨C, hC⟩ := h.self r
  exact ⟨C, fun j i hi => by simpa using hC j 0 i (by rwa [h.zero])⟩

/-! ## Rays from families -/

/-- The values of the prefixes of a sequence of steps. -/
def val {a : ℕ} (st : Fin a → G) (x : ℕ → Fin a) (i : ℕ) : G :=
  ((List.range i).map fun r => st (x r)).prod

theorem val_zero {a : ℕ} (st : Fin a → G) (x : ℕ → Fin a) : val st x 0 = 1 := by simp [val]

theorem val_succ {a : ℕ} (st : Fin a → G) (x : ℕ → Fin a) (i : ℕ) :
    val st x (i + 1) = val st x i * st (x i) := by simp [val, List.range_succ]

theorem val_congr {a : ℕ} (st : Fin a → G) {x y : ℕ → Fin a} {i : ℕ} (h : ∀ r < i, x r = y r) :
    val st x i = val st y i := by
  unfold val
  congr 1
  exact List.map_congr_left fun r hr => by rw [h r (List.mem_range.1 hr)]

variable {P M : ℕ} {F : Fin M → Fam G P} {N : Set ℕ}

theorem Fam.U_eq (f : Fam G P) (n : ℕ) (x : Fin (n ^ P)) (i : ℕ) :
    f.U n x i = val f.st (f.w n x) i := rfl

/-- One and two terms, without inserted elements. -/
theorem exists_long (hF : Good φ F N) : ∃ C e : ℕ,
    (∀ c, ∀ n ∈ N, ∀ x, ∀ i i', i ≤ i' → i' ≤ n →
      i' - i ≤ C * (dst φ ((F c).U n x i) ((F c).U n x i') + 1) ^ e) ∧
    (∀ c c', c ≠ c' → ∀ n ∈ N, ∀ x x', ∀ i ≤ n, ∀ i' ≤ n,
      i ≤ C * (dst φ ((F c).U n x i) ((F c').U n x' i') + 1) ^ e) := by
  obtain ⟨e, he⟩ := hF.long
  obtain ⟨C, hC⟩ := he 0
  have h1 : wlen φ (1 : G) ≤ 0 := (wlen_one φ).le
  refine ⟨C, e, fun c n hn x i i' h h' => ?_, fun c c' hc n hn x x' i hi i' hi' => ?_⟩
  · refine hC [c] trivial _ _ ⟨1, _, 1, i' - i, 0, h1, ⟨n, hn, x, i, i', h, h', rfl, Or.inl rfl⟩,
      ⟨rfl, h1⟩, by simp, by simp⟩
  · refine (le_max_left i i').trans (hC [c, c'] hc _ _
      ⟨1, ((F c).U n x i)⁻¹ * (F c).U n x 0, (F c').U n x' i', i, i', h1,
        ⟨n, hn, x, 0, i, Nat.zero_le _, hi, rfl, Or.inr rfl⟩,
        ⟨1, _, 1, i', 0, h1, ⟨n, hn, x', 0, i', Nat.zero_le _, hi', rfl, Or.inl rfl⟩, ⟨rfl, h1⟩,
          by simp, by simp [Fam.U]⟩, rfl, by simp [Fam.U]⟩)

theorem exists_scale (hN : N.Infinite) (i : ℕ) : ∃ n ∈ N, i ≤ n ∧ Nonempty (Fin (n ^ P)) := by
  obtain ⟨n, hn, h⟩ := hN.exists_gt i
  exact ⟨n, hn, h.le, ⟨⟨0, Nat.pow_pos (by omega)⟩⟩⟩

/-- The infinite words of the families are rays. -/
theorem rays_of_good (hN : N.Infinite) (hF : Good φ F N) {K a : ℕ}
    {st : Fin a → G} (hst : ∀ c, wlen φ (st c) ≤ 1) {b : Fin K → Fin M} (hb : Function.Injective b)
    {w : Fin K → (n : ℕ) → Fin (n ^ P) → ℕ → Fin a} {ω : Fin K → ℕ → Fin a}
    (hw : ∀ j, F (b j) = ⟨a, st, w j⟩)
    (hω : ∀ j r, ∃ n₀, ∀ n ∈ N, n₀ ≤ n → ∀ x, ∀ i < r, w j n x i = ω j i) :
    Rays φ fun j => val st (ω j) := by
  obtain ⟨C, e, h1, h2⟩ := exists_long hF
  -- finitely many points of the rays occur in words of one scale
  have key : ∀ j j' r, ∃ n ∈ N, r ≤ n ∧ ∃ x : Fin (n ^ P), ∀ i ≤ r,
      (F (b j)).U n x i = val st (ω j) i ∧ (F (b j')).U n x i = val st (ω j') i := by
    intro j j' r
    obtain ⟨n₁, h3⟩ := hω j r
    obtain ⟨n₂, h4⟩ := hω j' r
    obtain ⟨n, hn, h5, ⟨x⟩⟩ := exists_scale (P := P) hN (r + n₁ + n₂)
    refine ⟨n, hn, by omega, x, fun i hi => ?_⟩
    rw [Fam.U_eq, Fam.U_eq, hw, hw]
    exact ⟨val_congr st fun s hs => h3 n hn (by omega) x s (by omega),
      val_congr st fun s hs => h4 n hn (by omega) x s (by omega)⟩
  have mono : ∀ {d r : ℕ}, d ≤ r → C * (d + 1) ^ e ≤ C * (r + 1) ^ e := fun h =>
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.succ_le_succ h) e)
  refine ⟨fun j => val_zero _ _, fun j i => ?_, fun r => ⟨C * (r + 1) ^ e, fun j i i' h => ?_⟩,
    fun r => ⟨C * (r + 1) ^ e, fun j j' hj i i' h => ?_⟩⟩
  · rw [val_succ]; unfold dst; rw [inv_mul_cancel_left]; exact hst _
  · rcases le_total i' i with h3 | h3
    · omega
    · obtain ⟨n, hn, h4, x, h5⟩ := key j j i'
      have := h1 (b j) n hn x i i' h3 h4
      rw [(h5 i h3).1, (h5 i' le_rfl).1] at this
      have := mono h
      omega
  · obtain ⟨n, hn, h4, x, h5⟩ := key j j' (i + i')
    have := h2 (b j) (b j') (hb.ne hj) n hn x x i (by omega) i' (by omega)
    rw [(h5 i (by omega)).1, (h5 i' (by omega)).2] at this
    exact this.trans (mono h)

end Et0l.JunctionA

import LemmaTwo

/-!
# Lemma 2 and (L4) with the constants in the order of section 1

`λ, ν`, then (`ν₃` and) `ε₂`, then `δ`, then `m, b₁`, then `ε`, then `n`. `D / q` stands for the density bound of
(Sparse), so `D = 2 / c₀`.
-/

namespace ChanceTest

open Finset Chance SmallHeavy
open scoped Classical

universe u

/-- The arithmetic of steps 2, 3 and 5. -/
lemma arith {D b₀ ν ν₃ δ ε n q c m : ℝ} (hD : 0 < D) (hb : 0 < b₀) (h0 : 0 < ν) (h1 : ν ≤ 1) (h3 : 0 < ν₃)
    (h31 : ν₃ ≤ 1) (hδ : 0 ≤ δ) (hn : 0 < n) (hq : 0 < q) (low : b₀ * n ≤ q ^ 2)
    (hε : 4 * m ^ 2 * ε ≤ δ)
    (key : c * (ν * q / 2) ≤ (4 / ν + 1) * (1 / ν₃ + 1) *
      ((3 * (D * δ / q) + 2 * (D / q * δ)) * n ^ 2 + 2 * (D / q) * (δ * n ^ 2) +
        2 * m ^ 2 * (D / q * (2 * ε * n ^ 2)))) :
    c ≤ 160 * D / (ν ^ 2 * ν₃ * b₀) * δ * n := by
  have t : (3 * (D * δ / q) + 2 * (D / q * δ)) * n ^ 2 + 2 * (D / q) * (δ * n ^ 2) +
      2 * m ^ 2 * (D / q * (2 * ε * n ^ 2)) = D / q * n ^ 2 * (7 * δ + 4 * m ^ 2 * ε) := by ring
  have t' : D / q * n ^ 2 * (7 * δ + 4 * m ^ 2 * ε) ≤ D / q * n ^ 2 * (8 * δ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have a : 4 / ν + 1 ≤ 5 / ν := by
    have : 1 ≤ 1 / ν := (one_le_div h0).2 h1
    have e : 5 / ν = 4 / ν + 1 / ν := by ring
    linarith
  have b : 1 / ν₃ + 1 ≤ 2 / ν₃ := by
    have : 1 ≤ 1 / ν₃ := (one_le_div h3).2 h31
    have e : 2 / ν₃ = 1 / ν₃ + 1 / ν₃ := by ring
    linarith
  have ab := mul_le_mul a b (by positivity) (by positivity)
  have k : c * (ν * q / 2) ≤ 5 / ν * (2 / ν₃) * (D / q * n ^ 2 * (8 * δ)) := by
    refine key.trans ?_
    rw [t]
    exact (mul_le_mul_of_nonneg_left t' (by positivity)).trans (mul_le_mul_of_nonneg_right ab (by positivity))
  have k2 : c ≤ 160 * D * δ * n ^ 2 / (ν ^ 2 * ν₃ * q ^ 2) := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right k (by positivity : 0 ≤ 2 * ν * ν₃ * q)
    have e1 : c * (ν * q / 2) * (2 * ν * ν₃ * q) = c * (ν ^ 2 * ν₃ * q ^ 2) := by ring
    have e2 : 5 / ν * (2 / ν₃) * (D / q * n ^ 2 * (8 * δ)) * (2 * ν * ν₃ * q) = 160 * D * δ * n ^ 2 := by
      field_simp; ring
    linarith
  refine k2.trans ?_
  have e : 160 * D / (ν ^ 2 * ν₃ * b₀) * δ * n = 160 * D * δ * n ^ 2 / (ν ^ 2 * ν₃ * (b₀ * n)) := by
    field_simp
  rw [e]
  gcongr

/-- `q` is as large as wanted if `n` is. -/
lemma q_large {b₀ : ℝ} (hb : 0 < b₀) (Q : ℝ) : ∃ n₀ : ℕ, ∀ n q : ℕ, n₀ ≤ n → b₀ * n ≤ (q : ℝ) ^ 2 → Q ≤ q := by
  refine ⟨⌈Q ^ 2 / b₀⌉₊, fun n q hn low => ?_⟩
  have a : Q ^ 2 / b₀ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rw [div_le_iff₀ hb] at a
  exact le_of_sq_le_sq (by linarith) (Nat.cast_nonneg q)

/-- What Lemma 2 needs from the cut and from Maker's graph up to `s`, with one `δ`: the classes are `δ`-regular with
error `D δ / q` for all levels, outside pairs of area `≤ δ n²`; `V_0` has at most `δ n` vertices; and `Sparse`, that
is (Sparse) of section 2 for ordered pairs. -/
structure Good {V : Type u} [Fintype V] {m : ℕ} (D ν δ ε : ℝ) (q N : ℕ) (e : ℕ → V × V) (cut : V → Fin (m + 1)) :
    Prop where
  regular : ∀ i ∈ levels ν, RegularCut cut (lev ν q e N i) δ (D * δ / q) (δ * (Fintype.card V : ℝ) ^ 2)
  rest : ((cls cut 0).card : ℝ) ≤ δ * Fintype.card V
  sparse : Sparse (nbrs (hist e N)) (D / q) (2 * ε * (Fintype.card V : ℝ) ^ 2)

/-- **Lemma 2.** Given `D, b₀, λ, ν` and then `ε₂`, there is a `δ`, such that for all `m` and `b₁` there are `ε₀` and
`n₀`, such that for `n ≥ n₀`, `q² ≥ b₀ n`, `|W'| ≥ λ n`, `ε ≤ ε₀`: at most `ε₂ |W'| n` pairs `(w, z)` have `X > ν` at
some moment up to `s`, and at most as many have `X* > ν`. The moments right after Maker's edges are included, and
all vertices of `V_0` are allowed as `w` and as `z`. -/
theorem lemma_two {D b₀ lam ν ε₂ : ℝ} (hD : 0 < D) (hb : 0 < b₀) (hl : 0 < lam) (hl1 : lam ≤ 1) (h0 : 0 < ν)
    (h1 : ν ≤ 1) (h2 : 0 < ε₂) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (m : ℕ) (b₁ : ℝ), 0 < b₁ → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ n₀ : ℕ,
      ∀ (V : Type u) [Fintype V] (P : ℕ → Pos V) (e : ℕ → V × V) (q N : ℕ) (ε : ℝ) (name : Name V m b₁),
        n₀ ≤ Fintype.card V → 1 ≤ q → b₀ * Fintype.card V ≤ (q : ℝ) ^ 2 → 0 ≤ ε → ε ≤ ε₀ → Plays q N P e →
        Good D ν δ ε q N e name.1.2 → lam * Fintype.card V ≤ (name.1.1.card : ℝ) →
        ∀ star, ((offAll q ν P e N (name, star)).card : ℝ) ≤ ε₂ * name.1.1.card * Fintype.card V := by
  set ν₃ := min 1 (ν * b₀ / (16 * D)) with hν₃
  have h3 : 0 < ν₃ := lt_min one_pos (by positivity)
  have h31 : ν₃ ≤ 1 := min_le_left _ _
  set κ := 160 * D / (ν ^ 2 * ν₃ * b₀) with hκ
  have κ0 : 0 < κ := by positivity
  have δ0 : 0 < min 1 (ε₂ * lam / (κ + 1)) := lt_min one_pos (by positivity)
  refine ⟨min 1 (ε₂ * lam / (κ + 1)), δ0, min_le_left _ _, fun m b₁ hb1 => ?_⟩
  set δ := min 1 (ε₂ * lam / (κ + 1))
  have δκ : δ * (κ + 1) ≤ ε₂ * lam := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
  obtain ⟨n₁, big⟩ := q_large hb (8 / ν)
  refine ⟨min (b₁ ^ 2 / 2) (δ / (4 * (m + 1) ^ 2)), lt_min (by positivity) (by positivity), n₁, ?_⟩
  intro V _ P e q N ε name hn q1 low ε0 εe pl good hW star
  have q0 : (0 : ℝ) < q := by exact_mod_cast q1
  have q8 := big _ q hn low
  rcases isEmpty_or_nonempty V with em | ne
  · rw [card_eq_zero.2 (eq_empty_of_forall_notMem fun p _ => em.elim p.1)]
    simp
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have n0 : 0 < n := Nat.cast_pos.2 Fintype.card_pos
  have e1 : 2 * ε ≤ b₁ ^ 2 := by linarith [εe.trans (min_le_left _ _)]
  have e2 : 4 * (m : ℝ) ^ 2 * ε ≤ δ := by
    have a := εe.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at a
    have : (m : ℝ) ^ 2 ≤ (m + 1) ^ 2 := by gcongr; linarith
    nlinarith
  have small : 2 * ε * n ^ 2 ≤ (b₁ * n) ^ 2 := by
    rw [mul_pow]; exact mul_le_mul_of_nonneg_right e1 (by positivity)
  have step : 2 * (D / q) * (ν₃ * n) + 1 ≤ ν * q / 4 := by
    have a : 16 * D * ν₃ ≤ ν * b₀ := by
      have := min_le_right 1 (ν * b₀ / (16 * D))
      rw [← hν₃, le_div_iff₀ (by positivity)] at this
      linarith
    have b : 2 * (D / q) * (ν₃ * n) ≤ ν * q / 8 := by
      have x : 2 * (D / q) * (ν₃ * n) = 2 * D * ν₃ * n / q := by ring
      rw [x, div_le_iff₀ q0]
      have y := mul_le_mul_of_nonneg_right a n0.le
      have z := mul_le_mul_of_nonneg_left low h0.le
      nlinarith
    have c : 1 ≤ ν * q / 8 := by
      rw [div_le_iff₀ h0] at q8; linarith
    linarith
  have row : ∀ w, ((offRow q ν P e N name.1.2 w).card : ℝ) ≤ κ * δ * n := fun w => by
    have k := offRow_le (ν₃ := ν₃) pl name.1.2 hb1.le name.2 good.regular good.sparse h0 h3 q1 (by positivity)
      (by positivity) δ0.le (min_le_left _ _) (by positivity) small step w
    exact arith hD hb h0 h1 h3 h31 δ0.le n0 q0 low e2 k
  have W0 : (0 : ℝ) ≤ name.1.1.card := Nat.cast_nonneg _
  cases star with
  | false =>
    refine (offAll_false name row).trans ?_
    have a : κ * δ * n + (cls name.1.2 0).card ≤ ε₂ * n := by
      have x := good.rest
      have y : ε₂ * lam ≤ ε₂ := by nlinarith
      have z := mul_le_mul_of_nonneg_right (δκ.trans y) n0.le
      linarith
    have := mul_le_mul_of_nonneg_left a W0
    linarith
  | true =>
    refine (offAll_true name row).trans ?_
    have v : ((name.1.1 ∩ cls name.1.2 0).card : ℝ) ≤ δ * n :=
      le_trans (by exact_mod_cast card_le_card inter_subset_right) good.rest
    have a : κ * δ * n + (name.1.1 ∩ cls name.1.2 0).card ≤ ε₂ * name.1.1.card := by
      have z := mul_le_mul_of_nonneg_right δκ n0.le
      have y := mul_le_mul_of_nonneg_left hW h2.le
      linarith
    have := mul_le_mul_of_nonneg_left a n0.le
    linarith

/-! ### (L4) -/

section
variable {V : Type u} [Fintype V] {P : ℕ → Pos V} {e : ℕ → V × V} {q N m : ℕ} {b₁ ν : ℝ}

/-- The joins of (L4) that are better than chance, by `X` or by `X*`. -/
noncomputable def bad (q : ℕ) (ν : ℝ) (P : ℕ → Pos V) (e : ℕ → V × V) (N : ℕ) (name : Name V m b₁) : Finset ℕ :=
  joins q ν P e N (name, false) ∪ joins q ν P e N (name, true)

/-- `bad_partners` for both tests together. -/
theorem bad_both (name : Name V m b₁) (g : ℝ) :
    ((name.1.1.filter fun w => g ≤ ((bad q ν P e N name).filter fun t => w ∈ pair e t).card).card : ℝ) * g ≤
      (bad q ν P e N name).card := by
  set J := bad q ν P e N name with hJ
  set B := name.1.1.filter fun w => g ≤ ((J.filter fun t => w ∈ pair e t).card : ℝ)
  have ends : ∀ t ∈ J, ∃ x z, pair e t = s(x, z) ∧ z ∉ name.1.1 := fun t ht => by
    rcases mem_union.1 ht with h | h <;> obtain ⟨_, x, z, eq, _, hz, _⟩ := mem_filter.1 h <;> exact ⟨x, z, eq, hz⟩
  have dis : ∀ w ∈ B, ∀ w' ∈ B, w ≠ w' →
      Disjoint (J.filter fun t => w ∈ pair e t) (J.filter fun t => w' ∈ pair e t) := fun w hw w' hw' ne => by
    refine disjoint_left.2 fun t h1 h2 => ?_
    obtain ⟨tJ, m1⟩ := mem_filter.1 h1
    have m2 := (mem_filter.1 h2).2
    obtain ⟨x, z, eq, hz⟩ := ends t tJ
    have i1 := (mem_filter.1 hw).1
    have i2 := (mem_filter.1 hw').1
    rw [eq, Sym2.mem_iff] at m1 m2
    rcases m1 with rfl | rfl <;> rcases m2 with rfl | rfl <;> tauto
  calc (B.card : ℝ) * g = ∑ w ∈ B, g := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ w ∈ B, ((J.filter fun t => w ∈ pair e t).card : ℝ) := sum_le_sum fun w hw => (mem_filter.1 hw).2
    _ = ((B.biUnion fun w => J.filter fun t => w ∈ pair e t).card : ℝ) := by rw [card_biUnion dis]; push_cast; rfl
    _ ≤ J.card := by exact_mod_cast card_le_card (biUnion_subset.2 fun w _ => filter_subset _ _)
end

/-- The arithmetic of (L4). `B` the bad `w`, `J` the bad joins, `o₁, o₂` the pairs ever off. -/
lemma arith4 {c₀ γ ζ b₀ T q n w' B J o₁ o₂ N L ε lam : ℝ} (hc : 0 < c₀) (hγ : 0 < γ) (hb : 0 < b₀)
    (hT : T = ζ * c₀ * γ * b₀) (T0 : 0 < T) (q0 : 0 < q) (n0 : 0 < n) (B0 : 0 ≤ B) (N0 : 0 ≤ N)
    (hl : 0 < lam) (hW : lam * n ≤ w') (low : b₀ * n ≤ q ^ 2) (he : ε ≤ T * lam / 12) (qL : 6 * L / (lam * T) ≤ q)
    (tn : N * q ≤ n ^ 2) (k : c₀ * q * J ≤ 2 * (o₁ + o₂) + 4 * (ε * n ^ 2) + 2 * (L * N))
    (h₁ : o₁ ≤ T / 12 * w' * n) (h₂ : o₂ ≤ T / 12 * w' * n) (m1 : B * (γ * q) ≤ J) : B ≤ ζ * w' := by
  have x1 : 4 * (ε * n ^ 2) ≤ T / 3 * w' * n := by
    have b : ε * n ≤ T / 12 * w' := by
      calc ε * n ≤ T * lam / 12 * n := mul_le_mul_of_nonneg_right he n0.le
        _ = T / 12 * (lam * n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hW (by positivity)
    calc 4 * (ε * n ^ 2) = 4 * n * (ε * n) := by ring
      _ ≤ 4 * n * (T / 12 * w') := mul_le_mul_of_nonneg_left b (by positivity)
      _ = _ := by ring
  have x2 : 2 * (L * N) ≤ T / 3 * w' * n := by
    rw [div_le_iff₀ (by positivity)] at qL
    have a : 6 * L * N ≤ T * n * w' := by
      calc 6 * L * N ≤ q * (lam * T) * N := mul_le_mul_of_nonneg_right qL N0
        _ = lam * T * (N * q) := by ring
        _ ≤ lam * T * n ^ 2 := mul_le_mul_of_nonneg_left tn (by positivity)
        _ = T * n * (lam * n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hW (by positivity)
    linarith
  have x3 : c₀ * q * (B * (γ * q)) ≤ T * w' * n := by
    have := mul_le_mul_of_nonneg_left m1 (by positivity : 0 ≤ c₀ * q)
    linarith
  have x4 : c₀ * γ * B * (b₀ * n) ≤ c₀ * q * (B * (γ * q)) := by
    have := mul_le_mul_of_nonneg_left low (by positivity : 0 ≤ c₀ * γ * B)
    linarith
  have x5 : B * (c₀ * γ * b₀ * n) ≤ ζ * w' * (c₀ * γ * b₀ * n) := by rw [hT] at x3; linarith
  exact le_of_mul_le_mul_right x5 (by positivity)

/-- **(L4).** Given `b₀ ≤ q² / n ≤ b₂`, `c₀`, `η`, `λ`, `ν` and the wanted shares `γ, ζ`, there is a `δ`, then for all
`m, b₁, A` an `ε₀`, then for all `ε ≤ ε₀` an `n₀` such that for `n ≥ n₀`: if Breaker plays the rule of the counting lemma with a
family that contains the two tests of the name, all but `ζ |W'|` of the `w ∈ W'` have fewer than `γ q` joins with
`X ≥ 2ν` or `X* ≥ 2ν` just before. -/
theorem chance_at_joins {b₀ b₂ c₀ η lam ν γ ζ : ℝ} (hb : 0 < b₀) (hc : 0 < c₀) (hη : 0 < η) (hη1 : η ≤ 1 / 2)
    (hl : 0 < lam) (hl1 : lam ≤ 1) (h0 : 0 < ν) (h1 : ν ≤ 1) (hγ : 0 < γ) (hζ : 0 < ζ) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ (m : ℕ) (b₁ A : ℝ), 0 < b₁ → 0 < A → ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] (P : ℕ → Pos V) (e : ℕ → V × V) (q N : ℕ) (name : Name V m b₁)
        (S : Type u) [Fintype S] (ι : Bool → S)
        (W : ℕ → Fin (Fintype.card V) ⊕ S → ℝ) (G : ℕ → Fin (Fintype.card V) ⊕ S → Sym2 V → ℝ)
        (R Ra Rb : ℕ → Fin (Fintype.card V) ⊕ S → ℝ) (F : ℕ → Set (Sym2 V)) (c : ℕ → ℕ) (C : ℕ → Finset (Sym2 V)),
        n₀ ≤ Fintype.card V → b₀ * Fintype.card V ≤ (q : ℝ) ^ 2 → (q : ℝ) ^ 2 ≤ b₂ * Fintype.card V →
        Plays q N P e → N * q ≤ Fintype.card V ^ 2 → Good (2 / c₀) ν δ ε q N e name.1.2 →
        lam * Fintype.card V ≤ (name.1.1.card : ℝ) → (Fintype.card S : ℝ) ≤ Real.exp (A * Fintype.card V) →
        SlowTests.Play (SlowTests.ex ε A (Fintype.card V) q) (SlowTests.sl (slope b₁ b₂ ν) (Fintype.card V) q)
          q η (η / 2) N W G R Ra Rb F (pair e) (fun t => (c t : ℝ)) →
        W 0 = SlowTests.w₀ A (Fintype.card V) → (∀ t τ f, 0 ≤ G t τ f) → (∀ t τ f, G t τ f ≤ 1) →
        (∀ t < N, c t ≤ q) → (∀ t < N, c₀ * q ≤ c t) →
        (∀ t < N, ∀ τ, Ra t τ - Rb t τ = ∑ f ∈ C t, G (t + 1) τ f) →
        (∀ t < N, C t ⊆ lost (mid P e t) (P (t + 1)).free) →
        (∀ t star f, G t (.inr (ι star)) f = used q ν P e t (name, star) f) →
        ((name.1.1.filter fun w => γ * q ≤ ((bad q ν P e N name).filter fun t => w ∈ pair e t).card).card : ℝ) ≤
          ζ * name.1.1.card := by
  set T := ζ * c₀ * γ * b₀ with hT
  have T0 : 0 < T := by positivity
  obtain ⟨δ, δ0, δ1, two⟩ := lemma_two.{u} (D := 2 / c₀) (by positivity) hb hl hl1 h0 h1 (by positivity : 0 < T / 12)
  refine ⟨δ, δ0, δ1, fun m b₁ A hb1 hA => ?_⟩
  obtain ⟨ε₁, ε10, n₁, off2⟩ := two m b₁ hb1
  refine ⟨min ε₁ (T * lam / 12), lt_min ε10 (by positivity), fun ε ε0 εe => ?_⟩
  obtain ⟨n₂, lar⟩ := SlowTests.large (b₂ := b₂) (L := slope b₁ b₂ ν) hb hc hη ε0 hA
  obtain ⟨n₃, qbig⟩ := q_large hb (6 * slope b₁ b₂ ν / (lam * T))
  refine ⟨max n₁ (max n₂ n₃), ?_⟩
  intro V _ P e q N name S _ ι W G R Ra Rb F c C hn low high pl turns good hW card p W0 g0 g1 cq many took hC hG
  have big := lar _ q (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn) low high
  have qL := qbig _ q (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn) low
  have q0 : (0 : ℝ) < q := by exact_mod_cast big.q1
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  have n0 : 0 < n := Nat.cast_pos.2 (by have := big.n2; omega)
  have b20 : 0 < b₂ := by
    by_contra h
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 h) n0.le
    have := pow_pos q0 2
    linarith
  have L0 : 0 ≤ slope b₁ b₂ ν := by unfold slope; positivity
  have k : c₀ * q * ((bad q ν P e N name).card : ℝ) ≤ 2 * (((off q ν P e N (name, false)).card : ℝ) +
      (off q ν P e N (name, true)).card) + 4 * (ε * n ^ 2) + 2 * (slope b₁ b₂ ν * N) :=
    joins_of_rule pl hb1 h0 name ι hc hη hη1 ε0 hA L0 big card turns p W0 g0 g1 cq many took hC hG
  set w' : ℝ := (name.1.1.card : ℝ)
  have wp : 0 < w' := lt_of_lt_of_le (by positivity) hW
  have o : ∀ star, ((off q ν P e N (name, star)).card : ℝ) ≤ T / 12 * w' * n := fun star =>
    le_trans (by exact_mod_cast card_le_card (off_sub _))
      (off2 V P e q N ε name (le_trans (le_max_left _ _) hn) big.q1 low ε0.le (εe.trans (min_le_left _ _)) pl good
        hW star)
  have o1 := o false
  have o2 := o true
  have m1 := bad_both (q := q) (ν := ν) (P := P) (e := e) (N := N) name (γ * q)
  set B : ℝ := ((name.1.1.filter fun w => γ * q ≤ ((bad q ν P e N name).filter fun t => w ∈ pair e t).card).card : ℝ)
  have B0 : 0 ≤ B := Nat.cast_nonneg _
  have tn : (N : ℝ) * q ≤ n ^ 2 := by rw [hndef]; exact_mod_cast turns
  exact arith4 hc hγ hb hT T0 q0 n0 B0 (Nat.cast_nonneg N) hl hW low (εe.trans (min_le_right _ _)) qL tn k o1 o2 m1

end ChanceTest

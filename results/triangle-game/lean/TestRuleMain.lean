import StarFinal
import TestRuleCount
import TestRulePS1

/-!
# The rule with all rectangles, for large `n`: Theorem 1, (Row), (Rect), (Sparse) and PS1 in the plain game
-/

namespace TestRule

open Finset PlainGame
open SmallHeavy hiding Params State Turn Run exists_turn partners
open RuleR (Answer freeAfter freeAfter_adj oth ends_oth)
open StarTwins (pairs rect starAt nbr mem_nbr)
open scoped Classical

set_option linter.unusedSectionVars false

/-! ### Rectangles as tests -/

/-- The test of a rectangle: weight `1` at the pairs with one end in `A` and one in `B`, always. -/
noncomputable def rectTest {V : Type*} (R : Finset V × Finset V) : Hist V → Sym2 V → ℝ :=
  fun _ f => if f ∈ (rect R.1 R.2).edgeSet then 1 else 0

/-- All rectangles, and the tests of a family `T`. -/
noncomputable def withRects {V T : Type*} (test : T → Hist V → Sym2 V → ℝ) :
    (Finset V × Finset V) ⊕ T → Hist V → Sym2 V → ℝ := Sum.elim rectTest test

variable {n : ℕ} {T : Type} [Fintype T]

/-- With all rectangles a family stays one, with `A + 3` in place of `A`. -/
lemma Family.withRects {q : ℕ} {c₀ A L : ℝ} (hn : 1 ≤ n) (hA : 0 < A) (hL : 0 ≤ L)
    {test : T → Hist (Fin n) → Sym2 (Fin n) → ℝ} (h : Family q c₀ A L test) :
    Family q c₀ (A + 3) L (withRects test) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · have c1 : (Fintype.card (Finset (Fin n) × Finset (Fin n)) : ℝ) ≤ Real.exp (2 * n) := by
      rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin]
      push_cast
      have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      calc (2 : ℝ) ^ n * 2 ^ n ≤ Real.exp 1 ^ n * Real.exp 1 ^ n := by gcongr
        _ = Real.exp (2 * n) := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    rw [Fintype.card_sum]
    push_cast
    have e0 : 0 ≤ A * n := by positivity
    have e1 : Real.exp (2 * n) ≤ Real.exp ((A + 2) * n) := Real.exp_le_exp.2 (by linarith)
    have e2 : Real.exp (A * n) ≤ Real.exp ((A + 2) * n) := Real.exp_le_exp.2 (by linarith)
    have e3 : 2 * Real.exp ((A + 2) * n) ≤ Real.exp ((A + 3) * n) := by
      have : (A + 3) * n = n + (A + 2) * n := by ring
      rw [this, Real.exp_add]
      have : (2 : ℝ) ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
      gcongr
    linarith [h.card]
  · rintro (R | s) H f
    · simp only [TestRule.withRects, Sum.elim_inl, rectTest]; split_ifs <;> norm_num
    · exact h.nonneg s H f
  · rintro (R | s) H f
    · simp only [TestRule.withRects, Sum.elim_inl, rectTest]; split_ifs <;> norm_num
    · exact h.le_one s H f
  · rintro (R | s)
    · intro H P _ u v _ f _
      simp only [TestRule.withRects, Sum.elim_inl, rectTest]
      have : 0 ≤ L / q := by positivity
      linarith
    · exact h.slow s

/-- The empty family: the rule with rows and rectangles only. -/
lemma Family.none {q : ℕ} {c₀ A L : ℝ} :
    Family q c₀ A L (fun s : Empty => (s.elim : Hist (Fin n) → Sym2 (Fin n) → ℝ)) :=
  ⟨by simpa using (Real.exp_pos _).le, fun s => s.elim, fun s => s.elim, fun s => s.elim⟩

namespace Run

variable {V S : Type*} [Fintype V] [Fintype S] {p : Params V S} {N : ℕ} {St : ℕ → State V S} {u v : ℕ → V}

lemma claim_mem (h : Run p N St u v) {t : ℕ} (ht : t < N) {f : Sym2 V} (hf : f ∈ claims St u v t) :
    f ∈ (lastFree (St (t + 1)).hist).edgeSet := by
  have hT := h.turn t ht
  rw [hT.hist_eq]
  exact SimpleGraph.edgeSet_mono hT.freeAfter_le (mem_closed.1 hf).1

/-- Dues and claims of a test with the weights of a fixed graph `K`. -/
lemma pays_of (h : Run p N St u v) {τ : V ⊕ S} {K : SimpleGraph V}
    (hK : ∀ H, ∀ f ∈ (lastFree H).edgeSet, weight p H τ f = if f ∈ K.edgeSet then 1 else 0) {i t : ℕ} (tN : t ≤ N)
    {η B : ℝ} (hd : (1 - η) * dues p St u v τ i t - B ≤ paid p St u v τ i t) : Pays p.q η B St u v K i t := by
  have e1 : dues p St u v τ i t = duesIn p.q St u v K i t := by
    unfold dues duesIn
    refine sum_congr rfl fun j hj => ?_
    have hj := (mem_Ico.1 hj).2
    rw [hK _ _ (h.free_le_last (by omega) (h.turn j (by omega)).free_uv)]
    simp only [SimpleGraph.mem_edgeSet, mul_ite, mul_one, mul_zero]
  have e2 : paid p St u v τ i t = ∑ j ∈ Ico i t, (claimsIn St u v K j : ℝ) := by
    unfold paid claimsIn
    refine sum_congr rfl fun j hj => ?_
    have hj := (mem_Ico.1 hj).2
    rw [card_filter]; push_cast
    exact sum_congr rfl fun f hf => hK _ _ (h.claim_mem (by omega) hf)
  rw [e1, e2] at hd
  unfold Pays
  linarith

lemma row_weight (x : V) (H : Hist V) (f : Sym2 V) (hf : f ∈ (lastFree H).edgeSet) :
    weight p H (.inl x) f = if f ∈ (starAt x).edgeSet then 1 else 0 := by
  induction f using Sym2.ind with
  | _ a b =>
  have hab := ((SimpleGraph.mem_edgeSet _).1 hf).ne
  simp only [weight, Sum.elim_inl, Sym2.mem_iff, SimpleGraph.mem_edgeSet, starAt]
  congr 1
  exact propext ⟨fun h => ⟨hab, h.imp Eq.symm Eq.symm⟩, fun h => h.2.imp Eq.symm Eq.symm⟩

end Run

/-- The rule: rows, all rectangles, and the tests of the family `T`. The errors are `ε q²` for
a row and `ε n²` for a rectangle or a test. -/
noncomputable def full (η ε A L : ℝ) (n q : ℕ) (test : T → Hist (Fin n) → Sym2 (Fin n) → ℝ) :
    Params (Fin n) ((Finset (Fin n) × Finset (Fin n)) ⊕ T) := par η (ε / 2) (A + 3) L n q (withRects test)

/-- **What Theorem 1 says of a run,** over all intervals of turns: rows, rectangles and tests. -/
structure Counted {q : ℕ} (η ε : ℝ) (p : Params (Fin n) ((Finset (Fin n) × Finset (Fin n)) ⊕ T)) (N : ℕ)
    (St : ℕ → State (Fin n) ((Finset (Fin n) × Finset (Fin n)) ⊕ T)) (u v : ℕ → Fin n) : Prop where
  row : ∀ x i t, i ≤ t → t ≤ N → Pays q η (ε * (q : ℝ) ^ 2) St u v (starAt x) i t
  rect : ∀ A B i t, i ≤ t → t ≤ N → Pays q η (ε * (n : ℝ) ^ 2) St u v (rect A B) i t
  test : ∀ s i t, i ≤ t → t ≤ N →
    (1 - η) * dues p St u v (.inr (.inr s)) i t ≤ paid p St u v (.inr (.inr s)) i t + ε * (n : ℝ) ^ 2

/-- **Counting lemma with all rectangles.** -/
theorem counted {b₁ b₂ c₀ η ε A L : ℝ} (hb : 0 < b₁) (hc : 0 < c₀) (hc1 : c₀ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (hε : 0 < ε) (hA : 0 < A) (hL : 0 ≤ L) : ∃ n₀ : ℕ, ∀ n q : ℕ, n₀ ≤ n → b₁ * n ≤ (q : ℝ) ^ 2 →
      (q : ℝ) ^ 2 ≤ b₂ * n → ∀ (T : Type) [Fintype T] (test : T → Hist (Fin n) → Sym2 (Fin n) → ℝ),
      Family q c₀ A L test → Obeys q (rule (full η ε A L n q test)) ∧
        ∀ N St u v, Run (full η ε A L n q test) N St u v → (∀ j < N, c₀ * q ≤ cl q St u v j) →
          Counted (q := q) η ε (full η ε A L n q test) N St u v := by
  obtain ⟨n₀, H⟩ := theorem_one_game (b₂ := b₂) hb hc hc1 hη hη1 hε (show 0 < A + 3 by linarith) hL
  refine ⟨max n₀ 1, fun n q hn lo hi T _ test fam => ?_⟩
  obtain ⟨h1, h2⟩ := H n q ((le_max_left _ _).trans hn) lo hi _ _
    (fam.withRects ((le_max_right _ _).trans hn) hA hL) _ rfl
  refine ⟨h1, fun N St u v h many => ⟨fun x i t it tN => ?_, fun A' B' i t it tN => ?_, fun s i t it tN => ?_⟩⟩
  · exact h.pays_of (τ := .inl x) (fun H f hf => Run.row_weight x H f hf) tN ((h2 N St u v h many i t it tN).1 x)
  · refine h.pays_of (τ := .inr (.inl (A', B'))) (fun H f hf => ?_) tN
      ((h2 N St u v h many i t it tN).2 (.inl (A', B')))
    simp only [weight, Sum.elim_inr, hf, ite_true, full, par, withRects, Sum.elim_inl, rectTest]
  · have := (h2 N St u v h many i t it tN).2 (.inr s)
    unfold full; linarith

/-! ### PS1 -/

/-- A dangerous star: `x` has at least `K` free partners `w` with `T(x, w) ≥ l`. -/
def Star {V : Type*} [Fintype V] (P : Pos V) (K l : ℝ) : Prop :=
  ∃ x, K ≤ ((univ.filter fun w => P.free.Adj x w ∧ l ≤ numThreats P x w).card : ℝ)

/-- **PS1 for large `n`.** If `b₁ n ≤ q²`, `q` is large, `θ = η / 2`, and at the end of a run some free pair has more
than `q` threats, then there was a time `s` with a dangerous star, and every turn before `s` had `c ≥ c₀ q`. -/
theorem ps1_large {b₁ θ' η c₀ : ℝ} (hb : 0 < b₁) (hθ : 0 < θ') (hθ1 : θ' ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : 0 < c₀) (hc' : c₀ ≤ θ' / 4) : ∃ l > 0, ∃ M : ℝ, ∀ {V S : Type} [Fintype V] [Fintype S] (p : Params V S),
      M ≤ p.q → b₁ * Fintype.card V ≤ (p.q : ℝ) ^ 2 → p.θ = η / 2 → ∀ N St u v, Run p N St u v →
        ∀ x y, (St N).free.Adj x y → p.q < numThreats (St N).toPos x y →
          ∃ s ≤ N, (∀ j < s, c₀ * p.q ≤ cl p.q St u v j) ∧
            Star (St s).toPos (l * Fintype.card V) ((1 - θ') * p.q) := by
  set δ := η * c₀ / 8 with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨k, hk⟩ := StarTwins.exists_pow (512 * (1 / b₁ ^ 2 + 1) / (θ' ^ 2 * δ)) (by positivity)
  set γ := θ' / (8 * (k + 2)) with hγ
  have hγ0 : 0 < γ := by positivity
  refine ⟨γ * δ * b₁ / 4, by positivity, max 1 (max (2 / γ) (max (1 / δ) (4 * (k + 2) / θ'))), ?_⟩
  intro V S _ _ p qM hn hpθ N St u v h x y hxy hT
  set q : ℝ := (p.q : ℝ) with hq
  have b1 : 1 ≤ q := (le_max_left _ _).trans qM
  have b2 : 2 / γ ≤ q := ((le_max_left _ _).trans (le_max_right _ _)).trans qM
  have b3 : 1 / δ ≤ q := (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans qM
  have b4 : 4 * (k + 2) / θ' ≤ q := (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans qM
  rw [div_le_iff₀ (by positivity)] at b2 b3 b4
  have q0 : 0 < q := by linarith
  have sh : Share p := ⟨by rw [hpθ]; linarith, by rw [hpθ]; linarith⟩
  -- the first time with a free pair of `T > (1 - c₀) q`
  have ex : ∃ t, t ≤ N ∧ ∃ x y, (St t).free.Adj x y ∧ (1 - c₀) * q < numThreats (St t).toPos x y := by
    refine ⟨N, le_rfl, x, y, hxy, ?_⟩
    have : (p.q : ℝ) < numThreats (St N).toPos x y := by exact_mod_cast hT
    nlinarith
  obtain ⟨tN, x₁, y₁, hxy₁, hT₁⟩ := Nat.find_spec ex
  set t := Nat.find ex with ht
  have many : ∀ j < t, c₀ * q ≤ cl p.q St u v j := by
    intro j hj
    have h1 := Nat.find_min ex hj
    have hturn := h.turn j (by omega)
    have h2 : (numThreats (St j).toPos (u j) (v j) : ℝ) ≤ (1 - c₀) * q := by
      by_contra hcon
      exact h1 ⟨by omega, _, _, hturn.free_uv, not_le.1 hcon⟩
    have h3 : (p.q : ℝ) ≤ cl p.q St u v j + numThreats (St j).toPos (u j) (v j) := by
      unfold cl left; exact_mod_cast (by omega)
    linarith
  set g := ⌊γ * q⌋₊ with hg
  have g1 : (g : ℝ) ≤ γ * q := Nat.floor_le (by positivity)
  have g2 : γ / 2 * q ≤ g := by have := Nat.lt_floor_add_one (γ * q); linarith
  set D := ⌊2 * δ * q⌋₊ with hD
  have D2 : δ * q ≤ D := by have := Nat.lt_floor_add_one (2 * δ * q); linarith
  have hgD : γ / 2 * q * (δ * q) ≤ g * D := by gcongr
  have pl : Plays D t (fun t => (St t).toPos) u v := (h.prefix_run tN).plays fun j hj => by
    refine Nat.floor_le_floor ?_
    have := mul_le_mul_of_nonneg_left (many j hj) hη.le
    rw [hpθ, hδ]; linarith
  have card0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hlen : t < 2 ^ k * (g * (g * D)) := by
    have h1 : (t : ℝ) ≤ (1 / b₁ ^ 2 + 1) * q ^ 3 := by
      have q3 : 1 ≤ q ^ 3 := one_le_pow₀ b1
      rcases t with _ | t
      · push_cast; positivity
      · have h2 := (h.prefix_run tN).turns_lt sh
        have h2 := (Nat.cast_lt (α := ℝ)).2 h2
        push_cast at h2
        rw [← hq] at h2
        have h3 : (b₁ * Fintype.card V) ^ 2 ≤ (q ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hn 2
        have h4 : (Fintype.card V : ℝ) ^ 2 ≤ 1 / b₁ ^ 2 * q ^ 3 * q := by
          rw [mul_assoc, one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
          linarith
        have h5 : (t : ℝ) * q ≤ 1 / b₁ ^ 2 * q ^ 3 * q := by
          have := Nat.cast_nonneg (α := ℝ) t
          linarith
        have := le_of_mul_le_mul_right h5 q0
        push_cast; linarith
    have h2 : 2 * (1 / b₁ ^ 2 + 1) ≤ 2 ^ k * (γ / 2 * (γ / 2 * δ)) := by
      have : 512 * (1 / b₁ ^ 2 + 1) / (θ' ^ 2 * δ) * ((k : ℝ) + 2) ^ 2 * (γ / 2 * (γ / 2 * δ)) =
          2 * (1 / b₁ ^ 2 + 1) := by
        rw [hγ]; field_simp; norm_num
      rw [← this]; gcongr
    have h3 : (t : ℝ) < 2 ^ k * (g * (g * D)) := by
      calc (t : ℝ) ≤ (1 / b₁ ^ 2 + 1) * q ^ 3 := h1
        _ < 2 * (1 / b₁ ^ 2 + 1) * q ^ 3 := by
          have : 0 < (1 / b₁ ^ 2 + 1) * q ^ 3 := by positivity
          linarith
        _ ≤ 2 ^ k * (γ / 2 * (γ / 2 * δ)) * q ^ 3 := by gcongr
        _ = 2 ^ k * (γ / 2 * q * (γ / 2 * q * (δ * q))) := by ring
        _ ≤ _ := by gcongr
    exact_mod_cast h3
  obtain ⟨s, hs, z, hz⟩ := pl.ps1 (k := k) (l := ⌈(1 - θ') * q⌉₊) hlen hxy₁ (by
    have h1 := (Nat.ceil_lt_add_one (show 0 ≤ (1 - θ') * q from mul_nonneg (by linarith) q0.le)).le
    have h2 : (3 * k + 7 : ℝ) * g ≤ (3 * k + 7) * (γ * q) := by gcongr
    have h3 : (3 * k + 7 : ℝ) * γ ≤ θ' / 2 := by
      rw [hγ, mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have h4 := mul_le_mul_of_nonneg_right h3 q0.le
    have h5 := mul_le_mul_of_nonneg_right hc' q0.le
    have h6 : ((⌈(1 - θ') * q⌉₊ + (k + 1) * (3 * g + 1) + 4 * g : ℕ) : ℝ) ≤ numThreats (St t).toPos x₁ y₁ := by
      push_cast
      nlinarith
    exact_mod_cast h6)
  refine ⟨s, hs.trans tN, fun j hj => many j (by omega), z, ?_⟩
  have h1 : (g * D : ℝ) / 2 ≤ ((g * D + 1) / 2 : ℕ) := by
    have : g * D ≤ 2 * ((g * D + 1) / 2) := by omega
    have := (Nat.cast_le (α := ℝ)).2 this
    push_cast at this ⊢
    linarith
  have h2 : γ * δ * b₁ / 4 * Fintype.card V ≤ γ / 2 * q * (δ * q) / 2 := by
    have := mul_le_mul_of_nonneg_left hn (show 0 ≤ γ * δ / 4 by positivity)
    linarith
  refine (h2.trans ((div_le_div_of_nonneg_right hgD two_pos.le).trans h1)).trans (Nat.cast_le.2 (hz.trans
    (card_le_card fun w hw => ?_)))
  obtain ⟨-, a, b⟩ := mem_filter.1 hw
  exact mem_filter.2 ⟨mem_univ _, a, (Nat.le_ceil _).trans (Nat.cast_le.2 b)⟩

/-! ### Together -/

/-- **The link from the game to section 3.** Let `b₁, b₂, η, θ' > 0` and `c₀ ≤ θ' / 4`. There
is `l > 0` such that for all `ε, A, L` and `n` large, `b₁ n ≤ q² ≤ b₂ n`, and every family of at most `e^(A n)` slow
tests: the strategy obeys the rules with bias `q`, and if Maker has a triangle after a legal play `h` against it, then
at an earlier moment, after a part `h'` of the play, some vertex has at least `l n` free partners with
`T ≥ (1 - θ') q`. All turns of `h'` had `c ≥ c₀ q`, and Theorem 1 holds on `h'`. -/
theorem game_link {b₁ b₂ θ' η c₀ : ℝ} (hb : 0 < b₁) (hθ : 0 < θ') (hθ1 : θ' ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (hc : 0 < c₀) (hc' : c₀ ≤ θ' / 4) : ∃ l > 0, ∀ {ε A L : ℝ}, 0 < ε → 0 < A → 0 ≤ L → ∃ n₀ : ℕ, ∀ n q : ℕ, n₀ ≤ n →
      b₁ * n ≤ (q : ℝ) ^ 2 → (q : ℝ) ^ 2 ≤ b₂ * n → ∀ (T : Type) [Fintype T]
        (test : T → Hist (Fin n) → Sym2 (Fin n) → ℝ), Family q c₀ A L test → ∀ p, p = full η ε A L n q test →
          Obeys q (rule p) ∧ ∀ h, Legal (rule p) h → ¬ (after (rule p) h).maker.CliqueFree 3 →
            ∃ h', h' <:+ h ∧ Star (after (rule p) h') (l * n) ((1 - θ') * q) ∧ ∃ St u v, Follows p h' St u v ∧
              (∀ j < h'.length, c₀ * q ≤ cl q St u v j) ∧ Counted (q := q) η ε p h'.length St u v := by
  obtain ⟨l, l0, M, H⟩ := ps1_large hb hθ hθ1 hη hη1 hc hc'
  refine ⟨l, l0, fun {ε A L} hε hA hL => ?_⟩
  obtain ⟨n₁, H₁⟩ := counted (b₂ := b₂) hb hc (by linarith) hη hη1 hε hA hL
  refine ⟨max (max n₁ 1) ⌈(max M 0) ^ 2 / b₁⌉₊, fun n q hn lo hi T _ test fam p hp => ?_⟩
  obtain ⟨h1, h2⟩ := H₁ n q (((le_max_left _ _).trans (le_max_left _ _)).trans hn) lo hi T test fam
  rw [← hp] at h1 h2
  have n1 : 1 ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have : Nonempty (Fin n) := ⟨⟨0, n1⟩⟩
  have qM : M ≤ q := by
    have h3 : (max M 0) ^ 2 / b₁ ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
    rw [div_le_iff₀ hb] at h3
    exact (le_max_left _ _).trans (le_of_sq_le_sq (by linarith) (Nat.cast_nonneg _))
  have pq : p.q = q := by rw [hp]; rfl
  have pθ : p.θ = η / 2 := by rw [hp]; rfl
  have sh : Share p := ⟨by rw [pθ]; linarith, by rw [pθ]; linarith⟩
  refine ⟨h1, fun h hl htri => ?_⟩
  obtain ⟨h₁, s1, St, u, v, F, x, y, hxy, hT⟩ := of_triangle sh h hl htri
  obtain ⟨s, sN, many, star⟩ := H p (by rw [pq]; exact qM) (by rw [pq, Fintype.card_fin]; exact lo) pθ _ St u v F.run
    x y hxy hT
  obtain ⟨F', len⟩ := F.part sN
  rw [pq] at many star
  refine ⟨_, (List.drop_suffix _ _).trans s1, ?_, St, u, v, F', by rwa [len], ?_⟩
  · rw [← F.pos sh sN]; rwa [Fintype.card_fin] at star
  · exact h2 _ St u v F'.run (by rwa [len])

/-- **(Row) and (Sparse) on such a run.** With `a q² = q² - 2 n` and `a' = a - 2 ε - 4 η > 0`: every degree is at most
`(1 - √a') q`, the free pairs at `x` number at most `((q - d)² - a q²) / 2 + (ε + η) q²`, and for `η ≤ 1/2` Maker has at
most `2 (|A| |B| + 2 ε n²) / (c₀ q)` ordered pairs in `A × B`, for all `A`, `B`. -/
theorem consequences {q : ℕ} {η ε c₀ a a' : ℝ} {T : Type} [Fintype T]
    {p : Params (Fin n) ((Finset (Fin n) × Finset (Fin n)) ⊕ T)} (pq : p.q = q) {N : ℕ}
    {St : ℕ → State (Fin n) ((Finset (Fin n) × Finset (Fin n)) ⊕ T)} {u v : ℕ → Fin n} (h : Run p N St u v)
    (C : Counted (q := q) η ε p N St u v) (many : ∀ j < N, c₀ * q ≤ cl q St u v j) (hc : 0 < c₀) (q0 : 0 < q)
    (η0 : 0 ≤ η) (hη : η ≤ 1 / 2) (ha : a * (q : ℝ) ^ 2 = (q : ℝ) ^ 2 - 2 * n) (ha' : a' = a - 2 * ε - 4 * η)
    (pos : 0 < a') (a1 : a' ≤ 1) (step : 1 < 2 * √a' * q) {t : ℕ} (tN : t ≤ N) :
    (∀ x, (deg (St t).toPos x : ℝ) ≤ (1 - √a') * q ∧ ((nbr (St t).free x).card : ℝ) ≤
      (((q : ℝ) - deg (St t).toPos x) ^ 2 - a * (q : ℝ) ^ 2) / 2 + (ε + η) * (q : ℝ) ^ 2) ∧
    ∀ A B : Finset (Fin n), (((A ×ˢ B).filter fun e => (St t).maker.Adj e.1 e.2).card : ℝ) ≤
      2 * (A.card * B.card + 2 * (ε * (n : ℝ) ^ 2)) / (c₀ * q) := by
  subst pq
  have q0' : (0 : ℝ) < p.q := by exact_mod_cast q0
  have ha2 : a * (p.q : ℝ) ^ 2 = (p.q : ℝ) ^ 2 - 2 * Fintype.card (Fin n) := by rw [Fintype.card_fin]; exact ha
  refine ⟨fun x => ?_, fun A B => ?_⟩
  · have hd := h.deg_le η0 x q0 ha2 ha' pos a1 step (fun t tN => C.row x 0 t (Nat.zero_le t) tN) tN
    refine ⟨hd, h.free_mass η0 x ha2 tN (C.row x 0 t (Nat.zero_le t) tN) (hd.trans ?_)⟩
    have := mul_nonneg (Real.sqrt_nonneg a') q0'.le
    linarith
  · exact h.sparse hη tN (fun j hj => many j (by omega)) A B (by positivity)
      fun A B => C.rect A B 0 t (Nat.zero_le t) tN

end TestRule

import HeavySlackCount
import PlainGame

/-!
# Theorem HA1 for the plain game

* `holds_of_bounds`: the finite form, with explicit conditions on the parameters.
* `heavy_mass`: for `β > 2` and `n` large, Breaker with `q = ⌈√(β n)⌉` has a strategy with no triangle
  for Maker while at most `μ n` vertices have degree at least `δ q`.
-/

namespace HeavySlack

open Finset SmallHeavy PlainGame
open scoped Classical

set_option linter.unusedSectionVars false

variable {V : Type*}

/-! ### Claiming more never hurts Breaker -/

lemma after_maker (σ τ : Strategy V) (h : List (V × V)) :
    (after σ h).maker = (after τ h).maker := by
  induction h with
  | nil => rfl
  | cons m h ih => simp only [after, claim, take, ih]

lemma after_cons_adj (σ : Strategy V) (m : V × V) (h : List (V × V)) (x y : V) :
    (after σ (m :: h)).free.Adj x y ↔
      (after σ h).free.Adj x y ∧ s(x, y) ≠ s(m.1, m.2) ∧ s(x, y) ∉ σ (m :: h) := by
  simp only [after, claim, take, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, mem_coe]
  tauto

variable [Fintype V]

lemma mem_freePairs (P : Pos V) (x y : V) : s(x, y) ∈ freePairs P ↔ P.free.Adj x y := by
  simp [freePairs]

/-- A check of the definitions: against a strategy that obeys the rules, each turn is a turn of the plain
game in the sense of `SmallHeavy.PlainTurn`. -/
theorem obeys_plainTurn {q : ℕ} {σ : Strategy V} (hσ : Obeys q σ) {m : V × V} {h : List (V × V)}
    (hl : Legal σ (m :: h)) : PlainTurn q (after σ h) (after σ (m :: h)) m.1 m.2 := by
  refine ⟨hl.1, rfl, fun x y hxy => ((after_cons_adj σ m h x y).1 hxy).1,
    fun hc => ((after_cons_adj σ m h _ _).1 hc).2.1 rfl, ?_⟩
  refine (card_le_card fun e he => ?_).trans ((hσ m h).2.trans_le (min_le_left _ _))
  induction e with
  | _ x y =>
    simp only [breakerClaims, mem_filter, mem_univ, true_and, SimpleGraph.mem_edgeSet] at he
    by_contra hc
    exact he.2.1 ((after_cons_adj σ m h x y).2 ⟨he.1, he.2.2, hc⟩)

/-- Every strategy with at most `q` claims a turn can be filled up to one that obeys the rules. -/
lemma exists_obeys {q : ℕ} (σ : Strategy V) (hσ : ∀ h, (σ h).card ≤ q) :
    ∃ τ : Strategy V, Obeys q τ ∧ ∀ h x y, (after τ h).free.Adj x y → (after σ h).free.Adj x y := by
  have hpad : ∀ (F C : Finset (Sym2 V)), C.card ≤ q →
      ∃ E, C ∩ F ⊆ E ∧ E ⊆ F ∧ E.card = min q F.card := by
    intro F C hC
    exact exists_subsuperset_card_eq inter_subset_right
      (le_min ((card_le_card inter_subset_left).trans hC) (card_le_card inter_subset_right))
      (min_le_right _ _)
  choose pad h1 h2 h3 using hpad
  let pos : List (V × V) → Pos V := fun h => List.rec ⟨⊥, ⊤⟩
    (fun m t P => claim (take P m) (pad (freePairs (take P m)) (σ (m :: t)) (hσ _))) h
  let τ : Strategy V := fun h => match h with
    | [] => ∅
    | m :: t => pad (freePairs (take (pos t) m)) (σ (m :: t)) (hσ _)
  have hpos : ∀ h, after τ h = pos h := by
    intro h
    induction h with
    | nil => rfl
    | cons m t ih => simp only [after, ih]; rfl
  refine ⟨τ, fun m h => ?_, fun h => ?_⟩
  · rw [hpos]; exact ⟨h2 _ _ _, h3 _ _ _⟩
  · induction h with
    | nil => intro x y hxy; exact hxy
    | cons m t ih =>
      intro x y hxy
      rw [after_cons_adj] at hxy ⊢
      refine ⟨ih x y hxy.1, hxy.2.1, fun hc => hxy.2.2 ?_⟩
      refine h1 _ _ (hσ (m :: t)) (mem_inter.2 ⟨hc, ?_⟩)
      rw [mem_freePairs, ← hpos]
      simp only [take, SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
      exact ⟨hxy.1, hxy.2.1⟩

/-! ### The rule as a strategy -/

/-- The state of the rule after Maker's pairs in the list: a turn of the rule as long as there is one. -/
noncomputable def track (p : Params) : List (V × V) → State V
  | [] => ⟨⟨⊥, ⊤⟩, fun _ => 0⟩
  | m :: h => if H : ∃ S', Turn p (track p h) S' m.1 m.2 then H.choose else
      ⟨take (track p h).toPos m, (track p h).level⟩

/-- Breaker's strategy: the pairs that the rule closes. -/
noncomputable def rule (p : Params) : Strategy V
  | [] => ∅
  | m :: h => breakerClaims (track p h).toPos (track p (m :: h)).toPos m.1 m.2

lemma rule_card (p : Params) (h : List (V × V)) : (rule p h).card ≤ p.q := by
  cases h with
  | nil => simp [rule]
  | cons m h =>
    simp only [rule]
    by_cases H : ∃ S', Turn p (track p h) S' m.1 m.2
    · have : Turn p (track p h) (track p (m :: h)) m.1 m.2 := by
        rw [track, dite_eq_left H]; exact H.choose_spec
      exact this.plain.budget
    · have : breakerClaims (track p h).toPos (track p (m :: h)).toPos m.1 m.2 = ∅ := by
        rw [track, dite_eq_right H, breakerClaims, filter_eq_empty_iff]
        intro e _ he
        apply he.2.1
        simp only [take, SimpleGraph.edgeSet_deleteEdges]
        exact ⟨he.1, he.2.2⟩
      rw [this]; simp

lemma Run.snoc {p : Params} {N : ℕ} {S : ℕ → State V} {u v : ℕ → V} (h : Run p N S u v)
    {S' : State V} {x y : V} (hT : Turn p (S N) S' x y) :
    ∃ S₁ u₁ v₁, Run p (N + 1) S₁ u₁ v₁ ∧ S₁ (N + 1) = S' := by
  refine ⟨fun t => if t = N + 1 then S' else S t, fun t => if t = N then x else u t,
    fun t => if t = N then y else v t, ⟨?_, ?_, ?_, ?_⟩, by simp⟩
  · simpa using h.maker_start
  · simpa using h.free_start
  · simpa using h.level_start
  · intro t ht
    by_cases htN : t = N
    · subst htN; simpa using hT
    · have h1 : t ≠ N + 1 := by omega
      have h2 : t + 1 ≠ N + 1 := by omega
      simpa only [htN, h1, h2, ite_false] using h.turn t (by omega)

/-- As long as the rule finds room, the strategy follows it. -/
theorem follows [Nonempty V] (p : Params) (M : ℕ)
    (room : ∀ (N : ℕ) (S : ℕ → State V) (u v : ℕ → V), Run p N S u v →
      (univ.filter fun x => p.D ≤ deg (S N).toPos x).card ≤ M →
      ∀ x y, (S N).free.Adj x y → numThreats (S N).toPos x y ≤ p.q)
    (τ : Strategy V)
    (hτ : ∀ h x y, (after τ h).free.Adj x y → (after (rule p) h).free.Adj x y)
    (h : List (V × V)) (hl : Legal τ h)
    (hM : (univ.filter fun x => p.D ≤ deg (after τ h) x).card ≤ M) :
    ∃ S u v, Run p h.length S u v ∧ S h.length = track p h ∧
      (track p h).toPos = after (rule p) h := by
  induction h with
  | nil =>
    obtain ⟨x⟩ := ‹Nonempty V›
    exact ⟨fun _ => track p [], fun _ => x, fun _ => x,
      ⟨rfl, rfl, fun _ => rfl, fun t ht => absurd ht (Nat.not_lt_zero t)⟩, rfl, rfl⟩
  | cons m h ih =>
    have hdeg : ∀ x, deg (after τ h) x ≤ deg (after τ (m :: h)) x := by
      intro x
      refine card_le_card fun y hy => ?_
      simp only [mem_filter, mem_univ, true_and, after, claim, take, SimpleGraph.sup_adj] at hy ⊢
      exact Or.inl hy
    have hM' : (univ.filter fun x => p.D ≤ deg (after τ h) x).card ≤ M := by
      refine (card_le_card fun x hx => ?_).trans hM
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      exact hx.trans (hdeg x)
    obtain ⟨S, u, v, hrun, hS, htr⟩ := ih hl.2 hM'
    have hfree : (track p h).free.Adj m.1 m.2 := by
      have := hτ h _ _ hl.1
      rw [← htr] at this; exact this
    have hmk : ∀ x, deg (track p h).toPos x = deg (after τ h) x := by
      intro x
      unfold deg
      rw [htr, after_maker (rule p) τ]
    have hT : numThreats (track p h).toPos m.1 m.2 ≤ p.q := by
      have := room _ S u v hrun (by rw [hS]; simpa only [hmk] using hM') m.1 m.2
      rw [hS] at this
      exact this hfree
    have H := exists_turn (p := p) (track p h) hfree hT
    have hturn : Turn p (track p h) (track p (m :: h)) m.1 m.2 := by
      rw [track, dite_eq_left H]; exact H.choose_spec
    rw [← hS] at hturn
    obtain ⟨S₁, u₁, v₁, hrun₁, hS₁⟩ := hrun.snoc hturn
    rw [hS] at hturn
    refine ⟨S₁, u₁, v₁, hrun₁, hS₁, ?_⟩
    have hmaker : (track p (m :: h)).maker = (after (rule p) (m :: h)).maker := by
      rw [hturn.maker_eq, htr]; rfl
    have hfr : (track p (m :: h)).free = (after (rule p) (m :: h)).free := by
      ext x y
      rw [after_cons_adj, ← htr]
      simp only [rule, breakerClaims, mem_filter, mem_univ, true_and, SimpleGraph.mem_edgeSet]
      constructor
      · intro hxy
        refine ⟨hturn.plain.free_le hxy, fun he => hturn.plain.taken ?_, fun hc => hc.2.1 hxy⟩
        rw [← SimpleGraph.mem_edgeSet, ← he, SimpleGraph.mem_edgeSet]; exact hxy
      · rintro ⟨h1, h2, h3⟩
        by_contra hc
        exact h3 ⟨h1, hc, h2⟩
    cases hx : track p (m :: h) with
    | mk P l =>
      rw [hx] at hmaker hfr
      cases hy : after (rule p) (m :: h) with
      | mk a b =>
        rw [hy] at hmaker hfr
        cases P
        simp_all

/-- **Theorem HA1, finite form.** `n = |V|`, `M` bounds the number of heavy vertices, `Z ≥ ε n` the
levels. -/
theorem holds_of_bounds [Nonempty V] (p : Params) {J X M : ℕ} {Z : ℤ} {η ε : ℝ} (hη0 : 0 < η) (hη : η ≤ 1)
    (hε : 0 < ε) (hq : 1 ≤ p.q) (he : η * p.q ≤ p.e) (hl : p.l = lam (Fintype.card V) ε)
    (hsmall : lam (Fintype.card V) ε * p.q ≤ η ^ 3 / 2560)
    (hZ : ∀ z : ℤ, (z : ℝ) ≤ ε * Fintype.card V → z ≤ Z)
    (hD : 0 < p.D) (hDJ : p.D ≤ J) (hDX : p.D ≤ X)
    (hXq : X + p.D ≤ p.q) (hJ : 2 * J + 2 ≤ p.q)
    (hstar : (Fintype.card V : ℤ) + Z + (X + 1 - p.D) * p.e <
      ∑ j ∈ Ico p.D (X + 1), ((p.q : ℤ) - j))
    (hcost : 2 * ((M : ℤ) + Z + (J + 1 - p.D) * p.e) + (p.q - X - p.D) ^ 2 <
      2 * (p.q - X - p.D) * (J + 1 - p.D)) :
    ∃ σ : Strategy V, Obeys p.q σ ∧ ∀ h, Legal σ h →
      (univ.filter fun x => p.D ≤ deg (after σ h) x).card ≤ M →
        (after σ h).maker.CliqueFree 3 := by
  obtain ⟨τ, h1, h2⟩ := exists_obeys (rule (V := V) p) (rule_card p)
  refine ⟨τ, h1, fun h hleg hM => ?_⟩
  obtain ⟨S, u, v, hrun, hS, htr⟩ := follows p M (fun N S u v hrun hm x y hxy =>
    (hrun.good hD hDJ hDX hXq hJ (fun t ht x y hxy => hZ _
      (hrun.level_le hη0 hη hε hq he hl hsmall ht hxy)) (by unfold Heavy; convert hm) hstar hcost le_rfl).threats_le hrun
        le_rfl hJ hxy) τ h2 h hleg hM
  have := hrun.triangle_free.1
  rw [hS, htr, after_maker (rule p) τ] at this
  exact this

/-! ### The numbers -/

lemma sum_star (q : ℤ) {D x : ℕ} (h : D ≤ x) :
    2 * ∑ j ∈ Ico D x, (q - j) = ((x : ℤ) - D) * (2 * q - D - x + 1) := by
  induction x, h using Nat.le_induction with
  | base => simp
  | succ x hx ih => rw [sum_Ico_succ_top hx, mul_add, ih]; push_cast; ring

lemma star_num {q D x e n Z δ r t η : ℝ} (hq : 0 < q) (hδ0 : 0 < δ) (hδ : δ < 1)
    (hrt : r ^ 2 = t - 2 * δ) (hD1 : δ * q ≤ D) (hD2 : D ≤ δ * q + 1)
    (hx1 : (1 - r) * q ≤ x) (hx2 : x ≤ (1 - r) * q + 1) (hDx : D ≤ x)
    (he : e ≤ η * q + 1) (hη0 : 0 < η) (hn : 2 * n ≤ (1 - t) * q ^ 2) (hZ : Z ≤ η * q ^ 2)
    (h1 : 8 * η ≤ δ ^ 2) (h2 : 8 < δ ^ 2 * q) (h3 : 1 ≤ r * q) (h4 : 1 ≤ (1 - δ) * q) :
    2 * (n + Z + (x - D) * e) < (x - D) * (2 * q - D - x + 1) := by
  have a1 : (x - D) * e ≤ q * (η * q + 1) := by
    refine (mul_le_mul_of_nonneg_left he (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  have a2 : ((1 - δ) * q - 1) ^ 2 ≤ (q - D) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have a3 : (q - x) ^ 2 ≤ (r * q) ^ 2 := by
    refine sq_le_sq' ?_ ?_ <;> linarith
  have a4 : (r * q) ^ 2 = (t - 2 * δ) * q ^ 2 := by rw [mul_pow, hrt]
  have a5 : 8 * η * q ^ 2 ≤ δ ^ 2 * q ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg q)
  have a6 : 8 * q < δ ^ 2 * q * q := mul_lt_mul_of_pos_right h2 hq
  have a7 : 0 < δ * q := mul_pos hδ0 hq
  nlinarith

lemma cost_num {q G j e m Z g h κ η : ℝ} (hq : 0 < q) (hg : g ≤ 1) (hh : h ≤ 1)
    (hG1 : g * q - 1 ≤ G) (hG2 : 0 ≤ G) (hj : h * q - 4 ≤ 2 * j - G) (hh4 : 4 ≤ h * q)
    (hj0 : 0 ≤ j) (hjq : j ≤ q) (he : e ≤ η * q + 1) (hη0 : 0 < η)
    (hm : 2 * m ≤ (g * h - κ) * q ^ 2) (hZ : Z ≤ η * q ^ 2)
    (h1 : 8 * η ≤ κ) (h2 : 14 < κ * q) :
    2 * (m + Z + j * e) + G ^ 2 < 2 * G * j := by
  have a1 : j * e ≤ q * (η * q + 1) :=
    (mul_le_mul_of_nonneg_left he hj0).trans (mul_le_mul_of_nonneg_right hjq (by positivity))
  have a2 : (g * q - 1) * (h * q - 4) ≤ G * (2 * j - G) :=
    (mul_le_mul_of_nonneg_right hG1 (by linarith)).trans (mul_le_mul_of_nonneg_left hj hG2)
  have a3 : g * q ≤ q := by nlinarith
  have a4 : h * q ≤ q := by nlinarith
  have a5 : 8 * η * q ^ 2 ≤ κ * q ^ 2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg q)
  have a6 : 14 * q < κ * q * q := mul_lt_mul_of_pos_right h2 hq
  nlinarith

/-- The theorem for one `n` and `q`, once `q` is large enough. -/
lemma heavy_mass_at {β δ μ t r κ η : ℝ} {n q : ℕ} (hβ0 : 0 < β) (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (hμ0 : 0 < μ) (hrt : r ^ 2 = t - 2 * δ) (htβ : 1 - t = 2 / β) (hg0 : 0 < r - δ)
    (hh0 : 0 < 1 - r - δ) (hκ : κ = (r - δ) * (1 - r - δ) - 2 * μ / β)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (hηδ : 8 * η ≤ δ ^ 2) (hηκ : 8 * η ≤ κ) (hn0 : 0 < n)
    (hqsq : β * n ≤ (q : ℝ) ^ 2) (c1 : 8 < δ ^ 2 * q) (c2 : 14 < κ * q) (c3 : 2 ≤ (r - δ) * q)
    (c4 : 4 ≤ (1 - r - δ) * q) (c5 : (100 : ℝ) ≤ q)
    (hsm : Balancing.lam n (η * β) * q ≤ η ^ 3 / 5120) :
    ∃ σ : Strategy (Fin n), Obeys q σ ∧ ∀ h, Legal σ h →
      ((univ.filter fun x => δ * q ≤ deg (after σ h) x).card : ℝ) ≤ μ * n →
        (after σ h).maker.CliqueFree 3 := by
  have hq0 : (0 : ℝ) < q := by linarith
  have hε : 0 < η * β := by positivity
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.1 hn0
  have hnq : (n : ℝ) ≤ q ^ 2 / β := (le_div_iff₀ hβ0).2 (by linarith)
  have hδq : 0 < δ * q := by positivity
  have hrq : 0 ≤ (1 - r) * q := mul_nonneg (by linarith) hq0.le
  -- the integers
  have hD1 := Nat.le_ceil (δ * (q : ℝ))
  have hD2 := (Nat.ceil_lt_add_one hδq.le).le
  have hX1 := Nat.floor_le hrq
  have hX2 := (Nat.lt_floor_add_one ((1 - r) * (q : ℝ))).le
  have he1 := Nat.le_ceil (η * (q : ℝ))
  have he2 := (Nat.ceil_lt_add_one (show 0 ≤ η * (q : ℝ) by positivity)).le
  have hZ1 := Int.floor_le (η * β * (n : ℝ))
  have hM1 := Nat.floor_le (show 0 ≤ μ * (n : ℝ) by positivity)
  obtain ⟨J, hJ1, hJ2⟩ : ∃ J : ℕ, 2 * J + 2 ≤ q ∧ q ≤ 2 * J + 3 := by
    have : 100 ≤ q := by exact_mod_cast c5
    exact ⟨(q - 2) / 2, by omega, by omega⟩
  have hJ1' : 2 * (J : ℝ) + 2 ≤ q := by exact_mod_cast hJ1
  have hJ2' : (q : ℝ) ≤ 2 * J + 3 := by exact_mod_cast hJ2
  set D := ⌈δ * (q : ℝ)⌉₊
  set X := ⌊(1 - r) * (q : ℝ)⌋₊
  set e := ⌈η * (q : ℝ)⌉₊
  set Z := ⌊η * β * (n : ℝ)⌋
  set M := ⌊μ * (n : ℝ)⌋₊
  have hZ2 : (Z : ℝ) ≤ η * q ^ 2 := hZ1.trans (by
    have := mul_le_mul_of_nonneg_left hqsq hη0.le; linarith)
  have hDX : (D : ℝ) ≤ X := by linarith
  have hDX' : D ≤ X := by exact_mod_cast hDX
  have hDJ : (D : ℝ) ≤ J := by nlinarith
  have hstar := star_num (q := q) (D := D) (x := X + 1) (e := e) (n := n) (Z := Z) (δ := δ) (r := r)
    (t := t) (η := η) hq0 hδ0 (by linarith) hrt hD1 hD2 (by linarith) (by linarith) (by linarith)
    he2 hη0 (by rw [htβ]; calc 2 * (n : ℝ) ≤ 2 * (q ^ 2 / β) := by linarith
                      _ = 2 / β * q ^ 2 := by ring) hZ2 hηδ c1 (by linarith) (by nlinarith)
  have hcost := cost_num (q := q) (G := q - X - D) (j := J + 1 - D) (e := e) (m := M) (Z := Z)
    (g := r - δ) (h := 1 - r - δ) (κ := κ) (η := η) hq0 (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith) c4 (by linarith) (by linarith) he2 hη0
    (by
      have h1 := mul_le_mul_of_nonneg_left hnq hμ0.le
      have h2 : (r - δ) * (1 - r - δ) - κ = 2 * μ / β := by rw [hκ]; ring
      rw [h2]
      calc 2 * (M : ℝ) ≤ 2 * (μ * (q ^ 2 / β)) := by linarith
        _ = 2 * μ / β * q ^ 2 := by ring) hZ2 hηκ c2
  obtain ⟨σ, hσ, hwin⟩ := holds_of_bounds (V := Fin n) ⟨q, D, e, lam n (η * β)⟩ (J := J) (X := X)
    (M := M) (Z := Z) hη0 hη1 hε (by have : (1 : ℝ) ≤ q := by linarith
                                     exact_mod_cast this) he1 (by simp)
    (by simp only [Fintype.card_fin]; unfold lam; linarith)
    (fun z hz => Int.le_floor.2 (by simpa using hz)) (Nat.ceil_pos.2 hδq) (by exact_mod_cast hDJ)
    hDX' (by have : (X : ℝ) + D ≤ q := by linarith
             exact_mod_cast this) hJ1
    (by
      have h1 := sum_star (q : ℤ) (show D ≤ X + 1 by omega)
      have h2 : 2 * ((n : ℤ) + Z + (X + 1 - D) * e) <
          (((X + 1 : ℕ) : ℤ) - D) * (2 * q - D - (X + 1 : ℕ) + 1) := by
        push_cast; exact_mod_cast hstar
      simp only [Fintype.card_fin]
      linarith)
    (by exact_mod_cast hcost)
  refine ⟨σ, hσ, fun h hl hm => hwin h hl ?_⟩
  refine Nat.le_floor (le_trans ?_ hm)
  exact_mod_cast card_le_card fun x hx => by
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    exact hD1.trans (by exact_mod_cast hx)

/-- **Theorem HA1, for the plain game.** Let `β > 2`, `0 < δ < 1/4`,
`t = (β - 2) / β`, `r = √(t - 2 δ) > δ` and `0 < μ < β (r - δ) (1 - r - δ) / 2`. For `n` large, in the
game on `n` vertices with bias `q = ⌈√(β n)⌉`, Breaker has a strategy such that Maker has no triangle in
any position in which at most `μ n` vertices have degree at least `δ q`. -/
theorem heavy_mass {β δ μ : ℝ} (hβ : 2 < β) (hδ0 : 0 < δ) (hδ : δ < 1 / 4)
    (hr : δ < √((β - 2) / β - 2 * δ)) (hμ0 : 0 < μ)
    (hμ : μ < β * (√((β - 2) / β - 2 * δ) - δ) * (1 - √((β - 2) / β - 2 * δ) - δ) / 2) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ σ : Strategy (Fin n), Obeys ⌈√(β * n)⌉₊ σ ∧ ∀ h, Legal σ h →
      ((univ.filter fun x => δ * ⌈√(β * n)⌉₊ ≤ deg (after σ h) x).card : ℝ) ≤ μ * n →
        (after σ h).maker.CliqueFree 3 := by
  set t := (β - 2) / β with ht
  set r := √(t - 2 * δ) with hrdef
  have hβ0 : 0 < β := by linarith
  have hr0 : 0 < r := hδ0.trans hr
  have hrt : r ^ 2 = t - 2 * δ := Real.sq_sqrt (Real.sqrt_pos.1 hr0).le
  have htβ : 1 - t = 2 / β := by rw [ht]; field_simp; ring
  have hg0 : 0 < r - δ := by linarith
  have hh0 : 0 < 1 - r - δ := by
    by_contra hc
    push Not at hc
    have : β * (r - δ) * (1 - r - δ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hc
    linarith
  set κ := (r - δ) * (1 - r - δ) - 2 * μ / β with hκ
  have hκ0 : 0 < κ := by
    rw [hκ, sub_pos, div_lt_iff₀ hβ0]; linarith
  obtain ⟨η, hη0, hη1, hηδ, hηκ⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 8 * η ≤ δ ^ 2 ∧ 8 * η ≤ κ := by
    refine ⟨min 1 (min (δ ^ 2 / 8) (κ / 8)), by positivity, min_le_left _ _, ?_, ?_⟩
    · have := (min_le_right 1 (min (δ ^ 2 / 8) (κ / 8))).trans (min_le_left _ _); linarith
    · have := (min_le_right 1 (min (δ ^ 2 / 8) (κ / 8))).trans (min_le_right _ _); linarith
  have hε : 0 < η * β := by positivity
  obtain ⟨n₁, hn₁⟩ := Balancing.smallness_eventually (C := √β + 1) hε
    (show 0 < η ^ 3 / 5120 by positivity)
  obtain ⟨K, hK⟩ : ∃ K : ℝ, 1 ≤ K ∧ ∀ q : ℝ, K ≤ q → 8 < δ ^ 2 * q ∧ 14 < κ * q ∧ 2 ≤ (r - δ) * q ∧
      4 ≤ (1 - r - δ) * q ∧ 100 ≤ q := by
    refine ⟨100 + 9 / δ ^ 2 + 15 / κ + 2 / (r - δ) + 4 / (1 - r - δ), ?_, fun q hq => ?_⟩
    · have : 0 < 9 / δ ^ 2 + 15 / κ + 2 / (r - δ) + 4 / (1 - r - δ) := by positivity
      linarith
    have a1 : 0 < 9 / δ ^ 2 := by positivity
    have a2 : 0 < 15 / κ := by positivity
    have a3 : 0 < 2 / (r - δ) := by positivity
    have a4 : 0 < 4 / (1 - r - δ) := by positivity
    have b1 : 9 ≤ q * δ ^ 2 := (div_le_iff₀ (by positivity)).1 (by linarith)
    have b2 : 15 ≤ q * κ := (div_le_iff₀ hκ0).1 (by linarith)
    have b3 : 2 ≤ q * (r - δ) := (div_le_iff₀ hg0).1 (by linarith)
    have b4 : 4 ≤ q * (1 - r - δ) := (div_le_iff₀ hh0).1 (by linarith)
    exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  refine ⟨max (max n₁ 1) ⌈K ^ 2⌉₊, fun n hn => ?_⟩
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans ((le_max_left _ _).trans hn)
  have hn2 : (1 : ℝ) ≤ n := by
    exact_mod_cast (le_max_right n₁ 1).trans ((le_max_left _ _).trans hn)
  have hn3 : K ^ 2 ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  set q := ⌈√(β * n)⌉₊ with hqdef
  have hq1 : √(β * n) ≤ q := Nat.le_ceil _
  have hq2 : (q : ℝ) < √(β * n) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hqsq : β * n ≤ (q : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hq1 2
    rwa [Real.sq_sqrt (by positivity)] at this
  have hKq : K ≤ q := by
    refine le_trans ?_ hq1
    refine Real.le_sqrt_of_sq_le (hn3.trans ?_)
    nlinarith
  obtain ⟨c1, c2, c3, c4, c5⟩ := hK.2 q hKq
  have hq0 : (0 : ℝ) < q := by linarith
  have hqC : (q : ℝ) ≤ (√β + 1) * √n := by
    rw [Real.sqrt_mul hβ0.le] at hq2
    have : 1 ≤ √(n : ℝ) := Real.one_le_sqrt.2 hn2
    linarith
  have hsm := hn₁ n hn1 q hqC
  exact heavy_mass_at hβ0 hδ0 hδ hμ0 hrt htβ hg0 hh0 hκ hη0 hη1 hηδ hηκ (by exact_mod_cast hn2)
    hqsq c1 c2 c3 c4 c5 hsm

end HeavySlack

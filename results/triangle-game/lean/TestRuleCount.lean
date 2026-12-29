import TestRuleGame

/-!
# First consequences of Counting lemma: (Row), (Rect), (Sparse)

`Pays`: dues against claims inside a fixed graph `K`. The rows and the rectangles are such tests. From it follow the
three statements, with the errors written out.
-/

namespace TestRule

open Finset PlainGame
open SmallHeavy hiding Params State Turn Run exists_turn partners
open RuleR (Answer freeAfter freeAfter_adj oth ends_oth)
open StarTwins (pairs pairs_mono pairs_delete pairs_pos pairs_after pairs_eq_zero rect starAt nbr mem_nbr
  nbr_le_pairs pairs_star_le two_pairs)
open scoped Classical

set_option linter.unusedSectionVars false

variable {V S : Type*} [Fintype V] [Fintype S] {p : Params V S}

/-! ### The accounts of a graph `K` -/

/-- Breaker's claims of turn `t` inside `K`. -/
noncomputable def claimsIn (St : ℕ → State V S) (u v : ℕ → V) (K : SimpleGraph V) (t : ℕ) : ℕ :=
  ((claims St u v t).filter fun f => f ∈ K.edgeSet).card

/-- The threats closed at `a` inside `K` when Maker plays `ab` in turn `t`. -/
noncomputable def thrIn (St : ℕ → State V S) (K : SimpleGraph V) (t : ℕ) (a b : V) : ℕ :=
  ((threats (St t).toPos a b).filter fun w => K.Adj a w).card

/-- `Σ c` over Maker's pairs inside `K`, in the turns `i, …, t - 1`. -/
noncomputable def duesIn (q : ℕ) (St : ℕ → State V S) (u v : ℕ → V) (K : SimpleGraph V) (i t : ℕ) : ℝ :=
  ∑ j ∈ Ico i t, if K.Adj (u j) (v j) then (cl q St u v j : ℝ) else 0

/-- The number of Maker's pairs inside `K` in the turns `i, …, t - 1`. -/
noncomputable def playedIn (u v : ℕ → V) (K : SimpleGraph V) (i t : ℕ) : ℕ :=
  ((Ico i t).filter fun j => K.Adj (u j) (v j)).card

/-- In the turns `i, …, t - 1`, the claims inside `K` number at least `(1 - η) Σ c - B`. -/
def Pays (q : ℕ) (η B : ℝ) (St : ℕ → State V S) (u v : ℕ → V) (K : SimpleGraph V) (i t : ℕ) : Prop :=
  (1 - η) * duesIn q St u v K i t ≤ ∑ j ∈ Ico i t, (claimsIn St u v K j : ℝ) + B

lemma pairs_inf_closed {G G' K : SimpleGraph V} (h : G' ≤ G) :
    pairs (G' ⊓ K) + ((closed G G').filter fun f => f ∈ K.edgeSet).card = pairs (G ⊓ K) := by
  rw [← pairs_closed (inf_le_inf_right K h)]
  congr 2
  ext f
  simp only [mem_filter, mem_closed, SimpleGraph.edgeSet_inf, Set.mem_inter_iff]
  tauto

namespace Run

variable {N : ℕ} {St : ℕ → State V S} {u v : ℕ → V}

/-- **One turn:** claims, threats and Maker's pair inside `K` are different pairs. -/
lemma account (h : Run p N St u v) (K : SimpleGraph V) {t : ℕ} (ht : t < N) :
    pairs ((St (t + 1)).free ⊓ K) + claimsIn St u v K t + thrIn St K t (u t) (v t) + thrIn St K t (v t) (u t) +
      (if K.Adj (u t) (v t) then 1 else 0) = pairs ((St t).free ⊓ K) := by
  have hT := h.turn t ht
  have h1 := pairs_after (St t).toPos hT.free_uv K
  have h2 := pairs_inf_closed (K := K) hT.answer.le
  unfold claimsIn claims thrIn
  omega

/-- **(Rect), with all closings.** In an interval of turns, `(1 - η) Σ c` over Maker's pairs in `K`, all threats
closed in `K`, Maker's pairs in `K` and the pairs of `K` that are left free are together at most the pairs of `K`
that were free at the start, plus the error. -/
theorem rect_all (h : Run p N St u v) {K : SimpleGraph V} {q : ℕ} {η B : ℝ} {i t : ℕ} (it : i ≤ t) (tN : t ≤ N)
    (hP : Pays q η B St u v K i t) : (1 - η) * duesIn q St u v K i t +
      ∑ j ∈ Ico i t, ((thrIn St K j (u j) (v j) : ℝ) + thrIn St K j (v j) (u j)) + playedIn u v K i t +
        pairs ((St t).free ⊓ K) ≤ pairs ((St i).free ⊓ K) + B := by
  have key : ∑ j ∈ Ico i t, claimsIn St u v K j + ∑ j ∈ Ico i t, (thrIn St K j (u j) (v j) +
      thrIn St K j (v j) (u j)) + playedIn u v K i t + pairs ((St t).free ⊓ K) = pairs ((St i).free ⊓ K) := by
    unfold playedIn
    rw [card_filter]
    clear hP
    induction t, it using Nat.le_induction with
    | base => simp
    | succ t it ih =>
      have := ih (by omega)
      have := h.account K (show t < N by omega)
      rw [sum_Ico_succ_top it, sum_Ico_succ_top it, sum_Ico_succ_top it]
      omega
  have key := congrArg (Nat.cast (R := ℝ)) key
  push_cast at key
  unfold Pays at hP
  linarith

lemma maker_not_free (h : Run p N St u v) {t : ℕ} (ht : t ≤ N) :
    ∀ a b, (St t).maker.Adj a b → ¬ (St t).free.Adj a b := by
  induction t with
  | zero => rw [h.start]; intro a b h1; exact absurd h1 (by simp [begin])
  | succ t ih => exact (h.turn t ht).answer.maker_not_free (ih (by omega))

lemma free_le (h : Run p N St u v) {s t : ℕ} (hst : s ≤ t) (ht : t ≤ N) : (St t).free ≤ (St s).free := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t hst ih => exact (h.turn t ht).answer.free_le.trans (ih (by omega))

/-! ### Rows -/

lemma deg_zero (h : Run p N St u v) (x : V) : deg (St 0).toPos x = 0 := by
  rw [h.start]; simp [deg, begin]

lemma deg_succ (h : Run p N St u v) (x : V) {t : ℕ} (ht : t < N) : deg (St (t + 1)).toPos x =
    deg (St t).toPos x + if (starAt x).Adj (u t) (v t) then 1 else 0 := by
  have hT := (h.turn t ht).answer
  have hne := hT.free_uv.ne
  by_cases hx : x = u t ∨ x = v t
  · rw [ite_eq_left ⟨hne, hx.imp Eq.symm Eq.symm⟩]
    exact hT.deg_end (h.maker_not_free ht.le) (ends_oth hx)
  · rw [ite_eq_right fun a => hx (a.2.imp Eq.symm Eq.symm), add_zero]
    exact hT.deg_other (fun a => hx (.inl a)) fun a => hx (.inr a)

/-- **The row of `x`,** for every degree: `|F(x)| + q d - d² / 2 ≤ n + B + η q d`. -/
theorem row_le (h : Run p N St u v) {η B : ℝ} (η0 : 0 ≤ η) (x : V) {t : ℕ} (tN : t ≤ N)
    (hP : Pays p.q η B St u v (starAt x) 0 t) :
    ((nbr (St t).free x).card : ℝ) + p.q * deg (St t).toPos x - (deg (St t).toPos x : ℝ) ^ 2 / 2 ≤
      Fintype.card V + B + η * (p.q * deg (St t).toPos x) := by
  have h1 := h.rect_all (Nat.zero_le t) tN hP
  have h2 : (nbr (St t).free x).card ≤ pairs ((St t).free ⊓ starAt x) := nbr_le_pairs _ _
  have h3 : pairs ((St 0).free ⊓ starAt x) ≤ Fintype.card V := (pairs_mono inf_le_right).trans (pairs_star_le x)
  have h2 := (Nat.cast_le (α := ℝ)).2 h2
  have h3 := (Nat.cast_le (α := ℝ)).2 h3
  -- the i-th turn at `x`
  have h4 : ∀ s ≤ t, (p.q : ℝ) * deg (St s).toPos x - (deg (St s).toPos x : ℝ) ^ 2 / 2 ≤
      duesIn p.q St u v (starAt x) 0 s + ∑ j ∈ Ico 0 s, ((thrIn St (starAt x) j (u j) (v j) : ℝ) +
        thrIn St (starAt x) j (v j) (u j)) ∧ duesIn p.q St u v (starAt x) 0 s ≤ p.q * deg (St s).toPos x := by
    intro s hs
    induction s with
    | zero => rw [h.deg_zero]; simp [duesIn]
    | succ s ih =>
      obtain ⟨a, b⟩ := ih (by omega)
      have hT := h.turn s (by omega)
      unfold duesIn at a b ⊢
      rw [sum_Ico_succ_top (Nat.zero_le s), sum_Ico_succ_top (Nat.zero_le s), h.deg_succ x (by omega)]
      have c0 : (0 : ℝ) ≤ thrIn St (starAt x) s (u s) (v s) := Nat.cast_nonneg _
      have c1 : (0 : ℝ) ≤ thrIn St (starAt x) s (v s) (u s) := Nat.cast_nonneg _
      by_cases hx : (starAt x).Adj (u s) (v s)
      · rw [ite_eq_left hx, ite_eq_left hx]
        have d1 : (cl p.q St u v s : ℝ) ≤ p.q := by exact_mod_cast Nat.sub_le _ _
        have d2 : (p.q : ℝ) ≤ cl p.q St u v s + (thrIn St (starAt x) s (u s) (v s) +
            thrIn St (starAt x) s (v s) (u s)) + deg (St s).toPos x := by
          have hx' : x = u s ∨ x = v s := hx.2.imp Eq.symm Eq.symm
          have e1 : ∀ b, thrIn St (starAt x) s x b = (threats (St s).toPos x b).card := fun b => by
            unfold thrIn
            rw [filter_true_of_mem fun w hw => ⟨(mem_threats.1 hw).2.ne, .inl rfl⟩]
          have e2 : ∀ b, (threats (St s).toPos b x).card ≤ deg (St s).toPos x := fun b => card_le_card fun w hw => by
            simp only [mem_filter, mem_univ, true_and]; exact (mem_threats.1 hw).1
          have e3 : cl p.q St u v s + numThreats (St s).toPos (u s) (v s) = p.q := by
            have := hT.enough; unfold cl left; omega
          unfold numThreats at e3
          have e4 : p.q ≤ cl p.q St u v s + (thrIn St (starAt x) s (u s) (v s) +
              thrIn St (starAt x) s (v s) (u s)) + deg (St s).toPos x := by
            rcases hx' with rfl | rfl
            · have := e1 (v s); have := e2 (v s); omega
            · have := e1 (u s); have := e2 (u s); omega
          exact_mod_cast e4
        push_cast
        constructor
        · nlinarith
        · linarith
      · rw [ite_eq_right hx, ite_eq_right hx]
        simp only [add_zero]
        exact ⟨by linarith, b⟩
  obtain ⟨a, b⟩ := h4 t le_rfl
  have h5 := mul_le_mul_of_nonneg_left b η0
  have h6 : (0 : ℝ) ≤ playedIn u v (starAt x) 0 t := Nat.cast_nonneg _
  linarith

/-- **(Row), the degrees.** With `a q² = q² - 2 n` and `a' = a - 2 ε - 4 η > 0`, every degree is at most
`(1 - √a') q` at all times: it grows in steps of `1`, and between `(1 - √a') q` and `(1 + √a') q` the closed pairs at
`x` would be more than `n`. -/
theorem deg_le (h : Run p N St u v) {η ε a a' : ℝ} (η0 : 0 ≤ η) (x : V) (q0 : 0 < p.q)
    (ha : a * (p.q : ℝ) ^ 2 = (p.q : ℝ) ^ 2 - 2 * Fintype.card V) (ha' : a' = a - 2 * ε - 4 * η) (pos : 0 < a')
    (a1 : a' ≤ 1) (step : 1 < 2 * √a' * p.q)
    (hP : ∀ t ≤ N, Pays p.q η (ε * (p.q : ℝ) ^ 2) St u v (starAt x) 0 t) {t : ℕ} (tN : t ≤ N) :
    (deg (St t).toPos x : ℝ) ≤ (1 - √a') * p.q := by
  have q0' : (0 : ℝ) < p.q := by exact_mod_cast q0
  have r1 : √a' ≤ 1 := Real.sqrt_le_one.2 a1
  have r2 : √a' ^ 2 = a' := Real.sq_sqrt pos.le
  have r0 : 0 ≤ √a' := Real.sqrt_nonneg _
  induction t with
  | zero => rw [h.deg_zero]; simp only [Nat.cast_zero]; exact mul_nonneg (by linarith) q0'.le
  | succ t ih =>
    have ih := ih (by omega)
    by_contra hc
    push Not at hc
    have hd : (deg (St (t + 1)).toPos x : ℝ) ≤ deg (St t).toPos x + 1 := by
      rw [h.deg_succ x (by omega)]; push_cast; split_ifs <;> simp
    have key := h.row_le η0 x tN (hP _ tN)
    set d : ℝ := (deg (St (t + 1)).toPos x : ℝ) with hd'
    have F0 : (0 : ℝ) ≤ (nbr (St (t + 1)).free x).card := Nat.cast_nonneg _
    have k1 : d < (1 + √a') * p.q := by linarith
    have k2 : d ≤ 2 * p.q := by nlinarith
    have k3 : η * (p.q * d) ≤ η * (p.q * (2 * p.q)) := by gcongr
    have k4 : ((p.q : ℝ) - d) ^ 2 < (√a' * p.q) ^ 2 := by
      apply sq_lt_sq'
      · linarith
      · linarith
    rw [mul_pow, r2, ha'] at k4
    nlinarith

/-- **(Row), the free mass:** `|F(x)| ≤ ((q - d)² - a q²) / 2 + (ε + η) q²` if `d ≤ q`. -/
theorem free_mass (h : Run p N St u v) {η ε a : ℝ} (η0 : 0 ≤ η) (x : V)
    (ha : a * (p.q : ℝ) ^ 2 = (p.q : ℝ) ^ 2 - 2 * Fintype.card V) {t : ℕ} (tN : t ≤ N)
    (hP : Pays p.q η (ε * (p.q : ℝ) ^ 2) St u v (starAt x) 0 t) (hd : (deg (St t).toPos x : ℝ) ≤ p.q) :
    ((nbr (St t).free x).card : ℝ) ≤ (((p.q : ℝ) - deg (St t).toPos x) ^ 2 - a * (p.q : ℝ) ^ 2) / 2 +
      (ε + η) * (p.q : ℝ) ^ 2 := by
  have key := h.row_le η0 x tN hP
  have k3 : η * (p.q * (deg (St t).toPos x : ℝ)) ≤ η * (p.q * p.q) := by gcongr
  nlinarith

/-! ### Sparse -/

/-- Maker's pairs in `K` are as many as the turns in `K`. -/
lemma played_eq (h : Run p N St u v) (K : SimpleGraph V) {t : ℕ} (tN : t ≤ N) :
    playedIn u v K 0 t = pairs ((St t).maker ⊓ K) := by
  induction t with
  | zero =>
    rw [h.start, pairs_eq_zero (by simp [begin])]; simp [playedIn]
  | succ t ih =>
    have ih := ih (by omega)
    have hT := (h.turn t tN).answer
    have hnot : ¬ (St t).maker.Adj (u t) (v t) := fun a => h.maker_not_free (by omega) _ _ a hT.free_uv
    unfold playedIn at ih ⊢
    rw [card_filter] at ih ⊢
    rw [sum_Ico_succ_top (Nat.zero_le t), ih]
    have e := pairs_delete ((St (t + 1)).maker ⊓ K) (u t) (v t)
    have e1 : ((St (t + 1)).maker ⊓ K).deleteEdges {s(u t, v t)} = (St t).maker ⊓ K := by
      ext a b
      rw [SimpleGraph.deleteEdges_adj, SimpleGraph.inf_adj, SimpleGraph.inf_adj, hT.maker_adj, Set.mem_singleton_iff,
        Sym2.eq_iff]
      unfold Ends
      constructor
      · rintro ⟨⟨a | a, b⟩, c⟩
        · exact ⟨a, b⟩
        · exact absurd a c
      · rintro ⟨a, b⟩
        refine ⟨⟨.inl a, b⟩, ?_⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hnot a
        · exact hnot a.symm
    have e2 : ((St (t + 1)).maker ⊓ K).Adj (u t) (v t) ↔ K.Adj (u t) (v t) := by
      rw [SimpleGraph.inf_adj, hT.maker_adj]
      exact ⟨fun a => a.2, fun a => ⟨.inr (ends_left _ _), a⟩⟩
    rw [e1] at e
    simp only [e2] at e
    exact e

end Run

/-- Ordered pairs from `A × B` in a graph `M`: those with both ends in `A ∩ B` count twice. -/
lemma ordered (M : SimpleGraph V) (A B : Finset V) : ((A ×ˢ B).filter fun e => M.Adj e.1 e.2).card =
    pairs (M ⊓ rect A B) + pairs (M ⊓ rect (A ∩ B) (A ∩ B)) := by
  set X := (A ×ˢ B).filter fun e => M.Adj e.1 e.2 with hX
  set Y := (B ×ˢ A).filter fun e => M.Adj e.1 e.2 with hY
  have e1 : (univ.filter fun e : V × V => (M ⊓ rect A B).Adj e.1 e.2) = X ∪ Y := by
    ext ⟨a, b⟩
    simp only [hX, hY, mem_filter, mem_univ, true_and, mem_union, mem_product, SimpleGraph.inf_adj, rect]
    constructor
    · rintro ⟨h, -, h1 | h1⟩
      · exact .inl ⟨h1, h⟩
      · exact .inr ⟨⟨h1.2, h1.1⟩, h⟩
    · rintro (⟨h1, h⟩ | ⟨h1, h⟩)
      · exact ⟨h, h.ne, .inl h1⟩
      · exact ⟨h, h.ne, .inr ⟨h1.2, h1.1⟩⟩
  have e2 : (univ.filter fun e : V × V => (M ⊓ rect (A ∩ B) (A ∩ B)).Adj e.1 e.2) = X ∩ Y := by
    ext ⟨a, b⟩
    simp only [hX, hY, mem_filter, mem_univ, true_and, mem_inter, mem_product, SimpleGraph.inf_adj, rect]
    constructor
    · rintro ⟨h, -, h1⟩; tauto
    · rintro ⟨⟨h1, h⟩, h2, -⟩; exact ⟨h, h.ne, by tauto⟩
  have e3 : Y.card = X.card := by
    refine card_bij (fun e _ => (e.2, e.1)) ?_ ?_ ?_
    · rintro ⟨a, b⟩ h
      simp only [hX, hY, mem_filter, mem_product] at h ⊢
      exact ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩
    · rintro ⟨a, b⟩ _ ⟨c, d⟩ _ h; simp only [Prod.mk.injEq] at h ⊢; tauto
    · rintro ⟨a, b⟩ h
      simp only [hX, hY, mem_filter, mem_product] at h ⊢
      exact ⟨(b, a), ⟨⟨h.1.2, h.1.1⟩, h.2.symm⟩, rfl⟩
  have e4 := card_union_add_card_inter X Y
  have h1 : 2 * pairs (M ⊓ rect A B) = (X ∪ Y).card := (two_pairs _).trans (by rw [← e1]; congr!)
  have h2 : 2 * pairs (M ⊓ rect (A ∩ B) (A ∩ B)) = (X ∩ Y).card := (two_pairs _).trans (by rw [← e2]; congr!)
  omega

lemma pairs_rect_two (A B : Finset V) :
    pairs (rect A B) + pairs (rect (A ∩ B) (A ∩ B)) ≤ A.card * B.card := by
  obtain ⟨K, hK⟩ : ∃ K : SimpleGraph V, K = ⊤ := ⟨_, rfl⟩
  have h := ordered K A B
  rw [show ∀ G : SimpleGraph V, K ⊓ G = G from fun G => by rw [hK, top_inf_eq],
    show ∀ G : SimpleGraph V, K ⊓ G = G from fun G => by rw [hK, top_inf_eq]] at h
  rw [← h, ← card_product]
  exact card_filter_le _ _

/-- **(Sparse).** If every turn before `t` had `c ≥ c₀ q`, then at time `t` at most `2 (|A| |B| + 2 B₀) / (c₀ q)`
ordered pairs `(x, y)`, `x ∈ A`, `y ∈ B`, are pairs of Maker. `A` and `B` may overlap. `B₀ = ε n²` is the error of the
rectangles. -/
theorem Run.sparse {N : ℕ} {St : ℕ → State V S} {u v : ℕ → V} (h : Run p N St u v) {η B₀ c₀ : ℝ} (hη : η ≤ 1 / 2)
    {t : ℕ} (tN : t ≤ N) (many : ∀ j < t, c₀ * p.q ≤ cl p.q St u v j) (A B : Finset V)
    (hc : 0 < c₀ * p.q) (hP : ∀ A B : Finset V, Pays p.q η B₀ St u v (rect A B) 0 t) :
    (((A ×ˢ B).filter fun e => (St t).maker.Adj e.1 e.2).card : ℝ) ≤
      2 * (A.card * B.card + 2 * B₀) / (c₀ * p.q) := by
  have low : ∀ K, c₀ * p.q * (playedIn u v K 0 t : ℝ) ≤ duesIn p.q St u v K 0 t := by
    intro K
    unfold playedIn duesIn
    rw [card_filter]; push_cast; rw [mul_sum]
    refine sum_le_sum fun j hj => ?_
    split_ifs
    · rw [mul_one]; exact many j (mem_Ico.1 hj).2
    · simp
  have one : ∀ A B : Finset V, c₀ * p.q * (playedIn u v (rect A B) 0 t : ℝ) / 2 ≤ pairs (rect A B) + B₀ := by
    intro A B
    have h1 := h.rect_all (Nat.zero_le t) tN (hP A B)
    have h2 := low (rect A B)
    have h3 : (pairs ((St 0).free ⊓ rect A B) : ℝ) ≤ pairs (rect A B) := by
      exact_mod_cast pairs_mono inf_le_right
    have h4 : (0 : ℝ) ≤ ∑ j ∈ Ico 0 t, ((thrIn St (rect A B) j (u j) (v j) : ℝ) +
        thrIn St (rect A B) j (v j) (u j)) := by positivity
    have h5 : (0 : ℝ) ≤ pairs ((St t).free ⊓ rect A B) := Nat.cast_nonneg _
    have h6 : (0 : ℝ) ≤ playedIn u v (rect A B) 0 t := Nat.cast_nonneg _
    have h7 : 0 ≤ duesIn p.q St u v (rect A B) 0 t := (mul_nonneg hc.le h6).trans h2
    nlinarith
  rw [ordered, ← h.played_eq _ tN, ← h.played_eq _ tN, le_div_iff₀ hc]
  have a := one A B
  have b := one (A ∩ B) (A ∩ B)
  have d := (Nat.cast_le (α := ℝ)).2 (pairs_rect_two A B)
  push_cast at d ⊢
  linarith

end TestRule

import SlowTests

/-!
# Counting lemma: the turn exists, and the statement for Breaker's claims

`F` are the free pairs, `H` the threats, `D` the claims of a turn (direct ones `D₁`, best ones `D₂`).
-/

namespace SlowTests

open Finset

variable {T E : Type*} [Fintype T] {w κ : T → ℝ} {g : T → E → ℝ}

/-- `k` best claims can be made one after the other as long as `k` pairs are free. -/
lemma exists_best [Finite E] (w κ : T → ℝ) (g : T → E → ℝ) : ∀ (k : ℕ) (F : Set E) (P : T → ℝ), k ≤ F.ncard →
    ∃ D : Finset E, ↑D ⊆ F ∧ D.card = k ∧
      Closings w κ g k F P (F \ ↑D) fun τ => P τ - ∑ f ∈ D, g τ f := by
  classical
  intro k
  induction k with
  | zero => intro F P _; exact ⟨∅, by simp, rfl, by simpa using Closings.done F P⟩
  | succ k ih =>
    intro F P hk
    have ne : F.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    obtain ⟨f, hf, hmax⟩ := Set.exists_max_image F (val w κ g P) (Set.toFinite _) ne
    have card : k ≤ (F \ {f}).ncard := by
      rw [Set.ncard_sdiff_singleton_of_mem hf]; omega
    obtain ⟨D, sub, cd, cl⟩ := ih (F \ {f}) (fun τ => P τ - g τ f) card
    have fD : f ∉ D := fun h => (sub h).2 rfl
    refine ⟨insert f D, ?_, by rw [card_insert_of_notMem fD, cd], ?_⟩
    · intro x hx
      rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with rfl | h
      · exact hf
      · exact (sub h).1
    · have e1 : F \ ↑(insert f D) = (F \ {f}) \ ↑D := by
        ext x; simp only [Finset.coe_insert, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
      have e2 : (fun τ => P τ - ∑ f' ∈ insert f D, g τ f') =
          fun τ => P τ - g τ f - ∑ f' ∈ D, g τ f' := by
        funext τ; rw [sum_insert fD]; ring
      rw [e1, e2]
      exact .best f hf hmax cl

/-- Threats and direct claims come first; they may be any pairs, each taking off any amount `≥ 0`. -/
lemma closings_after {k : ℕ} {F' : Set E} {P' : T → ℝ} [DecidableEq E] (a : T → E → ℝ)
    (a0 : ∀ τ f, 0 ≤ a τ f) (H : Finset E) : ∀ (F : Set E) (P : T → ℝ),
    Closings w κ g k (F \ ↑H) (fun τ => P τ - ∑ f ∈ H, a τ f) F' P' → Closings w κ g k F P F' P' := by
  induction H using Finset.induction_on with
  | empty => intro F P h; simpa using h
  | insert f H fH ih =>
    intro F P h
    refine .other f (P₁ := fun τ => P τ - a τ f) (fun τ => sub_le_self _ (a0 τ f)) (ih _ _ ?_)
    have e1 : F \ ↑(insert f H) = (F \ {f}) \ ↑H := by
      ext x; simp only [Finset.coe_insert, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    have e2 : (fun τ => P τ - ∑ f' ∈ insert f H, a τ f') =
        fun τ => P τ - a τ f - ∑ f' ∈ H, a τ f' := by
      funext τ; rw [sum_insert fH]; ring
    rwa [e1, e2] at h

/-- What happens in one turn, without the numbers `P`: Maker takes `e`, Breaker closes the threats `H`, makes
the claims `D`, `c` in number. -/
structure Moves (F F' : Set E) (e : E) (H D : Finset E) (c : ℕ) : Prop where
  free : e ∈ F
  threats : ↑H ⊆ F \ {e}
  claims : ↑D ⊆ (F \ {e}) \ ↑H
  card : D.card = c
  after : F' = ((F \ {e}) \ ↑H) \ ↑D

variable {ℓ : T → ℝ} {q η θ : ℝ}

/-- **The rule can be followed.** For any threats `H` and any direct claims `D₁`, at most `θ c` of the `c`
claims, there are further claims that make the turn a turn of the rule. The numbers `P` lose exactly the
weight of all claims, before the reflection. -/
theorem exists_turn [Finite E] [DecidableEq E] (w : T → ℝ) (g g' : T → E → ℝ) (g'0 : ∀ τ f, 0 ≤ g' τ f)
    (P : T → ℝ) (F : Set E) (e : E) (H D₁ : Finset E) (c : ℕ) (he : e ∈ F) (hH : ↑H ⊆ F \ {e})
    (hD : ↑D₁ ⊆ (F \ {e}) \ ↑H) (d1 : (D₁.card : ℝ) ≤ θ * c) (d2 : D₁.card ≤ c)
    (room : c ≤ ((F \ {e}) \ ↑H).ncard) (cq : (c : ℝ) ≤ q)
    (slow : ∀ τ, ∀ f ∈ F, g' τ f ≤ g τ f + ℓ τ) :
    ∃ (D : Finset E) (F' : Set E), D₁ ⊆ D ∧ Moves F F' e H D c ∧
      Turn κ ℓ q η θ w (fun τ => w τ * (1 - q * ℓ τ * κ τ)) g g' P (fun τ => P τ + (1 - η) * c * g τ e)
        (fun τ => P τ + (1 - η) * c * g τ e - ∑ f ∈ D, g' τ f)
        (fun τ => max 0 (P τ + (1 - η) * c * g τ e - ∑ f ∈ D, g' τ f)) F F' e c := by
  set w' : T → ℝ := fun τ => w τ * (1 - q * ℓ τ * κ τ)
  set Pa : T → ℝ := fun τ => P τ + (1 - η) * c * g τ e
  set G := (F \ {e}) \ (↑H : Set E) with hG
  have left : c - D₁.card ≤ (G \ ↑D₁).ncard := by
    rw [Set.ncard_sdiff hD (Set.toFinite _), Set.ncard_coe_finset]; omega
  obtain ⟨D₂, sub, cd, cl⟩ := exists_best w' κ g' (c - D₁.card) (G \ ↑D₁)
    (fun τ => Pa τ - ∑ f ∈ D₁, g' τ f) left
  have dis : Disjoint D₁ D₂ := disjoint_left.2 fun x h1 h2 => (sub h2).2 h1
  have e1 : G \ ↑(D₁ ∪ D₂) = (G \ ↑D₁) \ ↑D₂ := by
    ext x; simp only [Finset.coe_union, Set.mem_sdiff, Set.mem_union]; tauto
  have e2 : (fun τ => Pa τ - ∑ f ∈ D₁ ∪ D₂, g' τ f) =
      fun τ => Pa τ - ∑ f ∈ D₁, g' τ f - ∑ f ∈ D₂, g' τ f := by
    funext τ; rw [sum_union dis]; ring
  have all : Closings w' κ g' (c - D₁.card) (F \ {e}) Pa (G \ ↑(D₁ ∪ D₂))
      fun τ => Pa τ - ∑ f ∈ D₁ ∪ D₂, g' τ f := by
    rw [e1, e2]
    refine closings_after (fun _ _ => 0) (fun _ _ => le_rfl) H _ _ ?_
    simp only [sum_const_zero, sub_zero]
    exact closings_after g' g'0 D₁ _ _ cl
  refine ⟨D₁ ∪ D₂, G \ ↑(D₁ ∪ D₂), subset_union_left, ⟨he, hH, ?_, ?_, rfl⟩,
    ⟨he, cq, rfl, slow, rfl, ⟨c - D₁.card, ?_, ?_, all⟩, rfl⟩⟩
  · intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · exact hD h
    · exact (sub h).1
  · rw [card_union_of_disjoint dis, cd]; omega
  · rw [Nat.cast_sub d2]; linarith
  · exact_mod_cast Nat.sub_le _ _

variable {K : ℝ} {N : ℕ} {W : ℕ → T → ℝ} {G : ℕ → T → E → ℝ} {P Pa Pb : ℕ → T → ℝ} {F : ℕ → Set E}
  {e : ℕ → E} {c : ℕ → ℕ} {D : ℕ → Finset E}

/-- **Theorem 1.** In every interval `i, …, t - 1` of turns and for every test, Breaker's claims weigh at least
`(1 - η)` times the sum of `c · g(e)` over Maker's edges, up to the error `B`. Here `g(e)` is taken just before
Maker's edge and the weight of a claim just after the edge of its turn. -/
theorem Play.claims [Finite E] (p : Play κ ℓ q η θ N W G P Pa Pb F e fun t => (c t : ℝ))
    (h : Fits κ ℓ q η θ K N (W 0) G fun t => (c t : ℝ))
    (took : ∀ t < N, ∀ τ, Pa t τ - Pb t τ = ∑ f ∈ D t, G (t + 1) τ f) (τ : T) {B : ℝ}
    (hB : Real.log (2 * (N + 1) * (∑ σ, W 0 σ) / W 0 τ) + 2 * (q * ℓ τ * κ τ) * N ≤ κ τ * B)
    {i t : ℕ} (it : i ≤ t) (tN : t ≤ N) :
    (1 - η) * ∑ j ∈ Ico i t, (c j : ℝ) * G j τ (e j) - B ≤ ∑ j ∈ Ico i t, ∑ f ∈ D j, G (j + 1) τ f := by
  have A0 : 0 < ∑ σ, W 0 σ := sum_pos (fun σ _ => h.w0 σ) ⟨τ, mem_univ τ⟩
  have b := p.bound h τ tN
  have tN' : (t : ℝ) ≤ N := by exact_mod_cast tN
  have x0 : 0 ≤ 2 * (q * ℓ τ * κ τ) := by
    have := h.q1; have := h.ℓ0 τ; have := h.κ0 τ; positivity
  have l : Real.log (2 * (t + 1) * (∑ σ, W 0 σ) / W 0 τ) ≤ Real.log (2 * (N + 1) * (∑ σ, W 0 σ) / W 0 τ) := by
    have := h.w0 τ
    refine Real.log_le_log (by positivity) ?_
    gcongr
  have PB : P t τ ≤ B := le_of_mul_le_mul_left (by nlinarith) (h.κ0 τ)
  have s := p.interval τ it tN
  have r : ∑ j ∈ Ico i t, ((1 - η) * (c j : ℝ) * G j τ (e j) - (Pa j τ - Pb j τ)) =
      (1 - η) * ∑ j ∈ Ico i t, (c j : ℝ) * G j τ (e j) - ∑ j ∈ Ico i t, ∑ f ∈ D j, G (j + 1) τ f := by
    rw [sum_sub_distrib, mul_sum]
    congr 1
    · exact sum_congr rfl fun j _ => by ring
    · exact sum_congr rfl fun j hj => took j ((mem_Ico.1 hj).2.trans_le tN) τ
  rw [r] at s
  linarith

end SlowTests

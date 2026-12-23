import FoxLi.Rows

set_option linter.unusedSectionVars false

/-! From the parts found by the search to an `Arena`, and so to an embedding. -/

namespace FoxLi
open Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def qk (p : Sp) (k : ℕ) : ℝ := if k < p.b then 2 / p.ϑw else 2 / p.ϑs
noncomputable def Jk (p : Sp) (k : ℕ) : ℝ := if k < p.b then p.ϑw / p.ϑs else 1

/-- The numerical inequalities used by the embedding, in terms of the depth of a leaf. -/
structure Nums (p : Sp) (a t : ℕ → ℕ) (lam Wk : ℕ → ℝ) (n d Rm Ac lo N m B : ℕ)
    (P δ η κ s0 ε α Km ε' ζ τ c1 G e1 Wm : ℝ) : Prop where
  hn : 1 ≤ n
  hR : 1 ≤ Rm
  ϑs0 : 0 < p.ϑs
  ϑsw : p.ϑs ≤ p.ϑw
  ϑw1 : p.ϑw ≤ 1
  a1 : ∀ k, 1 ≤ a k
  ah : ∀ k, p.h ≤ k → a k ≤ 1
  hP : 1 ≤ P
  hδ : 0 ≤ δ
  hη : 0 < η
  hκ : 0 < κ
  hm : 1 < m * η ^ 2
  hα : 0 ≤ α
  hB : N * (α * P) ≤ κ * B
  hW : ∀ k, 0 ≤ Wk k
  hWm : ∀ k ≤ p.h, Wk k ≤ Wm
  hlam : ∀ k, 0 ≤ lam k
  hKm : ∀ k, qk p k * Jk p k * Jk p k ≤ Km
  hKP : P ≤ Km
  hζ : 0 < ζ
  hζ1 : ζ < 1
  hτ : τ < 1
  hc1 : 0 ≤ c1
  s00 : 0 < s0
  hε : 0 ≤ ε
  atom : ∀ k ≤ p.h, 2 / s0 * Jk p k ^ t k * P ^ d * (qk p k ^ a k * Jk p k ^ t k * 2) ≤ α
  norm2 : (1 / (1 - ζ)) ^ n ≤ 2
  norm1 : (1 / (1 - ζ)) ^ (Rm + 2) / (1 - τ) ≤ 1 + 1 / (4 * n)
  room : ∀ k ≤ p.h, Km * (qk p k ^ a k * Jk p k ^ t k * 2) ^ 2 ≤ ε' * Wk k
  excl : n * α + n * Rm * (ε' / ζ + α * α * δ / ζ) ≤ τ
  hG1 : 1 ≤ G
  hG : ∀ k ≤ p.h, 1 + lam k * (n * P) ≤ G
  errs : c1 * (n * (Rm * (α * α * G ^ (Rm + 2) * δ)))
      + n ^ 2 * Rm ^ 2 * (2 * P * Km * (α * α * δ))
      + n ^ 2 * (Rm * (Wm * (2 * loss N α P δ η κ m))) ≤ 1 / (8 * n)
  lossy : ∀ (r : ℕ) (kf : Fin r → ℕ) (T : Finset (Fin r)), (∀ i ∈ T, kf i < p.b) →
    lo ≤ ∑ i ∈ T, a (kf i) + d → 1 ≤ c1 * ∏ i ∈ T, (1 + lam (kf i) * (t (kf i) + 1))
  rem1 : n ^ 2 * p.gs ≤ 1 / 4
  rem2 : ∀ k < p.b, d * p.f k ≤ (t k + 1) / 4
  pot1 : ∀ k < p.b, lam k * (d * (2 * p.f k)) ≤ a k * e1
  pot1' : e1 * Ac ≤ 1 / 2
  e10 : 0 ≤ e1
  pot1'' : c1 * n * 2 ≤ 1 / 16
  pot2 : n ^ 2 * Rm ^ 2 * (4 * P * ε) ≤ 1 / 16
  pot3 : ∀ k < p.h, n ^ 2 * Rm * (Wk k * ((2 * Jk p k ^ t k) ^ 2 * (16 * p.ρ k) / Km)) ≤ 1 / 8

namespace Nums
variable {p : Sp} {a t : ℕ → ℕ} {lam Wk : ℕ → ℝ} {n d Rm Ac lo N m B : ℕ}
  {P δ η κ s0 ε α Km ε' ζ τ c1 G e1 Wm : ℝ}

lemma ϑw0 (A : Nums p a t lam Wk n d Rm Ac lo N m B P δ η κ s0 ε α Km ε' ζ τ c1 G e1 Wm) :
    0 < p.ϑw := A.ϑs0.trans_le A.ϑsw

lemma q1 (A : Nums p a t lam Wk n d Rm Ac lo N m B P δ η κ s0 ε α Km ε' ζ τ c1 G e1 Wm) (k : ℕ) :
    1 ≤ qk p k := by
  have h1 := A.ϑs0; have h2 := A.ϑw0; have h3 := A.ϑsw; have h4 := A.ϑw1
  unfold qk; split_ifs
  · rw [le_div_iff₀ h2]; linarith
  · rw [le_div_iff₀ h1]; linarith

lemma J1 (A : Nums p a t lam Wk n d Rm Ac lo N m B P δ η κ s0 ε α Km ε' ζ τ c1 G e1 Wm) (k : ℕ) :
    1 ≤ Jk p k := by
  have h1 := A.ϑs0; have h3 := A.ϑsw
  unfold Jk; split_ifs
  · rw [le_div_iff₀ h1]; linarith
  · exact le_rfl

end Nums

lemma const_two (n : ℕ) (c : ℝ) : ∑ _x : Fin n, ∑ _y : Fin n, c = (n:ℝ) ^ 2 * c := by
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Covers of the sparse pairs in one bin. -/
lemma exists_cov {E : Bool → V → V → ℝ} {S : Finset V} {z : ℕ} {ϑ g : ℝ} (hz : 0 < z) (hg : 0 < g)
    (hS : 0 < S.card) (c : Prop) (h : ¬ (c ∧ Nonempty (Pack E S z ϑ g))) :
    ∃ C ⊆ S, (C.card : ℝ) ≤ g * S.card ∧ (¬ c → C = ∅) ∧
      (c → ∀ X Y, X ⊆ S \ C → Y ⊆ S \ C → ¬ Thin E z ϑ X Y) := by
  by_cases hc : c
  · rcases pack_or_cover E S hz ϑ hg hS with h' | ⟨C, h1, h2, h3⟩
    · exact absurd ⟨hc, h'⟩ h
    · exact ⟨C, h1, h2, fun h => absurd hc h, fun _ => h3⟩
  · exact ⟨∅, empty_subset _, by simp; positivity, fun _ => rfl, fun h => absurd h hc⟩

variable {L M S T bb a0 m B Pn : ℕ} {ηs δ η κ : ℝ}

set_option maxHeartbeats 1600000 in
theorem build (X : Host V L M T Pn bb a0 S m B ηs δ η κ) (hS : 0 < S) (hηs : ηs < 1)
    (col : Sym2 V → Bool) (p : Sp) {π : Pth L M} (hπ : π.length < T)
    {a t : ℕ → ℕ} {lam Wk : ℕ → ℝ} {n d Rm Ac lo : ℕ} {s0 ε α Km ε' ζ τ c1 G e1 Wm : ℝ}
    (Nm : Nums p a t lam Wk n d Rm Ac lo (Fintype.card V) m B Pn δ η κ s0 ε α Km ε' ζ τ c1 G e1 Wm)
    (c : Bool) {r : ℕ} (Sf : Fin r → Finset V) (kf : Fin r → ℕ)
    (hk : ∀ i, kf i ≤ p.h) (hsub : ∀ i, Sf i ⊆ X.W π) (hs0 : ∀ i, s0 ≤ (Sf i).card)
    (hbig : ∀ i, kf i < p.h → 1 ≤ (Sf i).card * p.ρ (kf i))
    (hpw : ∀ i i', i ≠ i' → cross ((X.field hS hηs col).Ed π c) (unif (Sf i)) (unif (Sf i')) ≤ ε)
    (hlo : lo ≤ ∑ i, a (kf i)) (hAc : ∑ i, a (kf i) ≤ Ac) (hr : r ≤ Rm) (hr0 : 0 < r)
    (E : Fin n → Fin n → Prop) (E_lt : ∀ z y, E z y → z < y) (hdeg : ∀ y, #{z | E z y} ≤ d)
    (bn : Fin n → Fin n → Fin L)
    (hbn : ∀ z y, E z y → ∀ i, ¬ (X.field hS hηs col).Bs p π (bn z y) (Sf i) (kf i) ∧
      ¬ (X.field hS hηs col).Bw p π (bn z y) (Sf i) (kf i)) :
    ∃ φ : Fin n → V, Function.Injective φ ∧ ∀ z y, E z y →
      ∃ τ, X.tm s(φ z, φ y) = some τ ∧ Under π (bn z y) τ ∧ col s(φ z, φ y) = c := by
  set H := X.field hS hηs col with hH
  have Scard : ∀ i, (0:ℝ) < (Sf i).card := fun i => Nm.s00.trans_le (hs0 i)
  have Scard' : ∀ i, 0 < (Sf i).card := fun i => by exact_mod_cast Scard i
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Nm.hn
  have hR : (1:ℝ) ≤ Rm := by exact_mod_cast Nm.hR
  have hrR : (r:ℝ) ≤ Rm := by exact_mod_cast hr
  let z : Fin r → ℕ := fun i => p.tz (Sf i) (kf i)
  have z0 : ∀ i, 0 < z i := fun i => Sp.tz_pos (Scard i) _
  -- covers
  have cs : ∀ x y i, ∃ C ⊆ Sf i, (C.card : ℝ) ≤ p.gs * (Sf i).card ∧
      (E x y → kf i < p.h → ∀ X Y, X ⊆ Sf i \ C → Y ⊆ Sf i \ C →
        ¬ Thin (H.EB π (bn x y)) (z i) p.ϑs X Y) := by
    intro x y i
    by_cases hE : E x y
    · obtain ⟨C, h1, h2, -, h4⟩ := exists_cov (z0 i) p.gs0 (Scard' i) (kf i < p.h) (hbn x y hE i).1
      exact ⟨C, h1, h2, fun _ => h4⟩
    · exact ⟨∅, empty_subset _, by have := p.gs0; simp; positivity, fun h => absurd h hE⟩
  have cw : ∀ x y i, ∃ C ⊆ Sf i, (C.card : ℝ) ≤ p.f (kf i) * (Sf i).card ∧
      (¬ kf i < p.b → C = ∅) ∧
      (E x y → kf i < p.b → ∀ X Y, X ⊆ Sf i \ C → Y ⊆ Sf i \ C →
        ¬ Thin (H.EB π (bn x y)) (z i) p.ϑw X Y) := by
    intro x y i
    by_cases hE : E x y
    · obtain ⟨C, h1, h2, h3, h4⟩ := exists_cov (z0 i) (p.f0 (kf i)) (Scard' i) (kf i < p.b)
        (hbn x y hE i).2
      exact ⟨C, h1, h2, h3, fun _ => h4⟩
    · exact ⟨∅, empty_subset _, by have := p.f0 (kf i); simp; positivity, fun _ => rfl,
        fun h => absurd h hE⟩
  choose Cs Cs1 Cs2 Cs3 using cs
  choose Cw Cw1 Cw2 Cw3 Cw4 using cw
  -- cleaned parts
  let U : Fin r → Finset V := fun i =>
    (univ.filter fun e : Fin n × Fin n => E e.1 e.2).biUnion fun e => Cs e.1 e.2 i
  let mk : Fin n → Fin r → V → ℕ := fun y i v => #{x | E x y ∧ v ∈ Cw x y i}
  let S' : Fin n → Fin r → Finset V := fun y i =>
    (Sf i \ U i).filter fun v => mk y i v ≤ t (kf i)
  have S'sub : ∀ y i, S' y i ⊆ Sf i := fun y i => (filter_subset _ _).trans sdiff_subset
  have Ucard : ∀ i, ((U i).card : ℝ) ≤ (Sf i).card / 4 := by
    intro i
    have h1 : ((U i).card : ℝ) ≤ ∑ e ∈ (univ.filter fun e : Fin n × Fin n => E e.1 e.2),
        ((Cs e.1 e.2 i).card : ℝ) := by exact_mod_cast card_biUnion_le
    refine h1.trans ?_
    refine (sum_le_sum fun e _ => Cs2 e.1 e.2 i).trans ?_
    rw [sum_const, nsmul_eq_mul]
    have : (#(univ.filter fun e : Fin n × Fin n => E e.1 e.2) : ℝ) ≤ (n:ℝ) ^ 2 := by
      have := card_le_univ (univ.filter fun e : Fin n × Fin n => E e.1 e.2)
      rw [Fintype.card_prod, Fintype.card_fin] at this
      rw [sq]; exact_mod_cast this
    have h2 : (n:ℝ) ^ 2 * (p.gs * (Sf i).card) ≤ 1 / 4 * (Sf i).card := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right Nm.rem1 (Scard i).le
    have h3 := mul_le_mul_of_nonneg_right this (mul_pos p.gs0 (Scard i)).le
    linarith
  have Mcard : ∀ y i, (#((Sf i).filter fun v => ¬ mk y i v ≤ t (kf i)) : ℝ) ≤ (Sf i).card / 4 := by
    intro y i
    by_cases hb : kf i < p.b
    · set Q := (Sf i).filter fun v => ¬ mk y i v ≤ t (kf i)
      have h1 : ((t (kf i) : ℝ) + 1) * Q.card ≤ ∑ v ∈ Sf i, (mk y i v : ℝ) := by
        calc _ = ∑ v ∈ Q, ((t (kf i) : ℝ) + 1) := by rw [sum_const, nsmul_eq_mul]; ring
          _ ≤ ∑ v ∈ Q, (mk y i v : ℝ) := by
              refine sum_le_sum fun v hv => ?_
              have := not_le.mp (mem_filter.mp hv).2
              exact_mod_cast this
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun v _ _ => Nat.cast_nonneg _
      have h2 : ∑ v ∈ Sf i, (mk y i v : ℝ) ≤ d * (p.f (kf i) * (Sf i).card) := by
        have e : ∀ v, (mk y i v : ℝ) = ∑ x ∈ univ.filter (fun x => E x y), ind (v ∈ Cw x y i) := by
          intro v
          simp only [mk]
          rw [← filter_filter, card_filter]; push_cast
          exact sum_congr rfl fun x _ => by unfold ind; split_ifs <;> rfl
        simp only [e]
        rw [sum_comm]
        have : ∀ x ∈ univ.filter (fun x => E x y), ∑ v ∈ Sf i, ind (v ∈ Cw x y i)
            ≤ p.f (kf i) * (Sf i).card := by
          intro x _
          refine le_trans (le_of_eq ?_) (Cw2 x y i)
          have : ∀ v, ind (v ∈ Cw x y i) = if v ∈ Cw x y i then (1:ℝ) else 0 := fun v => by
            unfold ind; split_ifs <;> rfl
          simp only [this, sum_ite_mem, inter_eq_right.mpr (Cw1 x y i), sum_const, nsmul_eq_mul,
            mul_one]
        refine (sum_le_sum this).trans ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg y)
          (mul_pos (p.f0 _) (Scard i)).le
      have h3 := mul_le_mul_of_nonneg_right (Nm.rem2 _ hb) (Scard i).le
      have t0 : (0:ℝ) < (t (kf i) : ℝ) + 1 := by positivity
      refine le_of_mul_le_mul_left ?_ t0
      nlinarith
    · have : (Sf i).filter (fun v => ¬ mk y i v ≤ t (kf i)) = ∅ := by
        refine filter_eq_empty_iff.mpr fun v _ h => h ?_
        simp only [mk]; simp [Cw3 _ _ i hb]
      rw [this]; simp; positivity
  have S'card : ∀ y i, ((Sf i).card : ℝ) / 2 ≤ (S' y i).card := by
    intro y i
    have h1 : (Sf i).card ≤ (S' y i).card + (U i).card +
        #((Sf i).filter fun v => ¬ mk y i v ≤ t (kf i)) := by
      refine le_trans (card_le_card (t := (S' y i ∪ U i) ∪
        (Sf i).filter fun v => ¬ mk y i v ≤ t (kf i)) fun v hv => ?_) ?_
      · simp only [S', mem_union, mem_filter, mem_sdiff]
        by_cases h1 : v ∈ U i <;> by_cases h2 : mk y i v ≤ t (kf i) <;> simp [hv, h1, h2]
      · exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    have h1' : ((Sf i).card : ℝ) ≤ (S' y i).card + (U i).card +
        #((Sf i).filter fun v => ¬ mk y i v ≤ t (kf i)) := by exact_mod_cast h1
    linarith [Ucard i, Mcard y i]
  have S'pos : ∀ y i, (0:ℝ) < (S' y i).card := fun y i =>
    lt_of_lt_of_le (by linarith [Scard i]) (S'card y i)
  have base_le : ∀ y i v, unif (S' y i) v ≤ 2 / (Sf i).card := by
    intro y i v
    unfold unif
    calc _ ≤ 1 / ((S' y i).card : ℝ) := div_le_div_of_nonneg_right (ind_le_one _) (S'pos y i).le
      _ ≤ _ := by
        rw [div_le_div_iff₀ (S'pos y i) (Scard i)]; linarith [S'card y i]
  have base_unif : ∀ y i v, unif (S' y i) v ≤ 2 * unif (Sf i) v := by
    intro y i v
    by_cases hv : v ∈ S' y i
    · have : unif (Sf i) v = 1 / (Sf i).card := by unfold unif; rw [ind_true (S'sub y i hv)]
      rw [this]; refine (base_le y i v).trans (le_of_eq (by ring))
    · have : unif (S' y i) v = 0 := by unfold unif; rw [ind_false hv, zero_div]
      rw [this]; exact mul_nonneg zero_le_two (unif_nonneg _ _)
  have J1 := Nm.J1
  have q1 := Nm.q1
  have Km0 : 0 < Km := lt_of_lt_of_le (by linarith [Nm.hP]) Nm.hKP
  let sh : Finset (Fin r) := univ.filter fun i => kf i < p.b
  have hsh : sh.card ≤ Rm := (card_le_univ sh).trans (by simpa using hr)
  let GG : Fin n → Fin n → V → V → ℝ := fun x y => H.EB π (bn x y) (!c)
  have GG0 : ∀ x y u v, 0 ≤ GG x y u v := fun x y => H.EB0 _ _ _
  have GG1 : ∀ x y u v, GG x y u v ≤ 1 := fun x y u v => ind_le_one _
  have ws := Nm.ϑs0; have ww := Nm.ϑw0
  have c1' : 1 ≤ 1 / (1 - ζ) := by
    rw [le_div_iff₀ (by linarith [Nm.hζ1])]; linarith [Nm.hζ]
  have G0' : 0 ≤ G := by linarith [Nm.hG1]
  have τ1 : 0 < 1 - τ := by linarith [Nm.hτ]
  let A : Arena V (Fin r) n :=
    { E := E
      R := fun x y => X.R π (bn x y)
      Bl := fun x y u v => X.R π (bn x y) u v ∧ u ≠ v ∧ ¬ (u ∈ X.W π ∧ v ∈ X.W π ∧ col s(u, v) = c)
      w := fun x y i u v => if a (kf i) ≤ 1 then 1 else
        wt (GG x y) (Cw x y i) (qk p (kf i)) (2 / p.ϑs) u v
      C := fun x y i => Cw x y i
      base := fun y i => unif (S' y i)
      a := fun i => a (kf i)
      t := fun i => t (kf i)
      d := d
      sh := sh
      lam := fun i => lam (kf i)
      q := fun i => qk p (kf i)
      J := fun i => Jk p (kf i)
      W := fun i => Wk (kf i)
      P := Pn, δ := δ, η := η, κ := κ, α := α, Km := Km, ε := ε', ζ := ζ, τ := τ, c1 := c1, G := G
      m := m, B := B
      E_lt := E_lt
      deg := hdeg
      Bl_sub := fun x y _ u v h => h.1
      spread := fun x y _ => X.spread π _ hπ
      w0 := fun x y i u v => by
        split_ifs
        · exact zero_le_one
        · refine mul_nonneg ?_ (GG0 _ _ _ _)
          split_ifs
          · positivity
          · linarith [q1 (kf i)]
      w_le := fun x y i u v => by
        have h1 := q1 (kf i); have h2 := J1 (kf i)
        have e : ∀ q : Prop, ∀ [Decidable q], (1:ℝ) ≤ (if q then Jk p (kf i) else 1) := by
          intro q _; split_ifs <;> linarith
        have big : 1 ≤ qk p (kf i) * (if u ∈ Cw x y i then Jk p (kf i) else 1) *
            (if v ∈ Cw x y i then Jk p (kf i) else 1) :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 (e _)) (e _)
        by_cases ha : a (kf i) ≤ 1
        · simp only [if_pos ha]; exact big
        · simp only [if_neg ha]
          unfold wt
          refine (mul_le_of_le_one_right ?_ (GG1 x y u v)).trans ?_
          · split_ifs <;> [positivity; linarith]
          by_cases hb : kf i < p.b
          · have e3 : qk p (kf i) * Jk p (kf i) = 2 / p.ϑs := by
              simp only [qk, Jk, if_pos hb]; field_simp
            by_cases hu : u ∈ Cw x y i
            · simp only [hu, true_or, ite_true]
              rw [e3]
              exact le_mul_of_one_le_right (by positivity) (e _)
            · by_cases hv : v ∈ Cw x y i
              · simp only [hu, hv, or_true, ite_true, ite_false, mul_one]; rw [e3]
              · simp [hu, hv]
          · have := Cw3 x y i hb
            simp [this]
      C_sh := fun i hi x y => Cw3 x y i fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
      base0 := fun y i => unif_nonneg _
      base1 := fun y i => by
        have := pair_unif (S' y i) (fun _ => (1:ℝ))
        simp only [pair, mul_one, sum_const, nsmul_eq_mul] at this
        rw [this, div_self (S'pos y i).ne']
      marks := fun y i v h => by
        have hv : v ∈ S' y i := by
          by_contra hv; exact h (by unfold unif; rw [ind_false hv, zero_div])
        exact (mem_filter.mp hv).2
      hP := Nm.hP, hδ := Nm.hδ, hη := Nm.hη, hκ := Nm.hκ, hm := Nm.hm, hB := Nm.hB, hα := Nm.hα
      hq := fun i => q1 _, hJ := fun i => J1 _, hW := fun i => Nm.hW _, hlam := fun i => Nm.hlam _
      hKm := fun i => Nm.hKm _, hKP := Nm.hKP, hζ := Nm.hζ, hζ1 := Nm.hζ1, hτ := Nm.hτ, hc1 := Nm.hc1
      atom := fun y i v => by
        refine le_trans ?_ (Nm.atom (kf i) (hk i))
        have h1 : unif (S' y i) v ≤ 2 / s0 := (base_le y i v).trans
          (div_le_div_of_nonneg_left zero_le_two Nm.s00 (hs0 i))
        have h2 := J1 (kf i); have h3 := q1 (kf i); have h4 := Nm.hP
        gcongr
      norm2 := Nm.norm2
      norm1 := by
        refine le_trans (div_le_div_of_nonneg_right (pow_le_pow_right₀ c1' ?_) τ1.le) Nm.norm1
        exact Nat.add_le_add_right hsh 2
      room := fun i => Nm.room _ (hk i)
      excl := by
        refine le_trans ?_ Nm.excl
        rw [Fintype.card_fin]
        have ε0 : 0 ≤ ε' := by
          have h1 := Nm.room _ (hk ⟨0, hr0⟩)
          have h2 : 0 < Km * (qk p (kf ⟨0, hr0⟩) ^ a (kf ⟨0, hr0⟩) *
              Jk p (kf ⟨0, hr0⟩) ^ t (kf ⟨0, hr0⟩) * 2) ^ 2 := by
            have := J1 (kf ⟨0, hr0⟩); have := q1 (kf ⟨0, hr0⟩); positivity
          have h3 := Nm.hW (kf ⟨0, hr0⟩)
          by_contra hn; push Not at hn
          nlinarith [mul_nonpos_of_nonpos_of_nonneg hn.le h3]
        have : 0 ≤ ε' / ζ + α * α * δ / ζ := by
          have := Nm.hζ; have := Nm.hα; have := Nm.hδ; positivity
        have h5 : (n:ℝ) * r ≤ n * Rm := mul_le_mul_of_nonneg_left hrR (by linarith)
        linarith [mul_le_mul_of_nonneg_right h5 this]
      hG := fun i => Nm.hG _ (hk i)
      errs := by
        refine le_trans ?_ Nm.errs
        rw [Fintype.card_fin]
        have h0 := Nm.hα; have h1 := Nm.hδ; have h2 := Nm.hc1; have h3 := Nm.hP
        have shR : (sh.card : ℝ) ≤ Rm := by exact_mod_cast hsh
        have G1 : G ^ (sh.card + 2) ≤ G ^ (Rm + 2) :=
          pow_le_pow_right₀ Nm.hG1 (Nat.add_le_add_right hsh 2)
        have ls : 0 ≤ loss (Fintype.card V) α Pn δ η κ m := by
          have := Nm.hη; have := Nm.hκ; unfold loss; positivity
        have w3 : ∑ i, Wk (kf i) * (2 * loss (Fintype.card V) α Pn δ η κ m)
            ≤ Rm * (Wm * (2 * loss (Fintype.card V) α Pn δ η κ m)) := by
          have hWm0 : 0 ≤ Wm := (Nm.hW _).trans (Nm.hWm _ (Nat.zero_le _))
          refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (Nm.hWm _ (hk i))
            (by positivity)).trans ?_
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hrR (by positivity)
        gcongr
      lossy := fun T hT hsum => by
        refine Nm.lossy r kf T (fun i hi => (mem_filter.mp (hT hi)).2) (hlo.trans hsum) }
  have v0 : V := (card_pos.mp (Scard' ⟨0, hr0⟩)).choose
  obtain ⟨φ, φ1, φ2⟩ := A.embed v0 ⟨0, hr0⟩ (fun i => Nm.a1 _) (by
    set s := A.start v0 ⟨0, hr0⟩ with hs
    have μe : ∀ y i, s.μ y i = unif (S' y i) := fun _ _ => rfl
    have Pn0 : (0:ℝ) < Pn := by linarith [Nm.hP]
    have fr : (Fintype.card (Fin r) : ℝ) ≤ Rm := by rw [Fintype.card_fin]; exact hrR
    -- first potential
    have b1 : A.c1 * A.P1 0 s ≤ 1 / 16 := by
      have bm : ∀ y i, A.Bm 0 s y i ≤ d * (2 * p.f (kf i)) := by
        intro y i
        have e : A.Bm 0 s y i = ∑ x ∈ univ.filter (fun x => E x y),
            ∑ v ∈ Cw x y i, unif (S' x i) v := by
          unfold Arena.Bm; rw [sum_filter]
          refine sum_congr rfl fun x _ => ?_
          by_cases hE : E x y
          · rw [if_pos hE, if_pos (show A.E x y from hE), if_neg (Nat.not_lt_zero _)]; rfl
          · rw [if_neg hE, if_neg (show ¬ A.E x y from hE)]
        rw [e]
        have one : ∀ x ∈ univ.filter (fun x => E x y), ∑ v ∈ Cw x y i, unif (S' x i) v
            ≤ 2 * p.f (kf i) := by
          intro x _
          refine (sum_le_sum fun v _ => base_le x i v).trans ?_
          rw [sum_const, nsmul_eq_mul, mul_div_assoc', div_le_iff₀ (Scard i)]
          linarith [Cw2 x y i]
        refine (sum_le_sum one).trans ?_
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg y)
          (by linarith [p.f0 (kf i)])
      have bm0 : ∀ y i, 0 ≤ A.Bm 0 s y i := by
        intro y i; unfold Arena.Bm
        refine sum_nonneg fun x _ => ?_
        split_ifs
        · exact ind_nonneg _
        · exact sum_nonneg fun v _ => unif_nonneg _ _
        · exact le_rfl
      have one : ∀ y : Fin n, (if 0 ≤ y.val then ∏ i ∈ A.sh, (1 + A.lam i * A.Bm 0 s y i) else 0) ≤ 2 := by
        intro y
        rw [if_pos (Nat.zero_le _)]
        have h1 : ∏ i ∈ A.sh, (1 + A.lam i * A.Bm 0 s y i) ≤ Real.exp (∑ i ∈ sh, a (kf i) * e1) := by
          rw [Real.exp_sum]
          refine prod_le_prod₀ (fun i _ => ?_) fun i hi => ?_
          · have := mul_nonneg (A.hlam i) (bm0 y i); linarith
          · have h2 := Nm.pot1 (kf i) (mem_filter.mp hi).2
            have h3 : A.lam i * A.Bm 0 s y i ≤ lam (kf i) * (d * (2 * p.f (kf i))) :=
              mul_le_mul_of_nonneg_left (bm y i) (Nm.hlam _)
            linarith [Real.add_one_le_exp (a (kf i) * e1)]
        refine h1.trans ?_
        have h4 : ∑ i ∈ sh, (a (kf i) : ℝ) * e1 ≤ 1 / 2 := by
          refine le_trans ?_ Nm.pot1'
          rw [← sum_mul, mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ Nm.e10
          refine (sum_le_univ_sum_of_nonneg fun i => Nat.cast_nonneg _).trans ?_
          exact_mod_cast hAc
        refine (Real.exp_le_exp.mpr h4).trans ?_
        have : Real.exp (1 / 2) ^ 2 ≤ 2 ^ 2 := by
          rw [← Real.exp_nat_mul]
          have := Real.exp_one_lt_d9
          norm_num; linarith
        exact le_of_sq_le_sq this zero_le_two
      have two : A.P1 0 s ≤ n * 2 := by
        unfold Arena.P1
        refine (sum_le_sum fun y _ => one y).trans ?_
        simp
      have := mul_le_mul_of_nonneg_left two Nm.hc1
      have e : A.c1 = c1 := rfl
      rw [e]; linarith [Nm.pot1'']
    -- second potential
    have b2 : A.P2 0 s ≤ 1 / 16 := by
      have tm : ∀ x y i i', E x y → i ≠ i' → A.Tm 0 s x y i i' ≤ 4 * Pn * ε := by
        intro x y i i' hE hii
        have e : A.Tm 0 s x y i i'
            = Pn * ∑ u, unif (S' x i) u * ∑ v, unif (S' y i') v * ind (A.Bl x y u v) := by
          unfold Arena.Tm; rw [if_neg (Nat.not_lt_zero _), if_neg (Nat.not_lt_zero _)]; rfl
        have h1 : ∑ u, unif (S' x i) u * ∑ v, unif (S' y i') v * ind (A.Bl x y u v)
            ≤ 2 ^ 2 * cross (H.Ed π c) (unif (Sf i)) (unif (Sf i')) := by
          unfold cross
          rw [mul_sum]
          refine sum_le_sum fun u _ => ?_
          rw [mul_sum, mul_sum]
          refine sum_le_sum fun v _ => ?_
          have Ed0 := H.Ed0 π c u v
          have hu0 := unif_nonneg (Sf i) u
          have hv0 := unif_nonneg (Sf i') v
          by_cases hu : u ∈ S' x i
          · by_cases hv : v ∈ S' y i'
            · have hE' : ind (A.Bl x y u v) ≤ H.Ed π c u v := by
                by_cases hB : A.Bl x y u v
                · have hB' : X.R π (bn x y) u v ∧ u ≠ v ∧
                    ¬ (u ∈ X.W π ∧ v ∈ X.W π ∧ col s(u, v) = c) := hB
                  have uW := hsub i (S'sub x i hu)
                  have vW := hsub i' (S'sub y i' hv)
                  refine (ind_le_one _).trans (le_of_eq (ind_true ?_).symm)
                  exact ⟨_, X.term π _ u v hπ hB'.2.1 uW vW hB'.1, List.suffix_refl _,
                    fun h => hB'.2.2 ⟨uW, vW, h⟩⟩
                · rw [ind_false hB]; exact Ed0
              have h1 := base_unif x i u
              have h2 := base_unif y i' v
              have h3 := unif_nonneg (S' x i) u
              have h4 := unif_nonneg (S' y i') v
              have h5 : unif (S' x i) u * unif (S' y i') v ≤ (2 * unif (Sf i) u) * (2 * unif (Sf i') v) :=
                mul_le_mul h1 h2 h4 (by positivity)
              have h6 := mul_le_mul h5 hE' (ind_nonneg _) (by positivity)
              nlinarith
            · have : unif (S' y i') v = 0 := by unfold unif; rw [ind_false hv, zero_div]
              rw [this, zero_mul, mul_zero]; positivity
          · have : unif (S' x i) u = 0 := by unfold unif; rw [ind_false hu, zero_div]
            rw [this, zero_mul]; positivity
        rw [e]
        have h2 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left (hpw i i' hii)
          (by positivity))) Pn0.le
        linarith
      have ε0 : 0 ≤ 4 * (Pn:ℝ) * ε := by have := Nm.hε; positivity
      unfold Arena.P2
      have one : ∀ x y : Fin n, (if A.E x y then
          ∑ i, ∑ i', if i ≠ i' then A.Tm 0 s x y i i' else 0 else 0) ≤ (Rm:ℝ) ^ 2 * (4 * Pn * ε) := by
        intro x y
        split_ifs with hE
        · calc _ ≤ ∑ _i : Fin r, ∑ _i' : Fin r, 4 * (Pn:ℝ) * ε := by
                refine sum_le_sum fun i _ => sum_le_sum fun i' _ => ?_
                split_ifs with h
                · exact tm x y i i' hE h
                · exact ε0
            _ = (r:ℝ) ^ 2 * (4 * Pn * ε) := by simp; ring
            _ ≤ _ := mul_le_mul_of_nonneg_right
                (pow_le_pow_left₀ (Nat.cast_nonneg _) hrR 2) ε0
        · positivity
      refine (sum_le_sum fun x _ => sum_le_sum fun y _ => one x y).trans
        (le_trans (le_of_eq ?_) Nm.pot2)
      rw [const_two]; ring
    -- third potential
    have b3 : A.P3 0 s ≤ 1 / 8 := by
      have dd : ∀ x y i, E x y → n ^ 2 * Rm * (A.W i * D (A.F x y i) (A.nu 0 s x i) (A.nu 0 s y i))
          ≤ 1 / 8 := by
        intro x y i hE
        by_cases ha : a (kf i) ≤ 1
        · have : D (A.F x y i) (A.nu 0 s x i) (A.nu 0 s y i) ≤ 0 := by
            refine D_le fun X Y => ?_
            have F0 : ∀ u v, A.F x y i u v = 0 := by
              intro u v
              have : A.w x y i u v = 1 := if_pos ha
              unfold Arena.F; rw [this]; simp
            simp [F0]
          have h1 := mul_nonpos_of_nonneg_of_nonpos (A.hW i) this
          have h2 : (n:ℝ) ^ 2 * Rm * (A.W i * D (A.F x y i) (A.nu 0 s x i) (A.nu 0 s y i)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) h1
          linarith
        · have hkh : kf i < p.h := by
            by_contra h; exact ha (Nm.ah _ (not_lt.mp h))
          refine le_trans ?_ (Nm.pot3 _ hkh)
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nm.hW _)) (by positivity)
          have J0 := J1 (kf i)
          set Am := 2 / ((Sf i).card : ℝ) * Jk p (kf i) ^ t (kf i) with hAm
          have Am0 : 0 ≤ Am := by positivity
          have nu1 : ∀ y v, A.nu 0 s y i v ≤ Am := by
            intro y v
            have e : A.nu 0 s y i v = A.aux y i v := by simp [Arena.nu]
            rw [e]
            by_cases hv : v ∈ S' y i
            · refine mul_le_mul (base_le y i v) ?_ (pow_nonneg (by linarith [A.hJ i]) _) (by positivity)
              exact pow_le_pow_right₀ J0 (mem_filter.mp hv).2
            · have : A.base y i v = 0 := by
                show unif (S' y i) v = 0
                unfold unif; rw [ind_false hv, zero_div]
              unfold Arena.aux; rw [this, zero_mul]; exact Am0
          have nus : ∀ y v, v ∉ Sf i \ U i → A.nu 0 s y i v = 0 := by
            intro y v hv
            have : A.base y i v = 0 := by
              show unif (S' y i) v = 0
              unfold unif; rw [ind_false fun h => hv (mem_filter.mp h).1, zero_div]
            unfold Arena.nu Arena.aux; rw [this, zero_mul, zero_mul]
          have csU : Cs x y i ⊆ U i := fun v hv =>
            mem_biUnion.mpr ⟨(x, y), mem_filter.mpr ⟨mem_univ _, hE⟩, hv⟩
          have T1 : ∀ X ⊆ Sf i \ U i, ∀ Y ⊆ Sf i \ U i, X.card = z i → Y.card = z i → Disjoint X Y →
              p.ϑs * (z i) ^ 2 < ∑ u ∈ X, ∑ v ∈ Y, GG x y u v := by
            intro X hX Y hY cX cY hd
            have := Cs3 x y i hE hkh X Y (hX.trans (sdiff_subset_sdiff subset_rfl csU))
              (hY.trans (sdiff_subset_sdiff subset_rfl csU))
            by_contra hn
            exact this ⟨cX, cY, hd, !c, not_lt.mp hn⟩
          have T2 : kf i < p.b → ∀ X ⊆ (Sf i \ U i) \ Cw x y i, ∀ Y ⊆ (Sf i \ U i) \ Cw x y i,
              X.card = z i → Y.card = z i → Disjoint X Y →
              p.ϑw * (z i) ^ 2 < ∑ u ∈ X, ∑ v ∈ Y, GG x y u v := by
            intro hb X hX Y hY cX cY hd
            have := Cw4 x y i hE hb X Y (hX.trans (sdiff_subset_sdiff sdiff_subset subset_rfl))
              (hY.trans (sdiff_subset_sdiff sdiff_subset subset_rfl))
            by_contra hn
            exact this ⟨cX, cY, hd, !c, not_lt.mp hn⟩
          have Fe : A.F x y i = fun u v => (1 - wt (GG x y) (Cw x y i) (qk p (kf i)) (2 / p.ϑs) u v) / Km := by
            funext u v
            have : A.w x y i u v = wt (GG x y) (Cw x y i) (qk p (kf i)) (2 / p.ϑs) u v := if_neg ha
            unfold Arena.F; rw [this]
          have main : D (A.F x y i) (A.nu 0 s x i) (A.nu 0 s y i)
              ≤ Am * Am * (8 * z i * (Sf i).card / Km) := by
            rw [Fe]
            by_cases hb : kf i < p.b
            · have : qk p (kf i) = 2 / p.ϑw := by simp [qk, hb]
              rw [this]
              exact wt_loss (GG0 x y) sdiff_subset (z0 i) ww ws Km0 Am0 T1 (T2 hb)
                (A.nu_nonneg 0 s x i) (A.nu_nonneg 0 s y i) (nu1 x) (nu1 y) (nus x) (nus y)
            · have : qk p (kf i) = 2 / p.ϑs := by simp [qk, hb]
              rw [this]
              exact wt_loss (GG0 x y) sdiff_subset (z0 i) ws ws Km0 Am0 T1
                (fun X hX Y hY => T1 X (hX.trans sdiff_subset) Y (hY.trans sdiff_subset))
                (A.nu_nonneg 0 s x i) (A.nu_nonneg 0 s y i) (nu1 x) (nu1 y) (nus x) (nus y)
          refine main.trans ?_
          have zle : (z i : ℝ) ≤ 2 * ((Sf i).card * p.ρ (kf i)) := by
            have := (Nat.ceil_lt_add_one (mul_nonneg (Scard i).le (p.ρ0 (kf i)).le)).le
            have e : (z i : ℝ) = (⌈((Sf i).card : ℝ) * p.ρ (kf i)⌉₊ : ℝ) := rfl
            rw [e]; linarith [hbig i hkh]
          have c0 := Scard i
          calc Am * Am * (8 * z i * (Sf i).card / Km)
              ≤ Am * Am * (8 * (2 * ((Sf i).card * p.ρ (kf i))) * (Sf i).card / Km) := by gcongr
            _ = _ := by rw [hAm]; field_simp; ring
      have W0 := fun x y i => mul_nonneg (A.hW i) (D_nonneg (A.F x y i) (A.nu 0 s x i) (A.nu 0 s y i))
      have one : ∀ x y : Fin n, (if A.E x y ∧ 0 ≤ x.val then
          ∑ i, A.W i * D (A.F x y i) (A.nu 0 s x i) (A.nu 0 s y i) else 0) ≤ 1 / (8 * (n:ℝ) ^ 2) := by
        intro x y
        have np : (0:ℝ) < (n:ℝ) ^ 2 := by positivity
        have Rp : (0:ℝ) < Rm := by linarith
        split_ifs with hE
        · calc _ ≤ ∑ _i : Fin r, 1 / (8 * (n:ℝ) ^ 2 * Rm) := by
                refine sum_le_sum fun i _ => ?_
                rw [le_div_iff₀ (by positivity)]
                have := dd x y i hE.1; nlinarith
            _ = r / (8 * (n:ℝ) ^ 2 * Rm) := by simp; ring
            _ ≤ Rm / (8 * (n:ℝ) ^ 2 * Rm) := div_le_div_of_nonneg_right hrR (by positivity)
            _ = _ := by field_simp
        · positivity
      have fin : (n:ℝ) ^ 2 * (1 / (8 * (n:ℝ) ^ 2)) = 1 / 8 := by field_simp
      unfold Arena.P3
      exact (sum_le_sum fun x _ => sum_le_sum fun y _ => one x y).trans
        ((const_two n _).trans fin).le
    unfold Arena.pot; linarith)
  refine ⟨φ, φ1, fun x y hE => ?_⟩
  rcases φ2 x y hE with ⟨i, ha, hw⟩ | ⟨hR', hB⟩
  · have ha' : ¬ a (kf i) ≤ 1 := by have : 2 ≤ a (kf i) := ha; omega
    have hw' : (if a (kf i) ≤ 1 then (1:ℝ) else
        wt (GG x y) (Cw x y i) (qk p (kf i)) (2 / p.ϑs) (φ x) (φ y)) ≠ 0 := hw
    rw [if_neg ha'] at hw'
    have g : GG x y (φ x) (φ y) ≠ 0 := fun h => hw' (by unfold wt; rw [h, mul_zero])
    have : ∃ τ, X.tm s(φ x, φ y) = some τ ∧ Under π (bn x y) τ ∧ col s(φ x, φ y) ≠ !c := by
      by_contra hn; exact g (ind_false hn)
    obtain ⟨τ, h1, h2, h3⟩ := this
    exact ⟨τ, h1, h2, by revert h3; cases col s(φ x, φ y) <;> cases c <;> simp⟩
  · have ne : φ x ≠ φ y := fun h => (E_lt x y hE).ne (φ1 h)
    have hB' : ¬ (X.R π (bn x y) (φ x) (φ y) ∧ φ x ≠ φ y ∧
      ¬ (φ x ∈ X.W π ∧ φ y ∈ X.W π ∧ col s(φ x, φ y) = c)) := hB
    have hR'' : X.R π (bn x y) (φ x) (φ y) := hR'
    have : φ x ∈ X.W π ∧ φ y ∈ X.W π ∧ col s(φ x, φ y) = c := by
      by_contra hn; exact hB' ⟨hR'', ne, hn⟩
    exact ⟨_, X.term π _ _ _ hπ ne this.1 this.2.1 hR'', Or.inl ⟨rfl, rfl⟩, this.2.2⟩

end FoxLi

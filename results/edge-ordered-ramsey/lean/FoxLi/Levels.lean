import FoxLi.Sets

set_option linter.unusedSectionVars false

/-! The induction over the levels of the host. -/

namespace FoxLi
open Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {L M S : ℕ}

/-- Every large subset of a node above level `m` is sampled well. -/
def Reg (W : List (Fin L × Fin M) → Finset V) (m b a0 : ℕ) (η : ℝ) (S : ℕ) : Prop :=
  ∀ π : List (Fin L × Fin M), π.length < m → ∀ β : Fin L, ∀ A ⊆ W π, a0 ≤ A.card →
    #{i : Fin M | (#(A ∩ W ((β, i) :: π)) : ℝ) < (1 - η) * (A.card / S)} ≤ b

noncomputable def Lp (W : List (Fin L × Fin M) → Finset V) (l y : ℝ) (m : ℕ) : ℝ :=
  ∑ u : V, ∑ v : V, if u ≠ v then Real.exp (y * Zn W m u v + l * ∑ t ∈ range m, Zn W t u v) else 0

lemma Lp_nonneg (W : List (Fin L × Fin M) → Finset V) (l y : ℝ) (m : ℕ) : 0 ≤ Lp W l y m :=
  sum_nonneg fun u _ => sum_nonneg fun v _ => by split_ifs; exacts [(Real.exp_pos _).le, le_rfl]

lemma level_step [NeZero S] (hLM : L * M = S ^ 2) (W : List (Fin L × Fin M) → Finset V)
    {m b a0 : ℕ} {η l y y' r K : ℝ} (hη : 0 ≤ η) (hy : 0 ≤ y) (hyy : l + (Real.exp y - 1) ≤ y')
    (r0 : 0 < r) (r1 : r ≤ 1) (hr : r * Fintype.card V ≤ 1)
    (hrb : Real.exp (-(η ^ 2 / (2 * S))) ^ b ≤ r ^ 2)
    (hfail : (L * M : ℝ) ^ m * L * (2 ^ M * (3 * r ^ a0)) < 1 / 2)
    (hK : 0 < K) (hreg : Reg W m b a0 η S) (hpot : Lp W l y' m ≤ K) :
    ∃ W' : List (Fin L × Fin M) → Finset V, W' [] = W [] ∧
      (∀ π, π.length ≤ m → W' π = W π) ∧ (∀ e π, π.length = m → W' (e :: π) ⊆ W' π) ∧
      Reg W' (m+1) b a0 η S ∧ Lp W' l y (m+1) ≤ 2 * K := by
  let Ω := List.Vector (Fin L × Fin M) m × (Fin L × Fin M) → V → Fin S
  let large : Finset (Finset V) := univ.filter fun A => a0 ≤ A.card
  let irr : Ω → ℝ := fun χ => ∑ π : List.Vector (Fin L × Fin M) m, ∑ β : Fin L, ∑ A ∈ large,
    ind (b < #{i : Fin M | (#(A.filter fun v => χ (π, (β, i)) v = 0) : ℝ)
        < (1 - η) * (A.card / S)})
  have h1 : av irr < 1 / 2 := by
    simp only [irr]
    rw [av_sum]; simp only [av_sum]
    refine lt_of_le_of_lt (sum_le_sum fun π _ => sum_le_sum fun β _ => sum_le_sum fun A _ =>
      (bin_fail m b π β A hη).trans (?_ : _ ≤ 2 ^ M * r ^ (2 * A.card))) ?_
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have : Real.exp (-(A.card * η ^ 2 / (2 * S))) = Real.exp (-(η ^ 2 / (2 * S))) ^ A.card := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      rw [this, ← pow_mul, mul_comm A.card b, pow_mul, pow_mul]
      exact pow_le_pow_left₀ (by positivity) hrb _
    · simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
      refine lt_of_le_of_lt ?_ hfail
      have c : (Fintype.card (List.Vector (Fin L × Fin M) m) : ℝ) = (L * M : ℝ) ^ m := by
        rw [card_vector]; simp
      rw [c, Fintype.card_fin, mul_assoc]
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (sum_large a0 r0 r1 hr) (by positivity)) (by positivity))
        (by positivity)
  have h2 : av (fun χ : Ω => Lp (ext W m χ) l y (m+1)) ≤ K := by
    refine le_trans ?_ hpot
    unfold Lp
    rw [av_sum]
    refine sum_le_sum fun u _ => ?_
    rw [av_sum]
    refine sum_le_sum fun v _ => ?_
    by_cases huv : u ≠ v
    · simp only [if_pos huv]
      have e : ∀ χ : Ω, Real.exp (y * Zn (ext W m χ) (m+1) u v
            + l * ∑ t ∈ range (m+1), Zn (ext W m χ) t u v)
          = Real.exp (l * ∑ t ∈ range (m+1), Zn W t u v)
            * Real.exp (y * Zn (ext W m χ) (m+1) u v) := by
        intro χ
        rw [← Real.exp_add, add_comm]
        congr 3
        exact sum_congr rfl fun t ht => Zn_old W m χ (by have := mem_range.mp ht; omega) u v
      simp only [e]
      rw [av_mul]
      refine (mul_le_mul_of_nonneg_left (pair_growth hLM W m huv hy) (Real.exp_pos _).le).trans ?_
      rw [← Real.exp_add, sum_range_succ]
      refine Real.exp_le_exp.mpr ?_
      have : 0 ≤ Zn W m u v := sum_nonneg fun _ _ => ind_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right hyy this]
    · simp only [if_neg huv]; exact (av_const _).le
  obtain ⟨χ, hχ⟩ := exists_le_av fun χ : Ω => 1 / (2 * K) * Lp (ext W m χ) l y (m+1) + irr χ
  rw [av_add, av_mul] at hχ
  have h3 : 1 / (2 * K) * av (fun χ : Ω => Lp (ext W m χ) l y (m+1)) ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_)
    field_simp
  have i0 : 0 ≤ irr χ := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _
  have p0 : 0 ≤ 1 / (2 * K) * Lp (ext W m χ) l y (m+1) :=
    mul_nonneg (by positivity) (Lp_nonneg _ _ _ _)
  refine ⟨ext W m χ, rfl, fun π h => ext_old W m χ π (by omega), fun e π h => ?_, ?_, ?_⟩
  · have : ext W m χ (e :: π) = W π ∩ univ.filter (fun v => χ (⟨π, h⟩, e) v = 0) :=
      ext_new W m χ ⟨π, h⟩ e
    rw [this, ext_old W m χ π (by omega)]
    exact inter_subset_left
  · intro π hπ β A hA hA0
    rcases Nat.lt_succ_iff_lt_or_eq.mp hπ with h | h
    · rw [ext_old W m χ π (by omega)] at hA
      have := hreg π h β A hA hA0
      have e : ∀ i, ext W m χ ((β, i) :: π) = W ((β, i) :: π) := fun i =>
        ext_old W m χ _ (by simp; omega)
      simpa only [e] using this
    · by_contra hn
      push Not at hn
      have e : ∀ i, A ∩ ext W m χ ((β, i) :: π)
          = A.filter fun v => χ (⟨π, h⟩, (β, i)) v = 0 := by
        intro i
        have : ext W m χ ((β, i) :: π) = W π ∩ univ.filter (fun v => χ (⟨π, h⟩, (β, i)) v = 0) :=
          ext_new W m χ ⟨π, h⟩ (β, i)
        rw [this]
        rw [ext_old W m χ π (by omega)] at hA
        ext v; simp only [mem_inter, mem_filter, mem_univ, true_and]
        exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, hA h.1, h.2⟩⟩
      simp only [e] at hn
      have one : (1:ℝ) ≤ irr χ := by
        have a1 := single_le_sum (f := fun A => ind (b < #{i : Fin M |
            (#(A.filter fun v => χ (⟨π, h⟩, (β, i)) v = 0) : ℝ) < (1 - η) * (A.card / S)}))
          (fun _ _ => ind_nonneg _) (show A ∈ large from mem_filter.mpr ⟨mem_univ _, hA0⟩)
        have a2 := single_le_sum (f := fun β => ∑ A ∈ large, ind (b < #{i : Fin M |
            (#(A.filter fun v => χ (⟨π, h⟩, (β, i)) v = 0) : ℝ) < (1 - η) * (A.card / S)}))
          (fun _ _ => sum_nonneg fun _ _ => ind_nonneg _) (mem_univ β)
        have a3 := single_le_sum (f := fun π => ∑ β, ∑ A ∈ large, ind (b < #{i : Fin M |
            (#(A.filter fun v => χ (π, (β, i)) v = 0) : ℝ) < (1 - η) * (A.card / S)}))
          (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _)
          (@mem_univ (List.Vector (Fin L × Fin M) m) _ ⟨π, h⟩)
        simp only [ind_true hn] at a1
        exact a1.trans (a2.trans a3)
      linarith
  · have : 1 / (2 * K) * Lp (ext W m χ) l y (m+1) ≤ 1 := by linarith
    rw [one_div, inv_mul_le_iff₀ (by positivity)] at this
    linarith

/-- **The nested sets.** -/
theorem exists_sets [NeZero S] (hLM : L * M = S ^ 2) (T : ℕ) {b a0 : ℕ} {η l r K : ℝ}
    (y : ℕ → ℝ) (hη : 0 ≤ η) (hy : ∀ j, 0 ≤ y j) (hl : 0 ≤ l)
    (hyy : ∀ j < T, l + (Real.exp (y j) - 1) ≤ y (j+1))
    (r0 : 0 < r) (r1 : r ≤ 1) (hr : r * Fintype.card V ≤ 1)
    (hrb : Real.exp (-(η ^ 2 / (2 * S))) ^ b ≤ r ^ 2)
    (hfail : ∀ m < T, (L * M : ℝ) ^ m * L * (2 ^ M * (3 * r ^ a0)) < 1 / 2)
    (hK : 0 < K) (hstart : (Fintype.card V : ℝ) ^ 2 * Real.exp (y T) ≤ K) :
    ∃ W : List (Fin L × Fin M) → Finset V, W [] = univ ∧
      (∀ e π, π.length < T → W (e :: π) ⊆ W π) ∧ Reg W T b a0 η S ∧
      ∀ u v, u ≠ v → Real.exp (l * ∑ t ∈ range T, Zn W t u v) ≤ 2 ^ T * K := by
  suffices H : ∀ m ≤ T, ∃ W : List (Fin L × Fin M) → Finset V, W [] = univ ∧
      (∀ e π, π.length < m → W (e :: π) ⊆ W π) ∧ Reg W m b a0 η S ∧
      Lp W l (y (T - m)) m ≤ 2 ^ m * K by
    obtain ⟨W, h1, h2, h3, h4⟩ := H T le_rfl
    refine ⟨W, h1, h2, h3, fun u v huv => le_trans ?_ h4⟩
    have pos : ∀ u v : V, 0 ≤ (if u ≠ v then Real.exp (y (T - T) * Zn W T u v
        + l * ∑ t ∈ range T, Zn W t u v) else 0) := fun u v => by
      split_ifs; exacts [(Real.exp_pos _).le, le_rfl]
    have a1 := single_le_sum (f := fun v => (if u ≠ v then Real.exp (y (T - T) * Zn W T u v
        + l * ∑ t ∈ range T, Zn W t u v) else 0)) (fun v _ => pos u v) (mem_univ v)
    have a2 := single_le_sum (f := fun u => ∑ v, (if u ≠ v then Real.exp (y (T - T) * Zn W T u v
        + l * ∑ t ∈ range T, Zn W t u v) else 0)) (fun u _ => sum_nonneg fun v _ => pos u v)
        (mem_univ u)
    refine le_trans ?_ (a1.trans a2)
    simp only [if_pos huv]
    refine Real.exp_le_exp.mpr ?_
    have : 0 ≤ Zn W T u v := sum_nonneg fun _ _ => ind_nonneg _
    linarith [mul_nonneg (hy (T - T)) this]
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨fun _ => univ, rfl, fun e π h => absurd h (Nat.not_lt_zero _),
      fun π h => absurd h (Nat.not_lt_zero _), ?_⟩
    refine le_trans ?_ (hstart.trans (by simp))
    unfold Lp
    have : ∀ u v : V, (if u ≠ v then Real.exp (y (T - 0) * Zn (fun _ => (univ : Finset V)) (L := L) (M := M) 0 u v
        + l * ∑ t ∈ range 0, Zn (fun _ => (univ : Finset V)) (L := L) (M := M) t u v) else 0)
        ≤ Real.exp (y T) := by
      intro u v
      split_ifs
      · refine Real.exp_le_exp.mpr ?_
        simp [Zn, ind]
      · exact (Real.exp_pos _).le
    refine (sum_le_sum fun u _ => sum_le_sum fun v _ => this u v).trans (le_of_eq ?_)
    simp only [sum_const, card_univ, nsmul_eq_mul]; ring
  | succ m ih =>
    intro hm
    obtain ⟨W, h1, h2, h3, h4⟩ := ih (by omega)
    have e : T - m = (T - (m+1)) + 1 := by omega
    obtain ⟨W', q1, q2, q3, q4, q5⟩ := level_step hLM W hη (hy (T - (m+1)))
      (by rw [e]; exact hyy (T - (m+1)) (by omega)) r0 r1 hr hrb (hfail m (by omega))
      (K := 2 ^ m * K) (by positivity) h3 h4
    refine ⟨W', q1.trans h1, fun e' π h => ?_, q4, by rw [pow_succ]; linarith⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with h' | h'
    · rw [q2 _ (by simp; omega), q2 _ h'.le]; exact h2 e' π h'
    · exact q3 e' π h'

end FoxLi

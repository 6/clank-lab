import Extension
import Leaves
import Mathlib.Data.Fin.Tuple.Sort

open scoped BigOperators

namespace Suleimanova

private theorem sum_weighted_diag {α β : Type*} [Fintype α] [Fintype β]
    (b : α → ℝ) (U : α → β → ℝ) (hnorm : ∀ k, (∑ i, U k i * U k i) = 1) :
    (∑ i, weightedGram b U i i) = ∑ k, b k := by
  simp only [weightedGram]
  rw [Finset.sum_comm]
  simp only [mul_assoc, ← Finset.mul_sum, hnorm, mul_one]

private theorem eq_of_first_eq_last_mean {k : ℕ} (d : Fin (k + 1) → ℝ) (y : ℝ)
    (hfirst : ∀ i j : Fin k, d i.castSucc = d j.castSucc)
    (hlast : d (Fin.last k) = y) (hsum : ∑ i, d i = ((k : ℝ) + 1) * y) :
    ∀ i, d i = y := by
  intro i
  refine Fin.lastCases hlast (fun j => ?_) i
  rw [Fin.sum_univ_castSucc, hlast] at hsum
  have hconst : (∑ t : Fin k, d t.castSucc) = (k : ℝ) * d j.castSucc := by
    rw [Finset.sum_eq_card_nsmul (fun t _ => hfirst t j)]
    simp [nsmul_eq_mul]
  rw [hconst] at hsum
  have hk : (k : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt j.isLt))
  apply mul_left_cancel₀ hk
  linarith

private theorem flatten_ordinary (hrotation : PrescribedLastDiagonal) (k : ℕ)
    (f : Fin (k + 1) → ℝ) :
    ∃ Q : Fin (k + 1) → Fin (k + 1) → ℝ,
      (∀ l l', ∑ i, Q l i * Q l' i = if l = l' then 1 else 0) ∧
      ∀ i, weightedGram f Q i i = (∑ l, f l) / ((k : ℝ) + 1) := by
  classical
  let y := (∑ l, f l) / ((k : ℝ) + 1)
  obtain ⟨p, -, hp⟩ := Finset.exists_min_image Finset.univ f (by simp)
  obtain ⟨q, -, hq⟩ := Finset.exists_max_image Finset.univ f (by simp)
  have hlow : f p ≤ y := by
    apply (le_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)).2
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using
      (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin (k + 1)))) =>
        hp i (Finset.mem_univ i)))
  have hhigh : y ≤ f q := by
    apply (div_le_iff₀ (by positivity : 0 < (k : ℝ) + 1)).2
    simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using
      (Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin (k + 1)))) =>
        hq i (Finset.mem_univ i)))
  obtain ⟨Q, hQ, hlast, hfirst⟩ := hrotation k f y ⟨p, hlow⟩ ⟨q, hhigh⟩
  refine ⟨Q, hQ, eq_of_first_eq_last_mean (fun i => weightedGram f Q i i) y hfirst hlast ?_⟩
  rw [sum_weighted_diag f Q (fun k => by simpa using hQ k k)]
  dsimp [y]
  field_simp

private noncomputable def pairScale : ℝ := Real.sqrt 2 / 2

private theorem pairScale_sq : pairScale * pairScale = 1 / 2 := by
  unfold pairScale
  nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private theorem pair_scale_product (x y : ℝ) :
    (pairScale * x) * (pairScale * y) = (1 / 2) * (x * y) := by
  calc
    _ = (pairScale * pairScale) * (x * y) := by ring
    _ = _ := by rw [pairScale_sq]

private theorem pair_scale_weight (b x : ℝ) :
    b * (pairScale * x) * (pairScale * x) = (1 / 2) * (b * x * x) := by
  calc
    _ = b * ((pairScale * x) * (pairScale * x)) := by ring
    _ = _ := by rw [pair_scale_product]; ring

private noncomputable def pairedRows {α β γ : Type*} (P : α → γ → ℝ) (Q : β → γ → ℝ) :
    α ⊕ β → γ ⊕ γ → ℝ
  | .inl l, .inl i => pairScale * P l i
  | .inl l, .inr i => pairScale * P l i
  | .inr l, .inl i => pairScale * Q l i
  | .inr l, .inr i => -(pairScale * Q l i)

/-- Combine a centered block and an ordinary block in the two orthogonal pair subspaces. -/
private theorem double_frame {k m : ℕ} (hm : m = k + (k + 1))
    (b : Fin m → ℝ) (e : Fin k ⊕ Fin (k + 1) ≃ Fin m)
    (P : Fin k → Fin (k + 1) → ℝ) (hP : CenteredFrame k P)
    (Q : Fin (k + 1) → Fin (k + 1) → ℝ)
    (hQ : ∀ l l', ∑ i, Q l i * Q l' i = if l = l' then 1 else 0)
    (y : ℝ)
    (hy : ∀ i, weightedGram (fun l => b (e (.inl l))) P i i +
      weightedGram (fun l => b (e (.inr l))) Q i i = y) :
    ∃ U, CenteredFrame m U ∧ ∀ i, weightedGram b U i i = y / 2 := by
  let col : Fin (k + 1) ⊕ Fin (k + 1) ≃ Fin (m + 1) :=
    finSumFinEquiv.trans (finCongr (by omega))
  let W := pairedRows P Q
  have hcenter (l : Fin k ⊕ Fin (k + 1)) : ∑ i, W l i = 0 := by
    cases l with
    | inl l =>
      simp only [W, Fintype.sum_sum_type, pairedRows, ← Finset.mul_sum, hP.centered,
        mul_zero, add_zero]
    | inr l =>
      simp only [W, Fintype.sum_sum_type, pairedRows, Finset.sum_neg_distrib, add_neg_cancel]
  have horth (l l' : Fin k ⊕ Fin (k + 1)) :
      ∑ i, W l i * W l' i = if l = l' then 1 else 0 := by
    cases l <;> cases l' <;>
      simp only [W, Fintype.sum_sum_type, pairedRows, Sum.inl.injEq, Sum.inr.injEq,
        Sum.inl_ne_inr, Sum.inr_ne_inl, ↓reduceIte, neg_mul, mul_neg, neg_neg,
        pair_scale_product, Finset.sum_neg_distrib, ← Finset.mul_sum, hP.orthonormal,
        hQ, add_neg_cancel]
    all_goals ring
  let U := fun l i => W (e.symm l) (col.symm i)
  refine ⟨U, ⟨?_, ?_⟩, ?_⟩
  · intro l
    calc
      (∑ i, U l i) = ∑ i, W (e.symm l) i := col.symm.sum_comp (W (e.symm l))
      _ = 0 := hcenter _
  · intro l l'
    calc
      (∑ i, U l i * U l' i) = ∑ i, W (e.symm l) i * W (e.symm l') i :=
        col.symm.sum_comp (fun i => W (e.symm l) i * W (e.symm l') i)
      _ = _ := by rw [horth]; simp
  · intro i
    have hdiag (j : Fin (k + 1) ⊕ Fin (k + 1)) :
        (∑ l, b (e l) * W l j * W l j) = y / 2 := by
      cases j with
      | inl j =>
        simp only [W, Fintype.sum_sum_type, pairedRows, pair_scale_weight, ← Finset.mul_sum]
        change 1 / 2 * weightedGram (fun l => b (e (.inl l))) P j j +
          1 / 2 * weightedGram (fun l => b (e (.inr l))) Q j j = y / 2
        rw [← mul_add, hy]
        ring
      | inr j =>
        simp only [W, Fintype.sum_sum_type, pairedRows, mul_neg, neg_mul, neg_neg,
          pair_scale_weight, ← Finset.mul_sum]
        change 1 / 2 * weightedGram (fun l => b (e (.inl l))) P j j +
          1 / 2 * weightedGram (fun l => b (e (.inr l))) Q j j = y / 2
        rw [← mul_add, hy]
        ring
    calc
      weightedGram b U i i = ∑ l, b (e l) * W l (col.symm i) * W l (col.symm i) := by
        simpa only [weightedGram, U, Equiv.symm_apply_apply] using
          (e.sum_comp (fun l => b l * U l i * U l i)).symm
      _ = y / 2 := hdiag _

private def medianPartition (r : ℕ) :
    Fin (r + 1) ⊕ Fin (r + 2) ≃ Fin ((r + 1) + (r + 2)) :=
  ((Equiv.swap (.inl (Fin.last r)) (.inr 0)).trans (Equiv.swap (.inr 1) (.inl 0))).trans
    finSumFinEquiv

private theorem medianPartition_middle (r : ℕ) :
    medianPartition r (.inl (Fin.last r)) = Fin.natAdd (r + 1) (0 : Fin (r + 2)) := by
  have h : (0 : Fin (r + 2)) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  simp [medianPartition, Equiv.swap_apply_of_ne_of_ne, h]

private theorem medianPartition_low (r : ℕ) : medianPartition r (.inr 1) = 0 := by
  simp [medianPartition, Equiv.swap_apply_of_ne_of_ne]
  rfl

private theorem medianPartition_high {r : ℕ} (hr : 0 < r) :
    medianPartition r (.inr (Fin.last (r + 1))) = Fin.last ((r + 1) + (r + 1)) := by
  have h0 : Fin.last (r + 1) ≠ 0 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  have h1 : (Fin.last (r + 1) : Fin (r + 2)) ≠ 1 := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
    omega
  simp [medianPartition, Equiv.swap_apply_of_ne_of_ne, h0, h1]

private theorem odd_half_step (hrotation : PrescribedLastDiagonal) {r : ℕ} (hr : 0 < r)
    (hsmaller : ∀ b : Fin r → ℝ, ∃ U, CenteredFrame r U ∧
      ∀ i, weightedGram b U i i = (∑ l, b l) / ((r : ℝ) + 1))
    (b : Fin ((r + 1) + (r + 2)) → ℝ) :
    ∃ y U, CenteredFrame ((r + 1) + (r + 2)) U ∧
      ∀ i, weightedGram b U i i = y := by
  let f := b ∘ Tuple.sort b
  let e := (medianPartition r).trans (Tuple.sort b)
  let plus : Fin (r + 1) → ℝ := fun l => b (e (.inl l))
  let minus : Fin (r + 2) → ℝ := fun l => b (e (.inr l))
  let c := f (Fin.natAdd (r + 1) (0 : Fin (r + 2)))
  let y := ((∑ l, b l) - ((r : ℝ) + 1) * c) / ((r : ℝ) + 2)
  have hsorted : Monotone f := Tuple.monotone_sort b
  have hsumf : ∑ i, f i = ∑ i, b i := Equiv.sum_comp (Tuple.sort b) b
  have hlo : ∀ i, f 0 ≤ f i := fun i => hsorted (Fin.zero_le i)
  have hhi : ∀ i, f i ≤ f (Fin.last ((r + 1) + (r + 1))) := fun i => hsorted (Fin.le_last i)
  have hy : f 0 ≤ y ∧ y ≤ f (Fin.last ((r + 1) + (r + 1))) := by
    have h := median_compensation_clamp f hsorted hlo hhi
    dsimp only at h
    rw [hsumf, Nat.cast_succ] at h
    simpa only [y, c, add_assoc, one_add_one_eq_two] using h
  have hmed : plus (Fin.last r) = c := by
    change f (medianPartition r (.inl (Fin.last r))) = c
    rw [medianPartition_middle]
  have hmin : minus 1 = f 0 := by
    change f (medianPartition r (.inr 1)) = f 0
    rw [medianPartition_low]
  have hmax : minus (Fin.last (r + 1)) = f (Fin.last ((r + 1) + (r + 1))) := by
    change f (medianPartition r (.inr (Fin.last (r + 1)))) = _
    rw [medianPartition_high hr]
  obtain ⟨U, hU, hUdiag⟩ := hsmaller (fun l => plus l.castSucc)
  obtain ⟨P, hP, hPfirst, hPlast⟩ := one_coordinate_extension r plus (Fin.last r) U hU
  obtain ⟨Q, hQ, hQlast, hQfirst⟩ := hrotation (r + 1) minus y
    ⟨1, hmin ▸ hy.1⟩ ⟨Fin.last (r + 1), hmax ▸ hy.2⟩
  let d := fun i => weightedGram plus P i i + weightedGram minus Q i i
  let mean := (∑ l, b l) / ((r : ℝ) + 2)
  have hfirst (i j : Fin (r + 1)) : d i.castSucc = d j.castSucc := by
    dsimp only [d]
    rw [hPfirst i, hPfirst j, Fin.succAbove_last, hUdiag, hUdiag, hQfirst i j]
  have hlast : d (Fin.last (r + 1)) = mean := by
    dsimp only [d]
    rw [hPlast, hQlast, hmed]
    dsimp only [mean, y]
    ring
  have htotal : (∑ i, d i) = ((↑(r + 1) : ℝ) + 1) * mean := by
    dsimp only [d]
    rw [Finset.sum_add_distrib, sum_weighted_diag plus P (fun l => by simpa using hP.orthonormal l l),
        sum_weighted_diag minus Q (fun l => by simpa using hQ l l)]
    have hsplit := e.sum_comp b
    rw [Fintype.sum_sum_type] at hsplit
    change (∑ l, plus l) + (∑ l, minus l) = _
    rw [hsplit, Nat.cast_succ]
    dsimp only [mean]
    field_simp
    ring
  obtain ⟨V, hV, hVdiag⟩ := double_frame rfl b e P hP Q hQ mean
    (eq_of_first_eq_last_mean d mean hfirst hlast htotal)
  exact ⟨mean / 2, V, hV, hVdiag⟩

private theorem flat_half_step (hrotation : PrescribedLastDiagonal) {k : ℕ}
    (hsmaller : ∀ b : Fin k → ℝ, ∃ U, CenteredFrame k U ∧
      ∀ i, weightedGram b U i i = (∑ l, b l) / ((k : ℝ) + 1))
    (b : Fin (k + (k + 1)) → ℝ) :
    ∃ y U, CenteredFrame (k + (k + 1)) U ∧
      ∀ i, weightedGram b U i i = y := by
  let e : Fin k ⊕ Fin (k + 1) ≃ Fin (k + (k + 1)) := finSumFinEquiv
  let plus := fun l => b (e (.inl l))
  let minus := fun l => b (e (.inr l))
  obtain ⟨P, hP, hPdiag⟩ := hsmaller plus
  obtain ⟨Q, hQ, hQdiag⟩ := flatten_ordinary hrotation k minus
  let y := (∑ l, plus l) / ((k : ℝ) + 1) + (∑ l, minus l) / ((k : ℝ) + 1)
  obtain ⟨U, hU, hdiag⟩ := double_frame rfl b e P hP Q hQ y
    (fun i => by rw [hPdiag, hQdiag])
  exact ⟨y / 2, U, hU, hdiag⟩

/-- Even-order centered spectral frames admit constant weighted diagonals. -/
theorem even_centered_induction (hrotation : PrescribedLastDiagonal) : EvenCenteredDiagonal := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro heven b
    have hshape : ∃ k, m = k + (k + 1) := by
      rw [Nat.even_iff] at heven
      exact ⟨m / 2, by omega⟩
    obtain ⟨k, rfl⟩ := hshape
    have hflat : ∃ y U, CenteredFrame (k + (k + 1)) U ∧
        ∀ i, weightedGram b U i i = y := by
      by_cases hk : Even (k + 1)
      · exact flat_half_step hrotation (ih k (by omega) hk) b
      · cases k with
        | zero =>
          refine flat_half_step hrotation (fun g => ?_) b
          exact ⟨fun l => l.elim0, ⟨fun l => l.elim0, fun l => l.elim0⟩,
            fun i => by simp [weightedGram]⟩
        | succ r =>
          have he : Even (r + 1) := by
            rw [Nat.even_iff] at hk ⊢
            omega
          have hr : 0 < r := by
            rw [Nat.even_iff] at he
            omega
          exact odd_half_step hrotation hr (ih r (by omega) he) b
    obtain ⟨y, U, hU, hUdiag⟩ := hflat
    refine ⟨U, hU, fun i => ?_⟩
    have hs := sum_weighted_diag b U (fun l => by simpa using hU.orthonormal l l)
    simp only [hUdiag, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hs
    rw [hUdiag]
    apply (eq_div_iff (by positivity)).2
    simpa only [Nat.cast_add, Nat.cast_one, mul_comm] using hs

#print axioms even_centered_induction

end Suleimanova

import HuovaSaarelaCounting.CanonicalFlow

namespace HuovaSaarela

open Filter
open scoped Topology BigOperators

/-- The share on lengths divisible by the exponent, with maximal factor length (h+1). -/
noncomputable def predictedShare (q h p : ℕ) : ℝ :=
  1 / (p : ℝ) ^ ((q - 1) * q ^ h)

namespace ResidueWalk

variable {q h p : ℕ} [NeZero q] [NeZero p]

omit [NeZero p] in
theorem card_freeEdge : Fintype.card (FreeEdge h q) = (q - 1) * q ^ h := by
  classical
  let E : {a : Fin q // a ≠ 0} × Vertex h q ≃ FreeEdge h q :=
    { toFun := fun z => ⟨Fin.snoc z.2 z.1.val, by simpa only [Fin.snoc_last] using z.1.property⟩
      invFun := fun e => (⟨e.val (Fin.last h), e.property⟩, Fin.init e.val)
      left_inv := by rintro ⟨a, v⟩; simp
      right_inv := by intro e; apply Subtype.ext; exact Fin.snoc_init_self e.val }
  rw [← Fintype.card_congr E, Fintype.card_prod, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq]
  simp

noncomputable def event (s : Vertex h q) (z : State h q p) : ℝ :=
  if z.2 = (fun e => -(seamCount (List.ofFn s) (List.ofFn z.1) e.val : ZMod p))
  then 1 else 0

theorem uniform_event (s : Vertex h q) :
    (∑ z : State h q p, event s z) / Fintype.card (State h q p) = predictedShare q h p := by
  classical
  have hsum : (∑ z : State h q p, event s z) = Fintype.card (Vertex h q) := by
    rw [Fintype.sum_prod_type]
    simp [event, Finset.sum_ite_eq']
  have hcard : Fintype.card (State h q p) = Fintype.card (Vertex h q) * p ^ ((q - 1) * q ^ h) := by
    rw [Fintype.card_prod]
    congr 1
    exact (Fintype.card_fun : Fintype.card (Counters h q p) = _).trans
      (by rw [card_freeEdge, ZMod.card])
  rw [hsum, hcard, Nat.cast_mul, Nat.cast_pow, predictedShare]
  have hq : (Fintype.card (Vertex h q) : ℝ) ≠ 0 := by
    let : Nonempty (Vertex h q) := ⟨root⟩
    exact_mod_cast Fintype.card_ne_zero
  rw [div_mul_eq_div_div, div_self hq]

noncomputable def prefixAverage (s : Vertex h q) (n : ℕ) : ℝ :=
  (∑ u : Fin n → Fin q, event s (run step (s, (0 : Counters h q p)) (List.ofFn u))) /
    (q : ℝ) ^ n

theorem prefixAverage_limit (s : Vertex h q) :
    Tendsto (prefixAverage (p := p) s) atTop (𝓝 (predictedShare q h p)) := by
  let : Nonempty (State h q p) := ⟨(root, 0)⟩
  obtain ⟨N, hN, hwalk⟩ := uniform_reach (h := h) (q := q) (p := p)
  change Tendsto (fun n => prefixAverage (p := p) s n) atTop _
  simpa only [prefixAverage, uniform_event, Fintype.card_fin] using
    run_average_tendsto step route (fun _ _ => rfl) hN hwalk (event s) (s, 0)

open Classical in
theorem event_literal (s : Vertex h q) (u : List (Fin q)) (hdvd : p ∣ h + u.length) :
    event s (run step (s, (0 : Counters h q p)) u) =
      if ResidueTest h p (List.ofFn s ++ u) then 1 else 0 := by
  classical
  have hl : h ≤ (List.ofFn s ++ u).length := by simp
  have hd : p ∣ (List.ofFn s ++ u).length := by simpa using hdvd
  have H := run_literal s (0 : Counters h q p) u
  have ht : (List.ofFn s ++ u).take h = List.ofFn s := by
    rw [take_append_of_le (by simp), List.take_of_length_le (by simp)]
  unfold event
  rw [residueTest_iff_free _ hl hd]
  congr 1
  rw [funext_iff, H.1]
  simp only [H.2, Pi.zero_apply, zero_add, discrepancy, ht, eq_neg_iff_add_eq_zero]

theorem fraction_eq_prefixAverage (n : ℕ) (hdvd : p ∣ h + n) :
    fractionOfWords q (ResidueTest h p) (h + n) =
      (∑ s : Vertex h q, prefixAverage (p := p) s n) / (q : ℝ) ^ h := by
  classical
  rw [fraction_eq_sum, ← (Fin.appendEquiv (α := Fin q) h n).sum_comp,
    Fintype.sum_prod_type, pow_add]
  simp only [Fin.appendEquiv, Equiv.coe_fn_mk, List.ofFn_fin_append]
  simp only [prefixAverage, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro u _
  rw [event_literal s (List.ofFn u) (by simpa using hdvd), div_mul_eq_div_div, div_right_comm]

theorem average_limit :
    Tendsto (fun n : ℕ => (∑ s : Vertex h q, prefixAverage (p := p) s n) / (q : ℝ) ^ h)
      atTop (𝓝 (predictedShare q h p)) := by
  classical
  have H := tendsto_finsetSum (s := (Finset.univ : Finset (Vertex h q)))
    (fun s _ => prefixAverage_limit (p := p) s)
  have hq : (q : ℝ) ^ h ≠ 0 := pow_ne_zero _ (by exact_mod_cast NeZero.ne q)
  have he : ((∑ _ : Vertex h q, predictedShare q h p) / (q : ℝ) ^ h) =
      predictedShare q h p := by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
      Fintype.card_fin, Nat.cast_pow]
    exact mul_div_cancel_left₀ _ hq
  simpa only [he] using H.div_const ((q : ℝ) ^ h)

/-- The unrestricted word statistic equidistributes along lengths divisible
by the exponent. -/
theorem residue_limit :
    Tendsto (fun m : ℕ => fractionOfWords q (ResidueTest h p) (p * m))
      atTop (𝓝 (predictedShare q h p)) := by
  have hn : Tendsto (fun m : ℕ => p * m - h) atTop atTop := by
    apply tendsto_atTop.2
    intro K
    filter_upwards [eventually_ge_atTop (h + K)] with m hm
    have hmp := Nat.le_mul_of_pos_left m (Nat.pos_of_ne_zero (NeZero.ne p))
    omega
  apply (average_limit (q := q) (h := h) (p := p)).comp hn |>.congr'
  filter_upwards [eventually_ge_atTop h] with m hm
  have hp := Nat.pos_of_ne_zero (NeZero.ne p)
  have he : h + (p * m - h) = p * m := Nat.add_sub_of_le (hm.trans (Nat.le_mul_of_pos_left m hp))
  exact (fraction_eq_prefixAverage _ (he ▸ dvd_mul_right p m)).symm.trans (congrArg _ he)

end ResidueWalk
end HuovaSaarela

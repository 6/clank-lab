import Start

open Set Filter Topology MeasureTheory

namespace HofbauerBR
variable {g : Payoffs} {R Q : Fin 3 → ℝ → ℝ}

/-- `f` at time `s` when only action `i` is used after `τ`. -/
def Only (f : Fin 3 → ℝ → ℝ) (i : Fin 3) (τ s : ℝ) : Prop :=
  ∀ i', f i' s = f i' τ + if i' = i then s - τ else 0

lemma only_of_others {f : Fin 3 → ℝ → ℝ} {i : Fin 3} {τ s : ℝ}
    (hs : ∀ t, 0 ≤ t → f 0 t + f 1 t + f 2 t = t) (h0 : 0 ≤ τ) (h1 : τ ≤ s)
    (H : ∀ i', i' ≠ i → f i' τ = f i' s) : Only f i τ s := by
  have := hs τ h0; have := hs s (h0.trans h1)
  intro i'
  by_cases e : i' = i
  · subst e
    rw [ite_eq_left rfl]
    fin_cases i' <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at *
    · linarith [H 1 (by decide), H 2 (by decide)]
    · linarith [H 0 (by decide), H 2 (by decide)]
    · linarith [H 0 (by decide), H 1 (by decide)]
  · rw [ite_eq_right e, H i' e, add_zero]

lemma only_iff {f : Fin 3 → ℝ → ℝ} {i : Fin 3} {τ s : ℝ}
    (hm : ∀ i, MonotoneOn (f i) (Ici 0)) (hs : ∀ t, 0 ≤ t → f 0 t + f 1 t + f 2 t = t)
    (h0 : 0 ≤ τ) (h1 : τ ≤ s) : Only f i τ s ↔ f i s = f i τ + (s - τ) := by
  refine ⟨fun H => by simpa using H i, fun H => only_of_others hs h0 h1 fun i' hi => ?_⟩
  have := hs τ h0; have := hs s (h0.trans h1)
  have m := fun j => hm j (mem_Ici.2 h0) (mem_Ici.2 (h0.trans h1)) h1
  have := m 0; have := m 1; have := m 2
  fin_cases i <;> fin_cases i' <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, ne_eq, not_true_eq_false] at * <;>
    linarith

/-- While the scores predicted from pure play of `(i, j)` keep `i` and `j` strictly
best, play is `(i, j)`; at the start it is enough that play is pure for a moment. -/
theorem Play.segment (h : Play g R Q) (i j : Fin 3) {τ τ' : ℝ} (h0 : 0 ≤ τ)
    (hstart : ∃ δ > 0, ∀ s ∈ Icc τ (τ + δ), s ≤ τ' → Only R i τ s ∧ Only Q j τ s)
    (hu : ∀ s ∈ Ioo τ τ', Only Q j τ s → ∀ i', i' ≠ i → U g Q i' s < U g Q i s)
    (hv : ∀ s ∈ Ioo τ τ', Only R i τ s → ∀ j', j' ≠ j → V g R j' s < V g R j s) :
    ∀ s ∈ Icc τ τ', Only R i τ s ∧ Only Q j τ s := by
  set S := {s | R i s = R i τ + (s - τ) ∧ Q j s = Q j τ + (s - τ)}
  have eqv : ∀ s, τ ≤ s → (s ∈ S ↔ Only R i τ s ∧ Only Q j τ s) := fun s hs => by
    rw [only_iff h.R_mono h.R_sum h0 hs, only_iff h.Q_mono h.Q_sum h0 hs]; rfl
  have sub : Icc τ τ' ⊆ Ici 0 := fun s hs => h0.trans hs.1
  suffices Icc τ τ' ⊆ S from fun s hs => (eqv s hs.1).1 (this hs)
  refine IsClosed.Icc_subset_of_forall_exists_gt ?_ (by simp [S]) ?_
  · have e : S ∩ Icc τ τ' = {s ∈ Icc τ τ' | R i s - (R i τ + (s - τ)) = 0} ∩
        {s ∈ Icc τ τ' | Q j s - (Q j τ + (s - τ)) = 0} := by
      ext s; simp only [S, mem_inter_iff, mem_ofPred_eq, sub_eq_zero]; tauto
    rw [e]
    refine IsClosed.inter ?_ ?_
    · exact ((((h.R_cont i).mono sub).sub (by fun_prop))).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton
    · exact ((((h.Q_cont j).mono sub).sub (by fun_prop))).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_singleton
  · rintro x ⟨hxS, hx1, hx2⟩ y hy
    rcases hx1.eq_or_lt with rfl | hl
    · obtain ⟨δ, hδ, hb⟩ := hstart
      set z := min (min (τ + δ) y) τ'
      have z0 : τ < z := lt_min (lt_min (by linarith) hy) hx2
      have z1 : z ≤ τ + δ := (min_le_left _ _).trans (min_le_left _ _)
      have z2 : z ≤ y := (min_le_left _ _).trans (min_le_right _ _)
      exact ⟨z, (eqv z z0.le).2 (hb z ⟨z0.le, z1⟩ (min_le_right _ _)), z0, z2⟩
    · have hx0 := h0.trans hl.le
      obtain ⟨o1, o2⟩ := (eqv x hl.le).1 hxS
      have pu := fun i' : {i' // i' ≠ i} =>
        persist hx0 (h.U_cont i') (h.U_cont i) (hu x ⟨hl, hx2⟩ o2 i' i'.2)
      have pv := fun j' : {j' // j' ≠ j} =>
        persist hx0 (h.V_cont j') (h.V_cont j) (hv x ⟨hl, hx2⟩ o1 j' j'.2)
      choose du du0 hdu using pu
      choose dv dv0 hdv using pv
      obtain ⟨δ, hδ, hδu, hδv⟩ : ∃ δ > 0, (∀ i', δ ≤ du i') ∧ ∀ j', δ ≤ dv j' := by
        have a := fun i' => Iio_mem_nhds (du0 i'); have b := fun j' => Iio_mem_nhds (dv0 j')
        have := ((eventually_all.2 a).and (eventually_all.2 b)).filter_mono
          (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
        obtain ⟨δ, ⟨h1, h2⟩, h3⟩ := (this.and self_mem_nhdsWithin).exists
        exact ⟨δ, h3, fun i' => (h1 i').le, fun j' => (h2 j').le⟩
      set z := min (x + δ) y
      have z0 : x < z := lt_min (by linarith) hy
      have z1 : z ≤ x + δ := min_le_left _ _
      have r := only_of_others (i := i) h.R_sum hx0 z0.le fun i' hi => h.R_stuck hx0 z0.le fun σ hσ =>
        ⟨i, hdu ⟨i', hi⟩ σ ⟨hσ.1.le, by linarith [hσ.2, hδu ⟨i', hi⟩]⟩⟩
      have q := only_of_others (i := j) h.Q_sum hx0 z0.le fun j' hj => h.Q_stuck hx0 z0.le fun σ hσ =>
        ⟨j, hdv ⟨j', hj⟩ σ ⟨hσ.1.le, by linarith [hσ.2, hδv ⟨j', hj⟩]⟩⟩
      refine ⟨z, ⟨?_, ?_⟩, z0, min_le_right _ _⟩
      · have := r i; have := hxS.1; simp only [ite_true] at *; linarith
      · have := q j; have := hxS.2; simp only [ite_true] at *; linarith

/-- Start of a segment at which the row is strictly best. -/
lemma Play.start_row (h : Play g R Q) (i j : Fin 3) {τ τ' : ℝ} (h0 : 0 ≤ τ)
    (hr : ∀ i', i' ≠ i → U g Q i' τ < U g Q i τ)
    (hv : ∀ s ∈ Ioo τ τ', Only R i τ s → ∀ j', j' ≠ j → V g R j' s < V g R j s) :
    ∃ δ > 0, ∀ s ∈ Icc τ (τ + δ), s ≤ τ' → Only R i τ s ∧ Only Q j τ s := by
  have pu := fun i' : {i' // i' ≠ i} => persist h0 (h.U_cont i') (h.U_cont i) (hr i' i'.2)
  choose du du0 hdu using pu
  obtain ⟨δ, hδ, hδu⟩ : ∃ δ > 0, ∀ i', δ ≤ du i' := by
    have := (eventually_all.2 fun i' => Iio_mem_nhds (du0 i')).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    obtain ⟨δ, h1, h3⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨δ, h3, fun i' => (h1 i').le⟩
  have r : ∀ s ∈ Icc τ (τ + δ), Only R i τ s := fun s hs =>
    only_of_others h.R_sum h0 hs.1 fun i' hi => h.R_stuck h0 hs.1 fun σ hσ =>
      ⟨i, hdu ⟨i', hi⟩ σ ⟨hσ.1.le, by linarith [hσ.2, hs.2, hδu ⟨i', hi⟩]⟩⟩
  refine ⟨δ, hδ, fun s hs hs' => ⟨r s hs, ?_⟩⟩
  exact only_of_others h.Q_sum h0 hs.1 fun j' hj => h.Q_stuck h0 hs.1 fun σ hσ =>
    ⟨j, hv σ ⟨hσ.1, hσ.2.trans_le hs'⟩ (r σ ⟨hσ.1.le, by linarith [hσ.2, hs.2]⟩) j' hj⟩

/-- Start of a segment at which the column is strictly best. -/
lemma Play.start_col (h : Play g R Q) (i j : Fin 3) {τ τ' : ℝ} (h0 : 0 ≤ τ)
    (hc : ∀ j', j' ≠ j → V g R j' τ < V g R j τ)
    (hu : ∀ s ∈ Ioo τ τ', Only Q j τ s → ∀ i', i' ≠ i → U g Q i' s < U g Q i s) :
    ∃ δ > 0, ∀ s ∈ Icc τ (τ + δ), s ≤ τ' → Only R i τ s ∧ Only Q j τ s := by
  have pv := fun j' : {j' // j' ≠ j} => persist h0 (h.V_cont j') (h.V_cont j) (hc j' j'.2)
  choose dv dv0 hdv using pv
  obtain ⟨δ, hδ, hδv⟩ : ∃ δ > 0, ∀ j', δ ≤ dv j' := by
    have := (eventually_all.2 fun j' => Iio_mem_nhds (dv0 j')).filter_mono
      (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
    obtain ⟨δ, h1, h3⟩ := (this.and self_mem_nhdsWithin).exists
    exact ⟨δ, h3, fun j' => (h1 j').le⟩
  have q : ∀ s ∈ Icc τ (τ + δ), Only Q j τ s := fun s hs =>
    only_of_others h.Q_sum h0 hs.1 fun j' hj => h.Q_stuck h0 hs.1 fun σ hσ =>
      ⟨j, hdv ⟨j', hj⟩ σ ⟨hσ.1.le, by linarith [hσ.2, hs.2, hδv ⟨j', hj⟩]⟩⟩
  refine ⟨δ, hδ, fun s hs hs' => ⟨?_, q s hs⟩⟩
  exact only_of_others h.R_sum h0 hs.1 fun i' hi => h.R_stuck h0 hs.1 fun σ hσ =>
    ⟨i, hu σ ⟨hσ.1, hσ.2.trans_le hs'⟩ (q σ ⟨hσ.1.le, by linarith [hσ.2, hs.2]⟩) i' hi⟩

end HofbauerBR

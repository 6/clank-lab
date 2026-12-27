import BoundedTreewidth.Halve
import BoundedTreewidth.Moment

/-!
# Existence of splits, and a good automorphism
-/

namespace BTW

variable {V : Type} [Fintype V] {K : SimpleGraph V}

/-- The number of parts of a split. -/
def np : ℕ := Fintype.card (Fin 9 → Bool)

theorem two_le_np : 2 ≤ np := by
  simp only [np, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; norm_num

noncomputable def npEquiv : Fin np ≃ (Fin 9 → Bool) := (Fintype.equivFin (Fin 9 → Bool)).symm

attribute [irreducible] np

/-- The bound for the separators. -/
def cS (t : ℕ) : ℕ := 512 * (t + 1)
/-- The bound for the number of terminals. -/
def bT (t : ℕ) : ℕ := 4 * cS t

omit [Fintype V] in
theorem Split.child_nbr_sub {σ : K ≃g K} {U : Set V} {l : ℕ} (sp : Split K σ U l) (i : Fin l) :
    nbr K (sp.child i) ⊆ nbr K (sp.P i) ∪ sp.D := by
  intro w hw
  by_cases h : w ∈ sp.P i
  · exact .inr ((sp.child_nbr hw).resolve_left (sp.part_not_F h))
  · obtain ⟨-, u, hu, h'⟩ := hw
    exact .inl ⟨h, u, hu.1, h'⟩

theorem Split.card_D {σ : K ≃g K} {U : Set V} {l : ℕ} (sp : Split K σ U l) :
    sp.D.ncard ≤ sp.F.ncard := by
  refine Set.ncard_le_ncard_of_injOn σ.symm (fun v hv => hv.2) σ.symm.injective.injOn
    (Set.toFinite _)

omit [Fintype V] in
theorem Split.card_X {σ : K ≃g K} {U : Set V} {l : ℕ} (sp : Split K σ U l) :
    sp.X.ncard = sp.Y.ncard := by
  refine Set.ncard_congr (fun v _ => σ v) (fun v hv => sp.mem_X_iff.1 hv)
    (fun a b _ _ h => σ.injective h) fun v hv => ⟨σ.symm v, sp.mem_X_iff.2 (by simpa using hv), by simp⟩

/-- **[(A.1)]** Every interior with few terminals has a split with a bounded separator into
parts of at most a quarter of the size, whose children have few terminals, and which copies as
much as possible. -/
theorem bigSplit {t : ℕ} (hK : WidthLE K t) (σ : K ≃g K) (U : Set V)
    (hT : (nbr K U).ncard ≤ bT t) :
    ∃ sp : Split K σ U np, sp.S.ncard ≤ cS t ∧ (∀ i, 4 * (sp.P i).ncard ≤ U.ncard) ∧
      sp.D.ncard ≤ bT t ∧ (∀ i, (nbr K (sp.child i)).ncard ≤ bT t) ∧
      ∀ i j, i ≠ j → {v | v ∈ sp.P i ∧ σ v ∈ sp.P j}.ncard ≤ sp.Y.ncard := by
  classical
  set T := nbr K U with hTdef
  let N : ℝ := U.ncard
  let b : ℝ := bT t
  have hb : 0 < b := by simp [b, bT, cS]; positivity
  have hN : 0 ≤ N := by positivity
  let μ : V → ℝ := fun v => (if v ∈ U then N⁻¹ else 0) + (if v ∈ T then b⁻¹ else 0) +
    (if σ.symm v ∈ T then b⁻¹ else 0)
  have hbi : 0 < b⁻¹ := inv_pos.2 hb
  have hNi : 0 ≤ N⁻¹ := inv_nonneg.2 hN
  have hμ : ∀ v, 0 ≤ μ v := fun v => by
    simp only [μ]; split_ifs <;> positivity
  have hcard : ∀ (A : Set V) (x : ℝ), ∑ v, (if v ∈ A then x else 0) = A.ncard * x := by
    intro A x
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul,
      ← Set.ncard_coe_finset]
    simp
  have htot : ∑ v, μ v ≤ 3 := by
    simp only [μ, Finset.sum_add_distrib]
    have h1 := hcard U N⁻¹
    have h2 := hcard T b⁻¹
    have h3 : ∑ v, (if σ.symm v ∈ T then b⁻¹ else 0) = T.ncard * b⁻¹ := by
      rw [← h2]
      exact Fintype.sum_equiv σ.symm.toEquiv _ _ fun _ => rfl
    have h4 : (U.ncard : ℝ) * N⁻¹ ≤ 1 := mul_inv_le_one
    have h5 : (T.ncard : ℝ) * b⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hb]
      exact Nat.cast_le.2 hT
    linarith
  obtain ⟨S', π, -, a2, a3, a4⟩ := partition hK μ hμ 9 (U ∪ T).toFinset
  let Q : (Fin 9 → Bool) → Finset V := fun i => ((U ∪ T).toFinset \ S').filter fun v => π v = i
  have hQ : ∀ i, ∑ v ∈ Q i, μ v ≤ 1 / 4 := by
    intro i
    have h1 := a4 i
    have h2 : ∑ v ∈ (U ∪ T).toFinset, μ v ≤ 3 :=
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ => hμ v).trans htot
    change 4 ^ 9 * ∑ v ∈ Q i, μ v ≤ _ at h1
    have h3 : (4 : ℝ) ^ 9 * ∑ v ∈ Q i, μ v ≤ 3 ^ 9 * 3 := h1.trans (by gcongr)
    norm_num at h3 ⊢
    linarith
  have hQc : ∀ i (A : Set V) (x y : ℝ), 0 < x → (∀ v ∈ A, v ∈ Q i ∧ x⁻¹ ≤ μ v) → x = y →
      4 * (A.ncard : ℝ) ≤ y := by
    rintro i A x _ hx hA rfl
    have h1 : (A.ncard : ℝ) * x⁻¹ ≤ 1 / 4 := by
      rw [← hcard A x⁻¹]
      calc ∑ v, (if v ∈ A then x⁻¹ else 0) = ∑ v ∈ Q i, (if v ∈ A then x⁻¹ else 0) := by
            symm
            refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => ite_eq_right fun h => ?_
            exact hv (hA v h).1
        _ ≤ ∑ v ∈ Q i, μ v := by
            refine Finset.sum_le_sum fun v _ => ?_
            split_ifs with h
            exacts [(hA v h).2, hμ v]
        _ ≤ _ := hQ i
    rw [← div_eq_mul_inv, div_le_iff₀ hx] at h1
    linarith
  have hS'c : S'.card ≤ cS t := by
    have : S'.card + (t + 1) ≤ 512 * (t + 1) := by simpa using a2
    unfold cS
    omega
  have hin : ∀ v, v ∈ (U ∪ T).toFinset \ S' ↔ (v ∈ U ∨ v ∈ T) ∧ v ∉ S' := by
    intro v; simp
  let P : (Fin 9 → Bool) → Set V := fun i => {v | v ∈ U ∧ v ∉ S' ∧ π v = i}
  -- a pair of parts that copies most
  let ε : Fin np ≃ (Fin 9 → Bool) := npEquiv
  let cp : Fin np × Fin np → ℕ := fun p => {v | v ∈ P (ε p.1) ∧ σ v ∈ P (ε p.2)}.ncard
  obtain ⟨p, hp, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun p : Fin np × Fin np => p.1 ≠ p.2) cp
    ⟨(⟨0, by have := two_le_np; omega⟩, ⟨1, by have := two_le_np; omega⟩), by simp⟩
  let sp : Split K σ U np :=
    { S := {v | v ∈ U ∧ v ∈ S'}
      S_sub := fun v h => h.1
      P := fun i => P (ε i)
      P_sub := fun i v h => h.1
      P_S := fun i v h h' => h.2.1 h'.2
      cover := fun u hu hS => ⟨ε.symm (π u), hu, fun h => hS ⟨hu, h⟩, by simp⟩
      disj := fun i j v h h' => ε.injective (h.2.2.symm.trans h'.2.2)
      noEdge := fun i j u v h h' hadj => ε.injective (by
        rw [← h.2.2, ← h'.2.2]
        exact a3 u ((hin u).2 ⟨.inl h.1, h.2.1⟩) v ((hin v).2 ⟨.inl h'.1, h'.2.1⟩) hadj)
      don := p.1
      rcv := p.2
      ne := (Finset.mem_filter.1 hp).2 }
  have hSc : sp.S.ncard ≤ cS t := by
    refine le_trans ?_ hS'c
    rw [← Set.ncard_coe_finset]
    exact Set.ncard_le_ncard (fun v h => h.2) (Set.toFinite _)
  have hPQ : ∀ i v, v ∈ sp.P i → v ∈ Q (ε i) := fun i v h =>
    Finset.mem_filter.2 ⟨(hin v).2 ⟨.inl h.1, h.2.1⟩, h.2.2⟩
  have hnP : ∀ i, (nbr K (sp.P i)).ncard ≤ cS t + cS t := by
    intro i
    let A : Set V := {v | v ∈ T ∧ v ∈ Q (ε i)}
    have h1 : nbr K (sp.P i) ⊆ (S' : Set V) ∪ A := by
      rintro w ⟨hw, u, hu, hadj⟩
      by_cases hwS : w ∈ S'
      · exact .inl hwS
      · right
        have hwUT : w ∈ U ∨ w ∈ T := by
          by_cases hwU : w ∈ U
          · exact .inl hwU
          · exact .inr ⟨hwU, u, hu.1, hadj⟩
        have hwin := (hin w).2 ⟨hwUT, hwS⟩
        have hπ : π w = ε i := by
          rw [← hu.2.2]
          exact (a3 u ((hin u).2 ⟨.inl hu.1, hu.2.1⟩) w hwin hadj).symm
        refine ⟨hwUT.resolve_left fun h => hw ⟨h, hwS, hπ⟩, Finset.mem_filter.2 ⟨hwin, hπ⟩⟩
    have h2 : 4 * (A.ncard : ℝ) ≤ b := hQc (ε i) A b b hb (fun v hv => ⟨hv.2, by
      simp only [μ, ite_eq_left hv.1]
      have h1 : 0 ≤ (if v ∈ U then N⁻¹ else 0) := by split_ifs <;> positivity
      have h2 : 0 ≤ (if σ.symm v ∈ T then b⁻¹ else 0) := by split_ifs <;> positivity
      linarith⟩) rfl
    have h2' : 4 * A.ncard ≤ bT t := by
      have h2 : 4 * (A.ncard : ℝ) ≤ (bT t : ℝ) := h2
      exact_mod_cast h2
    have h3 := (Set.ncard_le_ncard h1 (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    rw [Set.ncard_coe_finset] at h3
    unfold bT at h2'
    omega
  have hD : sp.D.ncard ≤ cS t + cS t := by
    let A : Set V := {v | σ.symm v ∈ T ∧ v ∈ Q (ε p.2)}
    have h1 : sp.D ⊆ (σ '' sp.S) ∪ A := by
      rintro v ⟨hv, h | h⟩
      · exact .inr ⟨h, hPQ _ _ hv⟩
      · exact .inl ⟨_, h, by simp⟩
    have h2 : 4 * (A.ncard : ℝ) ≤ b := hQc (ε p.2) A b b hb (fun v hv => ⟨hv.2, by
      simp only [μ, ite_eq_left hv.1]
      have h1 : 0 ≤ (if v ∈ U then N⁻¹ else 0) := by split_ifs <;> positivity
      have h2 : 0 ≤ (if v ∈ T then b⁻¹ else 0) := by split_ifs <;> positivity
      linarith⟩) rfl
    have h2' : 4 * A.ncard ≤ bT t := by
      have h2 : 4 * (A.ncard : ℝ) ≤ (bT t : ℝ) := h2
      exact_mod_cast h2
    have h3 := (Set.ncard_le_ncard h1 (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have h4 := Set.ncard_image_le (f := σ) (Set.toFinite sp.S)
    unfold bT at h2'
    omega
  refine ⟨sp, hSc, fun i => ?_, by unfold bT; omega, fun i => ?_, fun i j hij => ?_⟩
  · by_cases h0 : (sp.P i).ncard = 0
    · rw [h0]; omega
    have hpos : 0 < U.ncard := lt_of_lt_of_le (Nat.pos_of_ne_zero h0)
      (Set.ncard_le_ncard (sp.P_sub i) (Set.toFinite _))
    have hN' : 0 < N := Nat.cast_pos.2 hpos
    have h2 : 4 * ((sp.P i).ncard : ℝ) ≤ N := hQc (ε i) (sp.P i) N N hN' (fun v hv => ⟨hPQ i v hv, by
      simp only [μ, ite_eq_left (show v ∈ U from hv.1)]
      have h1 : 0 ≤ (if v ∈ T then b⁻¹ else 0) := by split_ifs; exacts [hbi.le, le_rfl]
      have h2 : 0 ≤ (if σ.symm v ∈ T then b⁻¹ else 0) := by split_ifs; exacts [hbi.le, le_rfl]
      linarith⟩) rfl
    have h2 : 4 * ((sp.P i).ncard : ℝ) ≤ (U.ncard : ℝ) := h2
    exact_mod_cast h2
  · have h3 := (Set.ncard_le_ncard (sp.child_nbr_sub i) (Set.toFinite _)).trans
      (Set.ncard_union_le _ _)
    have := hnP i
    unfold bT
    omega
  · rw [← sp.card_X]
    exact hmax (i, j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩)

/-- The edges of `K` inside `U`. -/
def within (K : SimpleGraph V) (U : Set V) : SimpleGraph V where
  Adj a b := K.Adj a b ∧ a ∈ U ∧ b ∈ U
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun a h => K.loopless.irrefl a h.1⟩

/-- **A split of a small piece** without separator, which copies at least a quarter of the
vertices whose images lie in another component. -/
theorem smallSplit (σ : K ≃g K) (U : Set V) {l : ℕ} (hl : 2 ≤ l) :
    ∃ sp : Split K σ U l, sp.S = ∅ ∧
      {v | v ∈ U ∧ σ v ∈ U ∧ ¬ (within K U).Reachable v (σ v)}.ncard ≤ 4 * sp.Y.ncard := by
  classical
  let κ := (within K U).connectedComponentMk
  let G : Finset V := Finset.univ.filter fun v => v ∈ U ∧ σ v ∈ U ∧ κ v ≠ κ (σ v)
  have hC : Fintype (within K U).ConnectedComponent := Fintype.ofFinite _
  -- averages over all choices of a side for every component
  have h4 : ∀ a b : (within K U).ConnectedComponent, a ≠ b →
      Fintype.card ((within K U).ConnectedComponent → Bool) ≤
        4 * (Finset.univ.filter fun s : (within K U).ConnectedComponent → Bool =>
          s a = true ∧ s b = false).card := by
    intro a b hab
    let F : ((within K U).ConnectedComponent → Bool) →
        ((within K U).ConnectedComponent → Bool) × (Bool × Bool) :=
      fun s => (Function.update (Function.update s a true) b false, (s a, s b))
    have hF : Function.Injective F := by
      intro s s' h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      funext x
      by_cases hb : x = b
      · rw [hb]; exact congrArg Prod.snd h2
      · by_cases ha : x = a
        · rw [ha]; exact congrArg Prod.fst h2
        · have := congrFun h1 x
          simpa [F, Function.update_of_ne hb, Function.update_of_ne ha] using this
    have h1 : (Finset.univ : Finset ((within K U).ConnectedComponent → Bool)).card ≤
        ((Finset.univ.filter fun s : (within K U).ConnectedComponent → Bool =>
          s a = true ∧ s b = false) ×ˢ (Finset.univ : Finset (Bool × Bool))).card := by
      refine Finset.card_le_card_of_injOn F (fun s _ => ?_) hF.injOn
      simp [F, Function.update_of_ne hab]
    rw [Finset.card_product, Finset.card_univ] at h1
    simpa [mul_comm] using h1
  obtain ⟨s, -, hs⟩ : ∃ s ∈ (Finset.univ : Finset ((within K U).ConnectedComponent → Bool)),
      G.card ≤ 4 * (G.filter fun v => s (κ v) = true ∧ s (κ (σ v)) = false).card := by
    refine Finset.exists_le_of_sum_le ⟨fun _ => true, Finset.mem_univ _⟩ ?_
    rw [← Finset.mul_sum]
    simp only [Finset.card_filter]
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_comm,
      ← smul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun v hv => ?_
    rw [← Finset.card_filter]
    exact h4 _ _ (Finset.mem_filter.1 hv).2.2.2
  let P : ℕ → Set V := fun i => if i = 0 then {v | v ∈ U ∧ s (κ v) = true} else
    if i = 1 then {v | v ∈ U ∧ s (κ v) = false} else ∅
  have hPU : ∀ i v, v ∈ P i → v ∈ U ∧ ∀ j w, w ∈ P j → s (κ v) = s (κ w) → i = j := by
    intro i v hv
    have key : ∀ i v, v ∈ P i → v ∈ U ∧ ((i = 0 ∧ s (κ v) = true) ∨ (i = 1 ∧ s (κ v) = false)) := by
      intro i v hv
      simp only [P] at hv
      split_ifs at hv with h1 h2
      · exact ⟨hv.1, .inl ⟨h1, hv.2⟩⟩
      · exact ⟨hv.1, .inr ⟨h2, hv.2⟩⟩
      · exact hv.elim
    refine ⟨(key i v hv).1, fun j w hw h => ?_⟩
    rcases (key i v hv).2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases (key j w hw).2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
    · omega
    · rw [h2, h4] at h; cases h
    · rw [h2, h4] at h; cases h
    · omega
  let sp : Split K σ U l :=
    { S := ∅
      S_sub := Set.empty_subset _
      P := fun i => P i
      P_sub := fun i v h => (hPU i v h).1
      P_S := fun _ _ _ h => h
      cover := fun u hu _ => by
        cases h : s (κ u) with
        | true => exact ⟨⟨0, by omega⟩, by simp [P, hu, h]⟩
        | false => exact ⟨⟨1, by omega⟩, by simp [P, hu, h]⟩
      disj := fun i j v h h' => Fin.ext ((hPU i v h).2 j v h' rfl)
      noEdge := fun i j u v h h' hadj => Fin.ext ((hPU i u h).2 j v h' (by
        have : κ u = κ v := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj
          ⟨hadj, (hPU i u h).1, (hPU j v h').1⟩
        rw [this]))
      don := ⟨0, by omega⟩
      rcv := ⟨1, by omega⟩
      ne := by simp }
  refine ⟨sp, rfl, ?_⟩
  have h1 : {v | v ∈ U ∧ σ v ∈ U ∧ ¬ (within K U).Reachable v (σ v)} = (G : Set V) := by
    ext v
    simp only [G, Set.mem_ofPred_eq, Finset.coe_filter, Finset.mem_univ, true_and, κ, ne_eq,
      SimpleGraph.ConnectedComponent.eq]
  rw [h1, Set.ncard_coe_finset, ← sp.card_X]
  refine hs.trans (Nat.mul_le_mul_left _ ?_)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard (fun v hv => ?_) (Set.toFinite _)
  rw [Finset.mem_coe, Finset.mem_filter] at hv
  have hv1 := (Finset.mem_filter.1 hv.1).2
  exact ⟨by simp [sp, P, hv1.1, hv.2.1], by simp [sp, P, hv1.2.1, hv.2.2]⟩

/-! ### An automorphism that moves most vertices far away -/

theorem exists_aut {C τ : Type} [Nonempty V] (p : Piece C V τ) (A : V → Finset V) (M : ℕ)
    (hA : ∀ v, (A v).card ≤ M) :
    ∃ i : Piece.Iso p p, {v | i.e v ∈ A v}.ncard ≤ M * p.orbits := by
  classical
  let Γ : Finset (Equiv.Perm V) := Finset.univ.filter fun e => ∃ i : Piece.Iso p p, i.e = e
  have hΓ : ∀ e, e ∈ Γ ↔ ∃ i : Piece.Iso p p, i.e = e := fun e => by simp [Γ]
  have h1 : (1 : Equiv.Perm V) ∈ Γ := (hΓ _).2 ⟨.refl p, rfl⟩
  have hO : Fintype (Orb p) := Fintype.ofFinite _
  let o : V → Orb p := fun v => Quot.mk _ v
  let O : V → Finset V := fun v => Finset.univ.filter fun w => o w = o v
  let n : V → V → ℕ := fun v w => (Γ.filter fun e => e v = w).card
  -- the image of `v` is uniform in its orbit
  have hn : ∀ v w w', o w = o w' → n v w ≤ n v w' := by
    intro v w w' h
    obtain ⟨j, hj⟩ := Orb.exact h
    refine Finset.card_le_card_of_injOn (fun e => e.trans j.e) (fun e he => ?_) fun e _ e' _ h => ?_
    · rw [Finset.mem_coe, Finset.mem_filter] at he ⊢
      obtain ⟨i, hi⟩ := (hΓ e).1 he.1
      refine ⟨(hΓ _).2 ⟨i.trans j, by rw [← hi]; rfl⟩, ?_⟩
      change j.e (e v) = w'
      rw [he.2, hj]
    · ext x
      have := congrArg (fun f : Equiv.Perm V => j.e.symm (f x)) h
      simpa using this
  have hn0 : ∀ v w, o w ≠ o v → n v w = 0 := by
    intro v w h
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun e he hev => h ?_)
    obtain ⟨i, rfl⟩ := (hΓ e).1 he
    exact (Quot.sound ⟨i, hev⟩).symm
  have hsum : ∀ v (B : Finset V), ∑ w ∈ B, n v w ≤ Γ.card := by
    intro v B
    simp only [n]
    rw [← Finset.card_biUnion (fun a _ b _ hab => Finset.disjoint_left.2 fun e h h' =>
      hab ((Finset.mem_filter.1 h).2.symm.trans (Finset.mem_filter.1 h').2))]
    exact Finset.card_le_card (Finset.biUnion_subset.2 fun w _ => Finset.filter_subset _ _)
  have hO0 : ∀ v, 0 < (O v).card := fun v => Finset.card_pos.2 ⟨v, by simp [O]⟩
  have hnO : ∀ v w, (n v w : ℚ) ≤ Γ.card / (O v).card := by
    intro v w
    rw [le_div_iff₀ (by exact_mod_cast hO0 v)]
    by_cases h : o w = o v
    · have h2 : ∑ _x ∈ O v, n v w ≤ ∑ x ∈ O v, n v x := Finset.sum_le_sum fun x hx =>
        hn v w x (h.trans (Finset.mem_filter.1 hx).2.symm)
      rw [Finset.sum_const, smul_eq_mul] at h2
      have := h2.trans (hsum v (O v))
      rw [mul_comm]
      exact_mod_cast this
    · rw [hn0 v w h]; simp
  have hinv : ∑ v, (1 : ℚ) / (O v).card = p.orbits := by
    have : ∑ v, (1 : ℚ) / (O v).card = ∑ x : Orb p, ∑ v ∈ Finset.univ.filter (fun v => o v = x),
        (1 : ℚ) / (O v).card := (Finset.sum_fiberwise _ _ _).symm
    rw [this]
    have h2 : ∀ x : Orb p, ∑ v ∈ Finset.univ.filter (fun v => o v = x),
        (1 : ℚ) / (O v).card = 1 := by
      intro x
      induction x using Quot.inductionOn with
      | h u =>
        have h3 : ∀ v ∈ Finset.univ.filter (fun v => o v = Quot.mk _ u),
            (1 : ℚ) / (O v).card = 1 / (O u).card := by
          intro v hv
          have : O v = O u := by
            have h4 : o v = o u := (Finset.mem_filter.1 hv).2
            simp only [O, h4]
          rw [this]
        rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul]
        have h5 : ((O u).card : ℚ) ≠ 0 := by exact_mod_cast (hO0 u).ne'
        change ((O u).card : ℚ) * (1 / (O u).card) = 1
        field_simp
    rw [Finset.sum_congr rfl fun x _ => h2 x]
    simp [Piece.orbits, Nat.card_eq_fintype_card]
  obtain ⟨e, he, hle⟩ : ∃ e ∈ Γ,
      ((Finset.univ.filter fun v => e v ∈ A v).card : ℚ) ≤ M * p.orbits := by
    refine Finset.exists_le_of_sum_le ⟨1, h1⟩ ?_
    have h2 : ∑ e ∈ Γ, ((Finset.univ.filter fun v => e v ∈ A v).card : ℚ)
        = ∑ v, ∑ w ∈ A v, (n v w : ℚ) := by
      simp only [Finset.card_filter, Nat.cast_sum, n]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [← Nat.cast_sum, Finset.sum_ite_eq]
    rw [h2, Finset.sum_const, nsmul_eq_mul]
    calc ∑ v, ∑ w ∈ A v, (n v w : ℚ) ≤ ∑ v, (M : ℚ) * Γ.card * (1 / (O v).card) := by
          refine Finset.sum_le_sum fun v _ => ?_
          calc ∑ w ∈ A v, (n v w : ℚ) ≤ ∑ _w ∈ A v, (Γ.card : ℚ) / (O v).card :=
                Finset.sum_le_sum fun w _ => hnO v w
            _ = (A v).card * ((Γ.card : ℚ) / (O v).card) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ M * ((Γ.card : ℚ) / (O v).card) := by
                gcongr
                exact_mod_cast hA v
            _ = _ := by ring
      _ = _ := by rw [← Finset.mul_sum, hinv]; ring
  obtain ⟨i, rfl⟩ := (hΓ e).1 he
  refine ⟨i, ?_⟩
  have : {v | i.e v ∈ A v} = ((Finset.univ.filter fun v => i.e v ∈ A v : Finset V) : Set V) := by
    ext v; simp
  rw [this, Set.ncard_coe_finset]
  exact_mod_cast hle

end BTW

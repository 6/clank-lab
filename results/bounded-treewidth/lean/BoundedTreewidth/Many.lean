import BoundedTreewidth.Splits

/-!
# Recursive splitting copies many vertices
-/

namespace BTW

variable {V : Type}

/-- `Rec K σ t K₀ U y`: recursive splitting of `U` along `σ`, where only sets with more than `K₀`
vertices are split again, copies `y` vertices in total. -/
inductive Rec (K : SimpleGraph V) (σ : K ≃g K) (t K₀ : ℕ) : Set V → ℕ → Prop
  | leaf {U : Set V} (hU : U.ncard ≤ K₀) : Rec K σ t K₀ U 0
  | small {U : Set V} (hU : U.ncard ≤ K₀) (sp : Split K σ U np) (hS : sp.S = ∅) :
      Rec K σ t K₀ U sp.Y.ncard
  | node {U : Set V} (hU : K₀ < U.ncard) (sp : Split K σ U np) (y : Fin np → ℕ)
      (hS : sp.S.ncard ≤ cS t) (hD : sp.D.ncard ≤ bT t)
      (hP : ∀ i, 4 * (sp.P i).ncard ≤ U.ncard) (hT : ∀ i, (nbr K (sp.child i)).ncard ≤ bT t)
      (hch : ∀ i, Rec K σ t K₀ (sp.child i) (y i)) :
      Rec K σ t K₀ U (sp.Y.ncard + ∑ i, y i)

variable [Fintype V] {K : SimpleGraph V} {σ : K ≃g K}

/-- The children are disjoint subsets. -/
theorem Split.sum_child_le {U : Set V} {l : ℕ} (sp : Split K σ U l) (A : Set V) :
    ∑ i, (A ∩ sp.child i).ncard ≤ (A ∩ U).ncard := by
  classical
  have h1 : ∀ i, (A ∩ sp.child i).ncard = (Finset.univ.filter fun v => v ∈ A ∩ sp.child i).card :=
    fun i => by rw [← Set.ncard_coe_finset]; simp
  simp only [h1]
  rw [← Finset.card_biUnion]
  · rw [← Set.ncard_coe_finset]
    refine Set.ncard_le_ncard (fun v hv => ?_) (Set.toFinite _)
    simp only [Finset.coe_biUnion, Set.mem_iUnion, Finset.mem_coe, Finset.mem_filter] at hv
    obtain ⟨i, -, -, h2⟩ := hv
    exact ⟨h2.1, sp.P_sub i h2.2.1⟩
  · intro i _ j _ hij
    refine Finset.disjoint_left.2 fun v h h' => hij ?_
    exact sp.disj i j v (Finset.mem_filter.1 h).2.2.1 (Finset.mem_filter.1 h').2.2.1

/-- The number of vertices of `U` with image in `U`. -/
noncomputable def pr (σ : K ≃g K) (U : Set V) : ℕ := {v | v ∈ U ∧ σ v ∈ U}.ncard

theorem pr_split {U : Set V} (sp : Split K σ U np)
    (hmax : ∀ i j, i ≠ j → {v | v ∈ sp.P i ∧ σ v ∈ sp.P j}.ncard ≤ sp.Y.ncard) :
    pr σ U ≤ ∑ i, pr σ (sp.child i) + 2 * (sp.S.ncard + sp.D.ncard) +
      (np * np + 2) * sp.Y.ncard := by
  classical
  let R : Set V := (sp.S ∪ sp.D) ∪ sp.Y
  have hR : R.ncard ≤ sp.S.ncard + sp.D.ncard + sp.Y.ncard :=
    (Set.ncard_union_le _ _).trans (Nat.add_le_add_right (Set.ncard_union_le _ _) _)
  let Q : Fin np × Fin np → Set V := fun p =>
    if p.1 = p.2 then ∅ else {v | v ∈ sp.P p.1 ∧ σ v ∈ sp.P p.2}
  have hQ : (⋃ p, Q p).ncard ≤ np * np * sp.Y.ncard := by
    refine (Set.ncard_iUnion_le_of_fintype _).trans ?_
    refine (Finset.sum_le_sum (g := fun _ => sp.Y.ncard) fun p _ => ?_).trans (by simp)
    simp only [Q]
    split_ifs with h
    · simp
    · exact hmax _ _ h
  have hsub : {v | v ∈ U ∧ σ v ∈ U} ⊆
      ((⋃ i, {v | v ∈ sp.child i ∧ σ v ∈ sp.child i}) ∪ (R ∪ σ.symm '' R)) ∪ ⋃ p, Q p := by
    rintro v ⟨h1, h2⟩
    by_cases h3 : v ∈ R
    · exact .inl (.inr (.inl h3))
    by_cases h4 : σ v ∈ R
    · exact .inl (.inr (.inr ⟨_, h4, by simp⟩))
    simp only [R, Set.mem_union, not_or] at h3 h4
    obtain ⟨i, hi⟩ := sp.cover v h1 h3.1.1
    obtain ⟨j, hj⟩ := sp.cover _ h2 h4.1.1
    by_cases hij : i = j
    · subst hij
      exact .inl (.inl (Set.mem_iUnion.2 ⟨i, ⟨hi, h3.2, h3.1.2⟩, hj, h4.2, h4.1.2⟩))
    · refine .inr (Set.mem_iUnion.2 ⟨(i, j), ?_⟩)
      simp only [Q, ite_eq_right hij]
      exact ⟨hi, hj⟩
  have h1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
  have h2 := Set.ncard_union_le (⋃ i, {v | v ∈ sp.child i ∧ σ v ∈ sp.child i}) (R ∪ σ.symm '' R)
  have h3 := Set.ncard_union_le R (σ.symm '' R)
  have h4 := Set.ncard_image_le (f := σ.symm) (Set.toFinite R)
  have h5 := Set.ncard_iUnion_le_of_fintype fun i => {v | v ∈ sp.child i ∧ σ v ∈ sp.child i}
  have h6 : (np * np + 2) * sp.Y.ncard = np * np * sp.Y.ncard + 2 * sp.Y.ncard := by ring
  change pr σ U ≤ _ at h1
  change _ ≤ ∑ i, pr σ (sp.child i) at h5
  omega

/-- The constant that a split costs. -/
def cN (t : ℕ) : ℕ := 2 * (cS t + bT t)

/-- A set of vertices has a recursive splitting that copies a positive proportion of the vertices
that `σ` moves within the set, except for a few. -/
theorem exists_rec {t K₀ : ℕ} (hK : WidthLE K t) (Z : Finset V) (C : V → Finset V)
    (hC : ∀ a ∉ Z, ∀ b ∉ Z, K.Adj a b → C a = C b) (hC' : ∀ a ∉ Z, a ∈ C a) :
    ∀ (n : ℕ) (U : Set V), U.ncard = n → (nbr K U).ncard ≤ bT t →
      ∃ y, Rec K σ t K₀ U y ∧
        K₀ * pr σ U + (if K₀ < n then cN t * K₀ else 0) ≤
          K₀ * ((np * np + 4) * y + K₀ * ((Z : Set V) ∩ U).ncard +
            ({v | σ v ∈ C v} ∩ U).ncard) + (if K₀ < n then 8 * cN t * n else 0) := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U hU hT
  by_cases hn : K₀ < n
  · obtain ⟨sp, hS, hP, hD, hnb, hmax⟩ := bigSplit hK σ U hT
    have hcP : ∀ i, (sp.child i).ncard ≤ (sp.P i).ncard := fun i =>
      Set.ncard_le_ncard (fun v hv => hv.1) (Set.toFinite _)
    have hc4 : ∀ i, 4 * (sp.child i).ncard ≤ n := fun i => by
      have := hP i
      have := hcP i
      omega
    choose y hy hy' using fun i => ih (sp.child i).ncard (by have := hc4 i; omega) (sp.child i) rfl
      (hnb i)
    refine ⟨_, .node (by omega) sp y hS hD hP hnb hy, ?_⟩
    have h1 := pr_split sp hmax
    have h2 := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hy' i
    have h3 := sp.sum_child_le (Z : Set V)
    have h4 := sp.sum_child_le {v | σ v ∈ C v}
    have h5 : ∑ i, (sp.child i).ncard ≤ n := by
      have := sp.sum_child_le Set.univ
      simpa [hU] using this
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const,
      smul_eq_mul] at h2
    -- the large children
    set Lg := Finset.univ.filter fun i => K₀ < (sp.child i).ncard
    have h6 : 8 * cN t * ∑ i ∈ Lg, (sp.child i).ncard + 2 * (cN t * K₀) ≤
        8 * cN t * n + Lg.card * (cN t * K₀) := by
      rcases Nat.lt_or_ge Lg.card 2 with hl | hl
      · have h7 : 4 * ∑ i ∈ Lg, (sp.child i).ncard ≤ n := by
          rw [Finset.mul_sum]
          calc ∑ i ∈ Lg, 4 * (sp.child i).ncard ≤ ∑ _i ∈ Lg, n := Finset.sum_le_sum fun i _ => hc4 i
            _ ≤ n := by
              rw [Finset.sum_const, smul_eq_mul]
              calc Lg.card * n ≤ 1 * n := Nat.mul_le_mul_right _ (by omega)
                _ = n := one_mul n
        have h8 : cN t * K₀ ≤ cN t * n := Nat.mul_le_mul_left _ hn.le
        have h9 : 8 * cN t * ∑ i ∈ Lg, (sp.child i).ncard ≤ 2 * (cN t * n) := by
          calc _ = 2 * cN t * (4 * ∑ i ∈ Lg, (sp.child i).ncard) := by ring
            _ ≤ 2 * cN t * n := Nat.mul_le_mul_left _ h7
            _ = _ := by ring
        have h10 : 8 * cN t * n = 8 * (cN t * n) := by ring
        omega
      · have h7 : ∑ i ∈ Lg, (sp.child i).ncard ≤ n :=
          (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans h5
        have h8 : 8 * cN t * ∑ i ∈ Lg, (sp.child i).ncard ≤ 8 * cN t * n :=
          Nat.mul_le_mul_left _ h7
        have h9 : 2 * (cN t * K₀) ≤ Lg.card * (cN t * K₀) := Nat.mul_le_mul_right _ hl
        omega
    have h7 : 2 * (sp.S.ncard + sp.D.ncard) ≤ cN t := by unfold cN; omega
    simp only [hn, ite_true]
    have h8 := Nat.mul_le_mul_left K₀ h1
    have h9 := Nat.mul_le_mul_left K₀ h3
    have h10 := Nat.mul_le_mul_left K₀ (Nat.mul_le_mul_left K₀ h3)
    have h11 := Nat.mul_le_mul_left K₀ h4
    have h12 := Nat.mul_le_mul_left K₀ h7
    have h13 : (np * np + 4) * (sp.Y.ncard + ∑ i, y i) =
      (np * np + 2) * sp.Y.ncard + 2 * sp.Y.ncard + (np * np + 4) * ∑ i, y i := by ring
    rw [h13]
    simp only [mul_add] at *
    have h14 : K₀ * cN t = cN t * K₀ := mul_comm _ _
    have h15 : Lg.card * (cN t * K₀) = cN t * (Lg.card * K₀) := by ring
    omega
  · simp only [hn, ite_false, add_zero]
    by_cases hZ : ((Z : Set V) ∩ U).ncard = 0
    · obtain ⟨sp, hS, hsp⟩ := smallSplit σ U two_le_np
      refine ⟨_, .small (by omega) sp hS, Nat.mul_le_mul_left _ ?_⟩
      have hZ' : ∀ v ∈ U, v ∉ Z := fun v hv h => by
        rw [Set.ncard_eq_zero (Set.toFinite _)] at hZ
        have : v ∈ (Z : Set V) ∩ U := ⟨h, hv⟩
        rw [hZ] at this
        exact this
      have hsub : {v | v ∈ U ∧ σ v ∈ U} ⊆
          {v | v ∈ U ∧ σ v ∈ U ∧ ¬ (within K U).Reachable v (σ v)} ∪ ({v | σ v ∈ C v} ∩ U) := by
        rintro v ⟨h1, h2⟩
        by_cases h3 : (within K U).Reachable v (σ v)
        · refine .inr ⟨?_, h1⟩
          have h4 : ∀ a b, (within K U).Walk a b → C a = C b := by
            intro a b p
            induction p with
            | nil => rfl
            | cons h _ ih => exact (hC _ (hZ' _ h.2.1) _ (hZ' _ h.2.2) h.1).trans ih
          obtain ⟨p⟩ := h3
          change σ v ∈ C v
          rw [h4 _ _ p]
          exact hC' _ (hZ' _ h2)
        · exact .inl ⟨h1, h2, h3⟩
      have h1 := (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (Set.ncard_union_le _ _)
      change pr σ U ≤ _ at h1
      have : 4 * sp.Y.ncard ≤ (np * np + 4) * sp.Y.ncard := Nat.mul_le_mul_right _ (by omega)
      omega
    · refine ⟨0, .leaf (by omega), Nat.mul_le_mul_left _ ?_⟩
      have h1 : pr σ U ≤ U.ncard := Set.ncard_le_ncard (fun v hv => hv.1) (Set.toFinite _)
      have h2 : K₀ * 1 ≤ K₀ * ((Z : Set V) ∩ U).ncard :=
        Nat.mul_le_mul_left _ (Nat.pos_of_ne_zero hZ)
      omega

/-- The denominator of the proportion of copied vertices. -/
noncomputable def cL : ℕ := 4 * (np * np + 4)

/-- **[Lemma 11]** A decorated block with few orbits has an automorphism along which recursive
splitting copies at least `k / cL` vertices. -/
theorem exists_many {C : Type} {t K₀ : ℕ} (hK₀ : 32 * cN t ≤ K₀) {k : ℕ}
    (p : Piece C V (Fin 0)) (hk : Fintype.card V = k) (hw : WidthLE p.G t)
    (ho : 128 * (t + 1) * K₀ * p.orbits ≤ k) :
    ∃ (σ : p.G ≃g p.G) (y : ℕ), (∀ v, p.col (σ v) = p.col v) ∧ Rec p.G σ t K₀ Set.univ y ∧
      k ≤ cL * y := by
  classical
  have hK0 : 0 < K₀ := by
    have : 0 < cN t := by unfold cN cS; positivity
    omega
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · refine ⟨SimpleGraph.Iso.refl, 0, fun _ => rfl, .leaf ?_, Nat.zero_le _⟩
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, hk]; omega
  have : Nonempty V := Fintype.card_pos_iff.1 (hk ▸ hk0)
  let M := 32 * (t + 1) * K₀
  have hM : 1 ≤ M := Nat.mul_pos (by omega) hK0
  obtain ⟨Z, A, -, z1, -, z2, z3⟩ := sparse hw M hM _ Finset.univ rfl
  rw [Finset.card_univ, hk] at z1
  let A' : V → Finset V := fun v => if v ∈ Z then ∅ else A v
  obtain ⟨i, hi⟩ := exists_aut p A' M fun v => by
    simp only [A']
    split_ifs with h
    · simp
    · exact (z2 v (by simp [h])).2.2
  let σ : p.G ≃g p.G := ⟨i.e, fun {a b} => (i.adj a b).symm⟩
  have hempty : nbr p.G Set.univ = ∅ := by
    ext v; exact ⟨fun h => h.1 trivial, fun h => h.elim⟩
  obtain ⟨y, hy, hle⟩ := exists_rec (σ := σ) (K₀ := K₀) hw Z A'
    (fun a ha b hb hab => by simp only [A', ha, hb, ite_false, z3 a (by simp [ha]) b (by simp [hb]) hab])
    (fun a ha => by simp only [A', ha, ite_false, (z2 a (by simp [ha])).1])
    k Set.univ (by rw [Set.ncard_univ, Nat.card_eq_fintype_card, hk]) (by simp [hempty])
  refine ⟨σ, y, fun v => (i.col v).symm, hy, ?_⟩
  have h1 : pr σ Set.univ = k := by
    simp [pr, Set.ncard_univ, hk]
  rw [h1, Set.inter_univ, Set.inter_univ, Set.ncard_coe_finset] at hle
  change _ ≤ K₀ * (_ + _ + {v | i.e v ∈ A' v}.ncard) + _ at hle
  set o := p.orbits
  set B := {v | i.e v ∈ A' v}.ncard
  have h2 : 4 * B ≤ k := by
    calc 4 * B ≤ 4 * (M * o) := Nat.mul_le_mul_left _ hi
      _ = 128 * (t + 1) * K₀ * o := by simp only [M]; ring
      _ ≤ k := ho
  have h3 : 4 * (K₀ * Z.card) ≤ k := by
    have h4 : M * Z.card ≤ 8 * (t + 1) * k := (Nat.le_add_right _ _).trans z1
    have h5 : 8 * (t + 1) * (4 * (K₀ * Z.card)) ≤ 8 * (t + 1) * k := by
      calc _ = M * Z.card := by simp only [M]; ring
        _ ≤ _ := h4
    exact Nat.le_of_mul_le_mul_left h5 (by positivity)
  have h4 : 4 * (8 * cN t * k) ≤ K₀ * k := by
    calc 4 * (8 * cN t * k) = 32 * cN t * k := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hK₀
  have h5 : (if K₀ < k then 8 * cN t * k else 0) ≤ 8 * cN t * k := by split_ifs <;> omega
  have h6 : K₀ * k ≤ K₀ * (cL * y) := by
    have h7 := Nat.mul_le_mul_left K₀ h2
    have h8 := Nat.mul_le_mul_left K₀ h3
    have h9 : K₀ * (cL * y) = 4 * (K₀ * ((np * np + 4) * y)) := by unfold cL; ring
    rw [h9]
    simp only [mul_add] at *
    have e1 : K₀ * (4 * B) = 4 * (K₀ * B) := by ring
    have e2 : K₀ * (4 * (K₀ * Z.card)) = 4 * (K₀ * (K₀ * Z.card)) := by ring
    omega
  exact Nat.le_of_mul_le_mul_left h6 hK0

end BTW

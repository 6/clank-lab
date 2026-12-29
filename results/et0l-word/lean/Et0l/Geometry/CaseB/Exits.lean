import Et0l.Geometry.CaseB.Chain

/-!
# Lemma G.1

From `TightCutsInput` and `BottleneckInput`. One cut with two infinite sides replaces the theorem of
Stallings. The two steps are found from the first cuts on the way from a vertex `o` to its images.
-/

namespace Et0l.CaseB

open Families Pointwise

variable {H : Type} [Group H] {m : ℕ} {σ : Fin m → H}

theorem IsSymmGen.map_equiv {G G' : Type} [Group G] [Group G'] (e : G ≃* G') {n : ℕ}
    {τ : Fin n → G} (h : IsSymmGen τ) : IsSymmGen fun c => e (τ c) := by
  refine ⟨fun a => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := h.symm a
    exact ⟨b, by rw [hb, map_inv]⟩
  · have h1 : Set.range (fun c => e (τ c)) = e.toMonoidHom '' Set.range τ := by
      rw [← Set.range_comp]; rfl
    rw [h1, ← MonoidHom.map_closure, h.gen, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
    exact e.surjective

/-- An infinite group that is not one-ended has a cut with two infinite sides, nested with its
translates. -/
theorem exists_split (hT : TightCutsInput) (hσ : IsSymmGen σ) [Infinite H] (h1 : ¬ OneEnded σ) :
    ∃ A : Set H, (bd σ A).Finite ∧ A.Infinite ∧ Aᶜ.Infinite ∧ ∀ g g' : H, Nested (g • A) (g' • A) := by
  have h2 : ¬ ∀ r, ∃ Δ, ∀ g h, Δ < wlen σ g → Δ < wlen σ h → Joined σ 1 r g h := fun h =>
    h1 ⟨inferInstance, h⟩
  push Not at h2
  obtain ⟨r, hr⟩ := h2
  have hsph : {u : H | wlen σ u = r + 1}.Finite :=
    (finite_wlen_le hσ (r + 1)).subset fun u hu => le_of_eq hu
  obtain ⟨F, a1, a2, a3, a4⟩ := exists_cuts hT hσ (𝒞 := comp σ r '' {u | wlen σ u = r + 1})
    (hsph.image _) (by rintro _ ⟨u, -, rfl⟩; exact comp_bd_finite hσ u)
  by_contra hcon
  have hside : ∀ A ∈ F, ∀ g : H, OneSide ⊤ (g • A) := by
    intro A hA g
    have : A.Finite ∨ Aᶜ.Finite := by
      by_contra h
      rw [not_or] at h
      exact hcon ⟨A, a2 A hA, h.1, h.2, a3 A hA A hA⟩
    rcases this with h | h
    · exact Or.inl ((h.smul_set (a := g)).subset fun j hj => hj.2)
    · refine Or.inr ((h.smul_set (a := g)).subset fun j hj => ?_)
      rw [Set.smul_set_compl]; exact hj.2
  have : Infinite (⊤ : Subgroup H) := Subgroup.topEquiv.toEquiv.infinite_iff.2 ‹_›
  obtain ⟨Δ, -, hΔ⟩ := seesOne_of_oneSide hσ (K := ⊤)
    (IsSymmGen.map_equiv Subgroup.topEquiv.symm hσ) (r := r)
    fun u hu x => OneSide.of_boolGen hside (a4 _ ⟨u, hu, rfl⟩) x
  obtain ⟨g, h, h3, h4, h5⟩ := hr Δ
  have := hΔ 1 1 g trivial h trivial (by simpa using h3) (by simpa using h4)
  exact h5 (by simpa using this)

/-! ## Directions at a vertex -/

variable {E o o' o'' : Set (Set H)} {D : ℕ}

/-- `M` is the first cut on the way from the vertex `o` to the vertex `o'`. -/
structure Dir (E o : Set (Set H)) (M : Set H) (o' : Set (Set H)) : Prop where
  mem : M ∈ E
  out : M ∉ o
  inn : M ∈ o'
  max : ∀ B ∈ E, B ∉ o → B ∈ o' → B ⊆ M

theorem exists_dir (hE : Fam σ E D) (ho : Ori E o) (ho' : Ori E o') (hne : o ≠ o') :
    ∃ M, Dir E o M o' := by
  have hfin : {B | B ∈ E ∧ B ∉ o ∧ B ∈ o'}.Finite := by
    refine ((ho.fin 1).union ((ho'.fin 1).image compl)).subset ?_
    rintro B ⟨h1, h2, h3⟩
    by_cases h : (1 : H) ∈ B
    · exact Or.inl ⟨h1, h, h2⟩
    · exact Or.inr ⟨Bᶜ, ⟨hE.compl B h1, h, fun h4 => (ho'.xor B h1).1 h4 h3⟩, compl_compl B⟩
  have hn : {B | B ∈ E ∧ B ∉ o ∧ B ∈ o'}.Nonempty := by
    by_contra h
    have sub : o' ⊆ o := fun B hB => by_contra fun h2 => h ⟨B, ho'.sub hB, h2, hB⟩
    refine hne (Set.Subset.antisymm (fun B hB => by_contra fun h2 => ?_) sub)
    exact (ho.xor B (ho.sub hB)).1 (sub ((ho'.xor B (ho.sub hB)).2 h2)) hB
  obtain ⟨M, h1, h2⟩ := exists_max_cut hE ho hfin hn (fun B hB => ⟨hB.1, hB.2.1⟩)
    fun B hB C hC => ho'.meet B hB.2.2 C hC.2.2
  exact ⟨M, h1.1, h1.2.1, h1.2.2, fun B a b c => h2 B ⟨a, b, c⟩⟩

theorem Dir.smul (hE : Fam σ E D) {M : Set H} (h : Dir E o M o') (g : H) :
    Dir E (g • o) (g • M) (g • o') := by
  refine ⟨hE.smul _ _ h.mem, fun h1 => h.out (smul_mem_smul.1 h1), smul_mem_smul.2 h.inn,
    fun B h1 h2 h3 => ?_⟩
  have := h.max (g⁻¹ • B) (hE.smul _ _ h1) (fun h4 => h2 (mem_smul_ori.2 h4)) (mem_smul_ori.1 h3)
  rwa [Set.subset_smul_set_iff]

/-- Different directions are disjoint. -/
theorem Dir.disjoint (hE : Fam σ E D) (ho : Ori E o) (ho' : Ori E o') (ho'' : Ori E o'')
    {M M' : Set H} (h : Dir E o M o') (h' : Dir E o M' o'') (hne : M ≠ M') : M ∩ M' = ∅ := by
  by_contra hcon
  obtain ⟨x, h1, h2⟩ := Set.nonempty_iff_ne_empty.2 hcon
  rcases comparable hE ho h.mem h'.mem h.out h'.out h1 h2 with h3 | h3
  · exact hne (h3.antisymm (h.max _ h'.mem h'.out (ho'.up h.inn h'.mem h3)))
  · exact hne ((h'.max _ h.mem h.out (ho''.up h'.inn h.mem h3)).antisymm h3)

theorem Dir.bd_nonempty (hσ : IsSymmGen σ) (ho : Ori E o) (ho' : Ori E o') {M : Set H}
    (h : Dir E o M o') : (bd σ M).Nonempty := by
  obtain ⟨x, hx, -⟩ := ho'.meet _ h.inn _ h.inn
  have h1 := (ho.xor M h.mem).2 h.out
  obtain ⟨y, hy, -⟩ := ho.meet _ h1 _ h1
  exact CaseB.bd_nonempty hσ hx hy

theorem transport_finite (hσ : IsSymmGen σ) (hE : Fam σ E D) {P R : Set H} (hR : R ∈ E)
    (hP : (bd σ P).Nonempty) : {j : H | j • P = R}.Finite := by
  obtain ⟨s, hs⟩ := hP
  refine ((hE.bd_finite hσ hR).image fun x => x * s⁻¹).subset ?_
  rintro j rfl
  exact ⟨j * s, mem_bd_smul.2 (by simpa using hs), by group⟩

/-- The two steps and their directions. -/
structure Steps (E o : Set (Set H)) (t : Fin 2 → H) (P Q : Fin 2 → Set H) : Prop where
  fwd : ∀ a, Dir E o (P a) (t a • o)
  bwd : ∀ a, Dir E o (Q a) ((t a)⁻¹ • o)
  pp : ∀ a b, a ≠ b → P a ∩ P b = ∅
  pq : ∀ a b, P a ∩ Q b = ∅

theorem exists_steps (hσ : IsSymmGen σ) (hE : Fam σ E D) (ho : Ori E o) [Infinite (Stab o)]
    {g : H} (hg : g ∉ Stab o) : ∃ t P Q, Steps E o t P Q := by
  have hJ : (Stab o : Set H).Infinite := Set.infinite_coe_iff.1 ‹_›
  have hg' : g⁻¹ ∉ Stab o := fun h => hg (by simpa using (Stab o).inv_mem h)
  obtain ⟨P, hP⟩ := exists_dir hE ho (ho.smul hE g) fun h => hg h.symm
  obtain ⟨Q, hQ⟩ := exists_dir hE ho (ho.smul hE g⁻¹) fun h => hg' h.symm
  have avoid : ∀ M, (bd σ M).Nonempty → ∀ T : Set (Set H), T.Finite → T ⊆ E →
      ∃ j ∈ Stab o, j • M ∉ T := by
    intro M hM T hT hTE
    by_contra hcon
    push Not at hcon
    exact hJ ((hT.biUnion fun R hR => transport_finite hσ hE (hTE hR) hM).subset fun j hj =>
      Set.mem_biUnion (hcon j hj) rfl)
  have bP := hP.bd_nonempty hσ ho (ho.smul hE g)
  have bQ := hQ.bd_nonempty hσ ho (ho.smul hE g⁻¹)
  -- translates of the two directions
  have dP : ∀ j ∈ Stab o, Dir E o (j • P) ((j * g) • o) := fun j hj => by
    have := hP.smul hE j
    rwa [MulAction.mem_stabilizer_iff.1 hj, ← mul_smul] at this
  have dQ : ∀ j ∈ Stab o, Dir E o (j • Q) ((j * g⁻¹) • o) := fun j hj => by
    have := hQ.smul hE j
    rwa [MulAction.mem_stabilizer_iff.1 hj, ← mul_smul] at this
  obtain ⟨i₀, hi₀, a₀⟩ := avoid Q bQ {P} (Set.finite_singleton _) (by simpa using hP.mem)
  obtain ⟨j₁, hj₁, a₁⟩ := avoid P bP {P, i₀ • Q} (Set.toFinite _) (by
    rintro _ (rfl | rfl); exacts [hP.mem, hE.smul _ _ hQ.mem])
  obtain ⟨i₁, hi₁, a₂⟩ := avoid Q bQ {P, j₁ • P} (Set.toFinite _) (by
    rintro _ (rfl | rfl); exacts [hP.mem, hE.smul _ _ hP.mem])
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at a₀ a₁ a₂
  have ho1 : ∀ x : H, Ori E (x • o) := fun x => ho.smul hE x
  have d0 : Dir E o P ((1 * g) • o) := by simpa using hP
  have e : ∀ i ∈ Stab o, ∀ x : H, (x * i⁻¹) • o = x • o := fun i hi x => by
    rw [mul_smul, MulAction.mem_stabilizer_iff.1 ((Stab o).inv_mem hi)]
  have e' : ∀ i j : H, j ∈ Stab o → (j * g * i⁻¹)⁻¹ • o = (i * g⁻¹) • o := fun i j hj => by
    rw [show (j * g * i⁻¹)⁻¹ = i * g⁻¹ * j⁻¹ by group, e j hj]
  refine ⟨![1 * g * i₀⁻¹, j₁ * g * i₁⁻¹], ![P, j₁ • P], ![i₀ • Q, i₁ • Q], ?_, ?_, ?_, ?_⟩
  · intro a; fin_cases a
    · change Dir E o P ((1 * g * i₀⁻¹) • o); rw [e i₀ hi₀]; exact d0
    · change Dir E o (j₁ • P) ((j₁ * g * i₁⁻¹) • o); rw [e i₁ hi₁]; exact dP j₁ hj₁
  · intro a; fin_cases a
    · change Dir E o (i₀ • Q) ((1 * g * i₀⁻¹)⁻¹ • o)
      rw [e' i₀ 1 (one_mem _)]; exact dQ i₀ hi₀
    · change Dir E o (i₁ • Q) ((j₁ * g * i₁⁻¹)⁻¹ • o)
      rw [e' i₁ j₁ hj₁]; exact dQ i₁ hi₁
  · have h := (dP j₁ hj₁).disjoint hE ho (ho1 _) (ho1 _) d0 a₁.1
    intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · change P ∩ j₁ • P = ∅; rw [Set.inter_comm]; exact h
    · exact h
    · exact absurd rfl hab
  · intro a b
    fin_cases a <;> fin_cases b
    · exact d0.disjoint hE ho (ho1 _) (ho1 _) (dQ i₀ hi₀) (Ne.symm a₀)
    · exact d0.disjoint hE ho (ho1 _) (ho1 _) (dQ i₁ hi₁) (Ne.symm a₂.1)
    · exact (dP j₁ hj₁).disjoint hE ho (ho1 _) (ho1 _) (dQ i₀ hi₀) a₁.2
    · exact (dP j₁ hj₁).disjoint hE ho (ho1 _) (ho1 _) (dQ i₁ hi₁) (Ne.symm a₂.2)

/-! ## Positive words -/

variable {t : Fin 2 → H} {P Q : Fin 2 → Set H}

theorem pos_cons {G : Type} [Group G] (t : Fin 2 → G) (x : Fin 2) (l : List (Fin 2)) :
    pos t (x :: l) = t x * pos t l := by simp [pos]

theorem Steps.nonempty (hE : Fam σ E D) (ho : Ori E o) (h : Steps E o t P Q) (a : Fin 2) :
    (P a).Nonempty := by
  obtain ⟨x, hx, -⟩ := (ho.smul hE (t a)).meet _ (h.fwd a).inn _ (h.fwd a).inn
  exact ⟨x, hx⟩

/-- No backtracking: a step moves each direction strictly into its own direction. -/
theorem Steps.push (hE : Fam σ E D) (ho : Ori E o) (h : Steps E o t P Q) (x y : Fin 2) :
    t x • P y ⊆ P x ∧ t x • P y ≠ P x := by
  have h1 : (t x)⁻¹ • P x ∈ o := mem_smul_ori.1 (h.fwd x).inn
  have h2 : (t x)⁻¹ • P x ∈ E := ho.sub h1
  have h3 : ((t x)⁻¹ • P x)ᶜ ⊆ Q x := by
    refine (h.bwd x).max _ (hE.compl _ h2) (fun h4 => (ho.xor _ h2).1 h4 h1) ?_
    exact ((ho.smul hE (t x)⁻¹).xor _ h2).2 fun h4 => (h.fwd x).out (smul_mem_smul.1 h4)
  have h4 : ∀ y, P y ⊆ (t x)⁻¹ • P x := by
    intro y z hz
    by_contra h5
    exact absurd (show z ∈ P y ∩ Q x from ⟨hz, h3 h5⟩) (by simp [h.pq])
  refine ⟨Set.smul_set_subset_iff_subset_inv_smul_set.2 (h4 y), fun h5 => ?_⟩
  have h6 : P y = (t x)⁻¹ • P x := by rw [← h5, inv_smul_smul]
  obtain ⟨y', hy'⟩ : ∃ y' : Fin 2, y' ≠ y := exists_ne y
  obtain ⟨z, hz⟩ := h.nonempty hE ho y'
  have h7 := h4 y' hz
  rw [← h6] at h7
  exact absurd (show z ∈ P y' ∩ P y from ⟨hz, h7⟩) (by simp [h.pp y' y hy'])

theorem Steps.head (hE : Fam σ E D) (ho : Ori E o) (h : Steps E o t P Q) (l : List (Fin 2)) :
    ∀ x, P x ∈ pos t (x :: l) • o := by
  induction l with
  | nil => intro x; simpa [pos] using (h.fwd x).inn
  | cons y l ih =>
    intro x
    rw [pos_cons, mul_smul]
    refine (((ho.smul hE _).smul hE _).up (smul_mem_smul.2 (ih y)) (h.fwd x).mem (h.push hE ho x y).1)

/-- A positive word passes at least as many cuts as it has letters. -/
theorem Steps.cuts (hE : Fam σ E D) (ho : Ori E o) (h : Steps E o t P Q) (l : List (Fin 2)) :
    ∃ S : Finset (Set H), S.card = l.length ∧ ∀ B ∈ S, B ∈ E ∧ B ∈ pos t l • o ∧
      ∃ x l', l = x :: l' ∧ B ⊆ P x := by
  classical
  induction l with
  | nil => exact ⟨∅, rfl, by simp⟩
  | cons x l ih =>
    obtain ⟨S, h1, h2⟩ := ih
    refine ⟨insert (P x) (S.image fun B => t x • B), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (MulAction.injective _), h1,
        List.length_cons]
      intro h3
      obtain ⟨B, h4, h5⟩ := Finset.mem_image.1 h3
      obtain ⟨-, -, y, l', -, h6⟩ := h2 B h4
      have h7 := h.push hE ho x y
      refine h7.2 (h7.1.antisymm ?_)
      rw [← h5]; exact Set.smul_set_mono h6
    · intro B hB
      rcases Finset.mem_insert.1 hB with rfl | hB
      · exact ⟨(h.fwd x).mem, h.head hE ho l x, x, l, rfl, subset_rfl⟩
      · obtain ⟨B, h4, rfl⟩ := Finset.mem_image.1 hB
        obtain ⟨h5, h6, y, l', -, h7⟩ := h2 B h4
        refine ⟨hE.smul _ _ h5, ?_, x, l, rfl, (Set.smul_set_mono h7).trans (h.push hE ho x y).1⟩
        rw [pos_cons, mul_smul]; exact smul_mem_smul.2 h6

/-- Different positive words of one length have different values. -/
theorem Steps.inj (hE : Fam σ E D) (ho : Ori E o) (h : Steps E o t P Q) :
    ∀ l l' : List (Fin 2), l.length = l'.length → pos t l = pos t l' → l = l' := by
  intro l
  induction l with
  | nil => intro l' h1 _; exact (List.length_eq_zero_iff.1 h1.symm).symm
  | cons x l ih =>
    rintro (_ | ⟨y, l'⟩) h1 h2
    · simp at h1
    · by_cases hxy : x = y
      · subst hxy
        rw [pos_cons, pos_cons] at h2
        rw [ih l' (by simpa using h1) (mul_left_cancel h2)]
      · have h3 := h.head hE ho l x
        rw [h2] at h3
        have h4 := (ho.smul hE _).meet _ h3 _ (h.head hE ho l' y)
        rw [h.pp x y hxy] at h4
        exact absurd h4 Set.not_nonempty_empty

/-! ## Counting cuts -/

theorem sep_count (hσ : IsSymmGen σ) (hE : Fam σ E D) :
    ∃ c, ∀ u v : H, {B ∈ E | u ∈ B ∧ v ∉ B}.ncard ≤ c * dd σ u v := by
  obtain ⟨c, hc⟩ := finite_bound (Set.finite_univ (α := Fin m))
    (fun a n => {B ∈ E | 1 ∈ B ∧ 1 * σ a ∉ B}.ncard ≤ n) (fun _ _ _ h1 h2 => h2.trans h1)
    fun a _ => ⟨_, le_rfl⟩
  have step : ∀ (h : H) a, {B ∈ E | h ∈ B ∧ h * σ a ∉ B}.ncard ≤ c := by
    intro h a
    refine le_trans ?_ (hc a trivial)
    refine le_trans (Set.ncard_le_ncard (t := (fun B => h • B) '' {B ∈ E | 1 ∈ B ∧ 1 * σ a ∉ B})
      ?_ ((hE.fin 1 a).image _)) (Set.ncard_image_le (hE.fin 1 a))
    rintro B ⟨h1, h2, h3⟩
    refine ⟨h⁻¹ • B, ⟨hE.smul _ _ h1, ?_, fun h4 => h3 ?_⟩, smul_inv_smul _ _⟩
    · rw [mem_smul_cut]; simpa using h2
    · rw [mem_smul_cut] at h4; simpa using h4
  refine ⟨c, fun u v => ?_⟩
  obtain ⟨w, h1, h2⟩ := wlen_spec hσ (u⁻¹ * v)
  obtain rfl : u * eval σ w = v := by rw [h2]; group
  rw [show dd σ u (u * eval σ w) = w.length from h1.symm]
  clear h1 h2
  induction w generalizing u with
  | nil =>
    have : {B ∈ E | u ∈ B ∧ u * eval σ [] ∉ B} = ∅ := by
      ext B; simp [eval]
    simp [this]
  | cons a w ih =>
    have h1 := ih (u * σ a)
    have h2 := step u a
    have h3 : {B ∈ E | u ∈ B ∧ u * eval σ (a :: w) ∉ B} ⊆ {B ∈ E | u ∈ B ∧ u * σ a ∉ B} ∪
        {B ∈ E | u * σ a ∈ B ∧ u * σ a * eval σ w ∉ B} := by
      rintro B ⟨h1, h2, h3⟩
      rw [eval_cons, ← mul_assoc] at h3
      by_cases h4 : u * σ a ∈ B
      · exact Or.inr ⟨h1, h4, h3⟩
      · exact Or.inl ⟨h1, h2, h4⟩
    have h4 := (Set.ncard_le_ncard h3 ((hE.fin u a).union (sep_finite hσ hE _ _))).trans
      (Set.ncard_union_le _ _)
    rw [List.length_cons, mul_add]
    omega

/-- The number of cuts between two translates of a vertex is at most linear in the distance. -/
theorem vertex_count (hσ : IsSymmGen σ) (hE : Fam σ E D) (ho : o ∈ Near σ E) :
    ∃ c, ∀ (u v : H) (S : Finset (Set H)), (∀ B ∈ S, B ∈ E ∧ B ∉ u • o ∧ B ∈ v • o) →
      S.card ≤ c * (dd σ u v + 2) := by
  obtain ⟨c, hc⟩ := sep_count hσ hE
  obtain ⟨q, hq, hz⟩ : ∃ q : H, wlen σ q ≤ 1 ∧ ∀ A ∈ E, 1 ∈ A → q ∈ A → A ∈ o := by
    rcases ho.2 with h | ⟨a, h⟩
    · exact ⟨1, by simp [wlen_one], fun A h1 h2 _ => h A h1 h2⟩
    · refine ⟨σ a, by simpa [eval] using wlen_le_of_eval (φ := σ) [a], fun A h1 h2 h3 => ?_⟩
      exact h A h1 h2 (by simpa using h3)
  have hz' : ∀ u : H, ∀ A ∈ E, u ∈ A → u * q ∈ A → A ∈ u • o := by
    intro u A hA h1 h2
    refine mem_smul_ori.2 (hz _ (hE.smul _ _ hA) ?_ ?_) <;> rw [mem_smul_cut]
    · simpa using h1
    · simpa using h2
  have hd : ∀ u : H, dd σ u (u * q) ≤ 1 := fun u => by unfold dd; simpa using hq
  refine ⟨4 * c, fun u v S hS => ?_⟩
  let X := fun u v : H => {B ∈ E | u ∈ B ∧ v ∉ B}
  have hX : ∀ u v, (X u v).Finite := sep_finite hσ hE
  have sub : (S : Set (Set H)) ⊆ (X v u ∪ X v (u * q)) ∪ (X (v * q) u ∪ X (v * q) (u * q)) := by
    intro B hB
    obtain ⟨h1, h2, h3⟩ := hS B hB
    have h4 : u ∉ B ∨ u * q ∉ B := by
      by_contra h; push Not at h; exact h2 (hz' u B h1 h.1 h.2)
    have h5 : v ∈ B ∨ v * q ∈ B := by
      by_contra h
      push Not at h
      exact ((ho.1.smul hE v).xor B h1).1 (hz' v _ (hE.compl B h1) h.1 h.2) h3
    rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5
    exacts [Or.inl (Or.inl ⟨h1, h5, h4⟩), Or.inr (Or.inl ⟨h1, h5, h4⟩),
      Or.inl (Or.inr ⟨h1, h5, h4⟩), Or.inr (Or.inr ⟨h1, h5, h4⟩)]
  have h1 := Set.ncard_le_ncard sub
    (((hX _ _).union (hX _ _)).union ((hX _ _).union (hX _ _)))
  rw [Set.ncard_coe_finset] at h1
  have h2 := Set.ncard_union_le (X v u ∪ X v (u * q)) (X (v * q) u ∪ X (v * q) (u * q))
  have h3 := Set.ncard_union_le (X v u) (X v (u * q))
  have h4 := Set.ncard_union_le (X (v * q) u) (X (v * q) (u * q))
  have b : ∀ x y : H, dd σ x y ≤ dd σ u v + 2 → (X x y).ncard ≤ c * (dd σ u v + 2) := fun x y h =>
    (hc x y).trans (Nat.mul_le_mul_left c h)
  have t0 := dd_comm hσ u v
  have t1 := hd u
  have t2 := hd v
  have t3 := dd_comm hσ v (v * q)
  have t4 := dd_tri hσ v u (u * q)
  have t5 := dd_tri hσ (v * q) v u
  have t6 := dd_tri hσ (v * q) u (u * q)
  have b1 := b v u (by omega)
  have b2 := b v (u * q) (by omega)
  have b3 := b (v * q) u (by omega)
  have b4 := b (v * q) (u * q) (by omega)
  rw [mul_assoc]
  omega

/-- The length of a word is bounded by the distance to an element that lies elsewhere. -/
theorem Steps.length_le (hE : Fam σ E D) (ho : o ∈ Near σ E) (h : Steps E o t P Q) {c : ℕ}
    (hc : ∀ (u v : H) (S : Finset (Set H)), (∀ B ∈ S, B ∈ E ∧ B ∉ u • o ∧ B ∈ v • o) →
      S.card ≤ c * (dd σ u v + 2)) {y y' : H} (hy : y ∈ Stab o) (hy' : y' ∈ Stab o)
    (l l' : List (Fin 2)) (hne : ∀ x l₀ z l₀', l = x :: l₀ → l' = z :: l₀' → y • P x ≠ y' • P z) :
    l.length ≤ c * (dd σ (y' * pos t l') (y * pos t l) + 2) := by
  classical
  obtain ⟨S, h1, h2⟩ := h.cuts hE ho.1 l
  rw [← h1, ← Finset.card_image_of_injective S (MulAction.injective y)]
  refine hc _ _ _ fun B hB => ?_
  obtain ⟨B, h3, rfl⟩ := Finset.mem_image.1 hB
  obtain ⟨h4, h5, x, l₀, h6, h7⟩ := h2 B h3
  refine ⟨hE.smul _ _ h4, fun h8 => ?_, by rw [mul_smul]; exact smul_mem_smul.2 h5⟩
  have dx : Dir E o (y • P x) (y • t x • o) := by
    have := (h.fwd x).smul hE y
    rwa [MulAction.mem_stabilizer_iff.1 hy] at this
  cases l' with
  | nil =>
    rw [show pos t [] = 1 from rfl, mul_one, MulAction.mem_stabilizer_iff.1 hy'] at h8
    exact dx.out (ho.1.up h8 dx.mem (Set.smul_set_mono h7))
  | cons z l₀' =>
    have dz : Dir E o (y' • P z) (y' • t z • o) := by
      have := (h.fwd z).smul hE y'
      rwa [MulAction.mem_stabilizer_iff.1 hy'] at this
    have h9 : y' • P z ∈ (y' * pos t (z :: l₀')) • o := by
      rw [mul_smul]; exact smul_mem_smul.2 (h.head hE ho.1 l₀' z)
    obtain ⟨w, h10, h11⟩ := (ho.1.smul hE _).meet _ h8 _ h9
    have h12 := dx.disjoint hE ho.1 ((ho.1.smul hE _).smul hE _) ((ho.1.smul hE _).smul hE _) dz
      (hne x l₀ z l₀' h6 rfl)
    exact absurd (show w ∈ y • P x ∩ y' • P z from ⟨Set.smul_set_mono h7 h10, h11⟩) (by simp [h12])

/-- Lemma G.1(iii) inside `H`. -/
theorem Steps.apart (hσ : IsSymmGen σ) (hE : Fam σ E D) (ho : o ∈ Near σ E)
    (h : Steps E o t P Q) (ρ : ℕ) : ∃ γ, ∀ y ∈ Stab o, ∀ y' ∈ Stab o, ∀ l l',
      dd σ (y * pos t l) (y' * pos t l') ≤ ρ → dd σ y y' ≤ γ := by
  obtain ⟨c, hc⟩ := vertex_count hσ hE ho
  obtain ⟨T, hT⟩ := finite_bound (Set.finite_univ (α := Fin 2)) (fun a n => wlen σ (t a) ≤ n)
    (fun _ _ _ h1 h2 => h2.trans h1) fun a _ => ⟨_, le_rfl⟩
  have hpos : ∀ l, wlen σ (pos t l) ≤ T * l.length := by
    intro l
    induction l with
    | nil => simp [pos, wlen_one]
    | cons x l ih =>
      rw [pos_cons, List.length_cons, mul_add]
      have h1 := wlen_mul hσ (t x) (pos t l)
      have h2 := hT x trivial
      omega
  obtain ⟨γ, hγ⟩ := finite_bound (Set.finite_univ (α := Fin 2 × Fin 2))
    (fun p n => ∀ j : H, j • P p.2 = P p.1 → wlen σ j ≤ n)
    (fun _ _ _ h1 h2 j hj => (h2 j hj).trans h1) (by
      rintro ⟨x, z⟩ -
      obtain ⟨n, hn⟩ := finite_bound (transport_finite hσ hE (h.fwd x).mem
        ((h.fwd z).bd_nonempty hσ ho.1 (ho.1.smul hE _))) (fun j n => wlen σ j ≤ n)
        (fun _ _ _ h1 h2 => h2.trans h1) fun _ _ => ⟨_, le_rfl⟩
      exact ⟨n, fun j hj => hn j hj⟩)
  refine ⟨γ + (2 * (T * (c * (ρ + 2))) + ρ), fun y hy y' hy' l l' hd => ?_⟩
  by_cases hne : ∃ x l₀ z l₀', l = x :: l₀ ∧ l' = z :: l₀' ∧ y • P x = y' • P z
  · obtain ⟨x, -, z, -, -, -, h1⟩ := hne
    have : dd σ y y' ≤ γ := hγ (x, z) trivial (y⁻¹ * y') (by
      change (y⁻¹ * y') • P z = P x
      rw [mul_smul, ← h1, inv_smul_smul])
    omega
  · push Not at hne
    have h1 := h.length_le hE ho hc hy hy' l l' hne
    have h2 := h.length_le hE ho hc hy' hy l' l fun x l₀ z l₀' a b e => hne z l₀' x l₀ b a e.symm
    rw [dd_comm hσ] at h1
    have h3 := h1.trans (Nat.mul_le_mul_left c (Nat.add_le_add_right hd 2))
    have h4 := h2.trans (Nat.mul_le_mul_left c (Nat.add_le_add_right hd 2))
    have h5 := (hpos l).trans (Nat.mul_le_mul_left T h3)
    have h6 := (hpos l').trans (Nat.mul_le_mul_left T h4)
    have h7 := dd_tri hσ y (y * pos t l) y'
    have h8 := dd_tri hσ (y * pos t l) (y' * pos t l') y'
    have h9 : dd σ y (y * pos t l) = wlen σ (pos t l) := by unfold dd; rw [inv_mul_cancel_left]
    have h10 : dd σ (y' * pos t l') y' = wlen σ (pos t l') := by
      rw [dd_comm hσ]; unfold dd; rw [inv_mul_cancel_left]
    omega

/-- **Lemma G.1**, from the theorems of Dicks and Dunwoody and of Araújo and
Silva. -/
theorem exitStatement (hT : TightCutsInput) (hB : BottleneckInput) : ExitStatement := by
  intro G _ k φ hφ hno H ⟨m, σ, hσ'⟩ hH
  obtain ⟨hσ, C, hC⟩ := id hσ'
  have := infinite_of_not_vf hH
  obtain ⟨A, a1, a2, a3, a4⟩ := exists_split hT hσ (hno H m σ hσ)
  obtain ⟨D, hE⟩ := exists_fam hσ hσ (MonoidHom.id H) (C := 1) (fun h => by simp)
    (F := {A}) (Set.finite_singleton _) (by rintro _ rfl; exact a1)
    (by rintro _ rfl _ rfl; exact a4)
  obtain ⟨o, ho, hV, n, τ, hτ, hu⟩ := exists_vertex hB hσ hE hH
  obtain ⟨h5, h6, h7⟩ := transfer hσ' (Stab o) hV hτ hu
  have := infinite_of_not_vf hV
  obtain ⟨g, hg⟩ : ∃ g, g ∉ Stab o := by
    by_contra hcon
    push Not at hcon
    have hA : A ∈ traces (MonoidHom.id H) {A} := ⟨A, rfl, 1, Or.inl (by ext; simp)⟩
    rcases stab_side' hσ hE ho hA with h | h
    · exact a2 (h.subset fun x hx => ⟨hcon x, hx⟩)
    · exact a3 (h.subset fun x hx => ⟨hcon x, hx⟩)
  obtain ⟨t, P, Q, hs⟩ := exists_steps hσ hE ho.1 hg
  obtain ⟨c, hc⟩ := vertex_count hσ hE ho
  have hpos : ∀ l, pos (fun a => (t a : G)) l = (pos t l : H) := by
    intro l
    induction l with
    | nil => simp [pos]
    | cons x l ih => rw [pos_cons, pos_cons, ih, Subgroup.coe_mul]
  refine ⟨_, fun a => t a, h5, h6, h7, fun a => (t a).2, ?_, ?_, ?_⟩
  · intro l l' h1 h2
    rw [hpos, hpos] at h2
    exact hs.inj hE ho.1 l l' h1 (Subtype.ext h2)
  · refine ⟨c * C + 2 * c, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ l
    have h1 := hs.length_le hE ho hc hy hy' l [] (by simp)
    have h2 := hC (y'⁻¹ * (y * pos t l))
    rw [hpos]
    simp only [show pos t [] = 1 from rfl, mul_one] at h1
    change wlen σ _ ≤ C * (wlen φ ((y' : G)⁻¹ * (y * (pos t l : H))) + 1) at h2
    change l.length ≤ _ * (wlen φ ((y' : G)⁻¹ * (y * (pos t l : H))) + 1)
    generalize wlen φ ((y' : G)⁻¹ * (y * (pos t l : H))) = W at *
    calc l.length ≤ c * (C * (W + 1) + 2) := h1.trans (Nat.mul_le_mul_left c (Nat.add_le_add_right h2 2))
      _ ≤ (c * C + 2 * c) * (W + 1) := by nlinarith [Nat.zero_le (c * W)]
  · intro ρ
    obtain ⟨γ, hγ⟩ := hs.apart hσ hE ho (C * (ρ + 1))
    obtain ⟨M, hM⟩ := finite_bound (finite_wlen_le hσ γ) (fun h n => wlen φ (h : G) ≤ n)
      (fun _ _ _ h1 h2 => h2.trans h1) fun _ _ => ⟨_, le_rfl⟩
    refine ⟨M + 1, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ h1 l l'
    rw [hpos, hpos]
    by_contra h2
    have h3 := hC ((y * pos t l)⁻¹ * (y' * pos t l'))
    change wlen σ _ ≤ C * (wlen φ (((y : G) * (pos t l : H))⁻¹ * (y' * (pos t l' : H))) + 1) at h3
    have h4 := hγ y hy y' hy' l l' (h3.trans (Nat.mul_le_mul_left C (Nat.succ_le_succ (not_lt.1 h2))))
    have h5 : wlen φ ((y : G)⁻¹ * y') ≤ M := hM (y⁻¹ * y') h4
    change M + 1 ≤ wlen φ ((y : G)⁻¹ * y') at h1
    omega

/-- info: 'Et0l.CaseB.exitStatement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms exitStatement

end Et0l.CaseB

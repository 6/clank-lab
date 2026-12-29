import Et0l.Geometry.CaseB.Vertex
import Et0l.Geometry.CaseB.TightCuts

/-!
# Proposition F.5

From `TightCutsInput` and `BottleneckInput`. The subgroup `H'` is the stabilizer of a vertex for the
cuts that generate the components of the complement of `B(1, r)`.
-/

namespace Et0l.CaseB

open Families Pointwise

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G}

/-! ## Components of the complement of a ball -/

theorem Joined.symm (hφ : IsSymmGen φ) {x : G} {r : ℕ} {u v : G} (h : Joined φ x r u v) :
    Joined φ x r v u := by
  induction h with
  | refl => exact .refl
  | tail _ h ih =>
    obtain ⟨h1, h2, a, rfl⟩ := h
    obtain ⟨b, hb⟩ := hφ.symm a
    exact .head ⟨h2, h1, b, by rw [hb]; group⟩ ih

theorem Joined.smul {x : G} {r : ℕ} {u v : G} (h : Joined φ x r u v) (g : G) :
    Joined φ (g * x) r (g * u) (g * v) := by
  induction h with
  | refl => exact .refl
  | @tail u v _ h ih =>
    obtain ⟨h1, h2, a, rfl⟩ := h
    exact .tail ih ⟨by rwa [show (g * x)⁻¹ * (g * u) = x⁻¹ * u by group],
    by rwa [show (g * x)⁻¹ * (g * (u * φ a)) = x⁻¹ * (u * φ a) by group], a, by rw [mul_assoc]⟩

/-- A walk outside the ball joins its ends. -/
theorem joined_walk {x : G} {r : ℕ} (u : G) (w : List (Fin k))
    (h : ∀ s ≤ w.length, r < wlen φ (x⁻¹ * (u * eval φ (w.take s)))) :
    Joined φ x r u (u * eval φ w) := by
  have : ∀ s ≤ w.length, Joined φ x r u (u * eval φ (w.take s)) := by
    intro s hs
    induction s with
    | zero => simp only [List.take_zero, eval, List.map_nil, List.prod_nil, mul_one]; exact .refl
    | succ s ih =>
      refine .tail (ih (by omega)) ⟨h s (by omega), h _ hs, w[s], take_succ_eval _ _ hs⟩
  simpa using this _ le_rfl

/-- The component of `u` in the complement of `B(1, r)`. -/
def comp (φ : Fin k → G) (r : ℕ) (u : G) : Set G := {v | Joined φ 1 r u v}

theorem exists_sphere (hφ : IsSymmGen φ) {r : ℕ} {u : G} (hu : r < wlen φ u) :
    ∃ u', wlen φ u' = r + 1 ∧ u ∈ comp φ r u' := by
  obtain ⟨w, h1, h2⟩ := wlen_spec hφ u
  have hg : Geod φ w := by unfold Geod; rw [h2]; exact h1
  have len : ∀ s ≤ w.length, wlen φ (eval φ (w.take s)) = s := by
    intro s hs
    have h3 := dd_take (σ := φ) 1 w (Nat.zero_le s)
    have h4 := hg.dd_take hφ 1 (Nat.zero_le s) hs
    simp only [dd_mul_left] at h3 h4
    simp only [dd, List.take_zero, eval, List.map_nil, List.prod_nil, inv_one, one_mul] at h3 h4
    unfold eval; omega
  refine ⟨eval φ (w.take (r + 1)), len _ (by omega), ?_⟩
  have e : ∀ s, eval φ (w.take (r + 1)) * eval φ ((w.drop (r + 1)).take s) =
      eval φ (w.take (r + 1 + s)) := by
    intro s; rw [← eval_append]; conv_rhs => rw [List.take_add]
  have h5 := joined_walk (φ := φ) (x := 1) (r := r) (eval φ (w.take (r + 1))) (w.drop (r + 1)) (by
    intro s hs
    simp only [List.length_drop] at hs
    rw [e, inv_one, one_mul, len _ (by omega)]; omega)
  rwa [← eval_append, List.take_append_drop, h2] at h5

theorem comp_bd_finite (hφ : IsSymmGen φ) {r : ℕ} (u : G) : (bd φ (comp φ r u)).Finite := by
  refine (finite_wlen_le hφ (r + 1)).subset ?_
  rintro h ⟨a, ha⟩
  by_contra hcon
  simp only [Set.mem_ofPred_eq, not_le] at hcon
  have h1 : wlen φ h ≤ wlen φ (h * φ a) + 1 := by
    have h2 := dd_tri hφ 1 (h * φ a) h
    have h3 := dd_step (σ := φ) h a
    rw [dd_comm hφ] at h3
    simp only [dd, inv_one, one_mul] at h2 h3
    omega
  have st : Joined φ 1 r h (h * φ a) :=
    .single ⟨by rw [inv_one, one_mul]; omega, by rw [inv_one, one_mul]; omega, a, rfl⟩
  exact ha ⟨fun h3 => Relation.ReflTransGen.trans h3 st,
    fun h3 => Relation.ReflTransGen.trans h3 (Joined.symm hφ st)⟩

/-- The components are Boolean combinations of finitely many members of one nested family. -/
theorem exists_cuts (hT : TightCutsInput) (hφ : IsSymmGen φ) {𝒞 : Set (Set G)} (h𝒞 : 𝒞.Finite)
    (hbd : ∀ C ∈ 𝒞, (bd φ C).Finite) :
    ∃ F : Set (Set G), F.Finite ∧ (∀ A ∈ F, (bd φ A).Finite) ∧
      (∀ A ∈ F, ∀ B ∈ F, ∀ g g' : G, Nested (g • A) (g' • B)) ∧ ∀ C ∈ 𝒞, BoolGen F C := by
  obtain ⟨n, hn⟩ := finite_bound h𝒞 (fun C n => (Cuts.cob (cay hφ) C).encard < n)
    (fun _ _ _ h1 h2 => h2.trans_le (by exact_mod_cast h1)) (by
      intro C hC
      have := cob_finite_of_bd hφ (hbd C hC)
      refine ⟨(Cuts.cob (cay hφ) C).ncard + 1, ?_⟩
      rw [← this.cast_ncard_eq]
      exact_mod_cast Nat.lt_succ_self _)
  obtain ⟨E, h1, h2, h3, h4⟩ := tightCuts hT G G (cay hφ) (cay_connected hφ) (cay_smul hφ) n
  have : ∀ C : Set G, ∃ F ⊆ E, F.Finite ∧ (C ∈ 𝒞 → BoolGen F C) := by
    intro C
    by_cases hC : C ∈ 𝒞
    · obtain ⟨F, a, b, c⟩ := (h4 C (hn C hC)).finite
      exact ⟨F, a, b, fun _ => c⟩
    · exact ⟨∅, Set.empty_subset _, Set.finite_empty, fun h => absurd h hC⟩
  choose F a b c using this
  have sub : (⋃ C ∈ 𝒞, F C) ⊆ E := Set.iUnion₂_subset fun C _ => a C
  refine ⟨⋃ C ∈ 𝒞, F C, h𝒞.biUnion fun C _ => b C, fun A hA => ?_, fun A hA B hB g g' => ?_,
    fun C hC => (c C hC).mono (Set.subset_biUnion_of_mem hC)⟩
  · exact bd_finite_of_cob hφ (h2 A (sub hA)).fin
  · exact h3 _ (h1 g A (sub hA)) _ (h1 g' B (sub hB))

/-! ## Uniform bounds -/

/-- `K` is almost contained in `S` or in its complement. -/
def OneSide (K : Subgroup G) (S : Set G) : Prop :=
  {j | j ∈ K ∧ j ∈ S}.Finite ∨ {j | j ∈ K ∧ j ∉ S}.Finite

theorem OneSide.of_boolGen {K : Subgroup G} {F : Set (Set G)}
    (h : ∀ A ∈ F, ∀ g : G, OneSide K (g • A)) {C : Set G} (hC : BoolGen F C) (g : G) :
    OneSide K (g • C) := by
  induction hC with
  | mem h1 => exact h _ h1 g
  | empty => exact Or.inl (Set.finite_empty.subset (by rintro j ⟨-, h⟩; simp at h))
  | compl _ ih =>
    rw [Set.smul_set_compl]
    rcases ih with h | h
    · exact Or.inr (h.subset fun j hj => ⟨hj.1, not_not.1 hj.2⟩)
    · exact Or.inl (h.subset fun j hj => ⟨hj.1, hj.2⟩)
  | @inter A B _ _ ih ih' =>
    rw [Set.smul_set_inter]
    rcases ih with h | h
    · exact Or.inl (h.subset fun j hj => ⟨hj.1, hj.2.1⟩)
    · rcases ih' with h' | h'
      · exact Or.inl (h'.subset fun j hj => ⟨hj.1, hj.2.2⟩)
      · refine Or.inr ((h.union h').subset fun j hj => ?_)
        by_cases h1 : j ∈ g • A
        · exact Or.inr ⟨hj.1, fun h2 => hj.2 ⟨h1, h2⟩⟩
        · exact Or.inl ⟨hj.1, h1⟩

theorem seesOne_of_oneSide (hφ : IsSymmGen φ) {K : Subgroup G} [Infinite K] {n : ℕ}
    {θ : Fin n → K} (hθ : IsSymmGen θ) {r : ℕ}
    (h : ∀ u, wlen φ u = r + 1 → ∀ x : G, OneSide K (x • comp φ r u)) :
    ∃ Δ ≥ r, SeesOne φ K r Δ := by
  have hK : (K : Set G).Infinite := Set.infinite_coe_iff.1 ‹_›
  let P : G → ℕ → Prop := fun x Δ => ∀ h ∈ K, ∀ h' ∈ K, Δ < wlen φ (x⁻¹ * h) →
    Δ < wlen φ (x⁻¹ * h') → Joined φ x r h h'
  have mono : ∀ x n n', n ≤ n' → P x n → P x n' := fun x n n' h1 h2 h hh h' hh' h3 h4 =>
    h2 h hh h' hh' (h1.trans_lt h3) (h1.trans_lt h4)
  have hsph : {u | wlen φ u = r + 1}.Finite :=
    (finite_wlen_le hφ (r + 1)).subset fun u hu => le_of_eq hu
  -- a bound for one centre
  have one : ∀ x, ∃ Δ, P x Δ := by
    intro x
    obtain ⟨u, hu, hfin⟩ : ∃ u, wlen φ u = r + 1 ∧ {j | j ∈ K ∧ j ∉ x • comp φ r u}.Finite := by
      by_contra hcon
      push Not at hcon
      refine hK ((((finite_wlen_le hφ r).image fun v => x * v).union
        (hsph.biUnion fun u hu => (h u hu x).resolve_right (hcon u hu))).subset fun j hj => ?_)
      by_cases h1 : wlen φ (x⁻¹ * j) ≤ r
      · exact Or.inl ⟨x⁻¹ * j, h1, by group⟩
      · obtain ⟨u, h2, h3⟩ := exists_sphere hφ (not_le.1 h1)
        exact Or.inr (Set.mem_biUnion (x := u) h2 ⟨hj, mem_smul_cut.2 h3⟩)
    obtain ⟨Δ, hΔ⟩ := finite_bound hfin (fun j n => wlen φ (x⁻¹ * j) ≤ n)
      (fun _ _ _ h1 h2 => h2.trans h1) fun _ _ => ⟨_, le_rfl⟩
    have side : ∀ h ∈ K, Δ < wlen φ (x⁻¹ * h) → Joined φ 1 r u (x⁻¹ * h) := by
      intro h hh h1
      by_contra h2
      exact absurd (hΔ h ⟨hh, fun h3 => h2 (mem_smul_cut.1 h3)⟩) (not_le.2 h1)
    refine ⟨Δ, fun h hh h' hh' h1 h2 => ?_⟩
    have := Joined.smul (Relation.ReflTransGen.trans (Joined.symm hφ (side h hh h1))
      (side h' hh' h2)) x
    simpa using this
  -- walks for the generators of `K`
  have hw : ∀ a, ∃ w : List (Fin k), eval φ w = θ a := fun a => exists_word hφ _
  choose w hw using hw
  obtain ⟨ℓ, hℓ⟩ := finite_bound (Set.finite_univ (α := Fin n)) (fun a n => (w a).length ≤ n)
    (fun _ _ _ h1 h2 => h2.trans h1) fun a _ => ⟨_, le_rfl⟩
  obtain ⟨Δ, hΔ⟩ := finite_bound (finite_wlen_le hφ (r + ℓ)) P mono fun x _ => one x
  have all : ∀ x, P x Δ := by
    intro x
    by_cases hx : ∃ y ∈ K, wlen φ (x⁻¹ * y) ≤ r + ℓ
    · obtain ⟨y, hy, h1⟩ := hx
      have h2 := hΔ (y⁻¹ * x) (by
        rw [Set.mem_ofPred_eq, ← wlen_inv hφ]; simpa using h1)
      intro h hh h' hh' h3 h4
      have := Joined.smul (h2 (y⁻¹ * h) (K.mul_mem (K.inv_mem hy) hh) (y⁻¹ * h')
        (K.mul_mem (K.inv_mem hy) hh') (by rwa [show (y⁻¹ * x)⁻¹ * (y⁻¹ * h) = x⁻¹ * h by group])
        (by rwa [show (y⁻¹ * x)⁻¹ * (y⁻¹ * h') = x⁻¹ * h' by group])) y
      simpa using this
    · push Not at hx
      intro h hh h' hh' _ _
      obtain ⟨v, hv⟩ := exists_word hθ ((⟨h, hh⟩ : K)⁻¹ * ⟨h', hh'⟩)
      have walk : ∀ (v : List (Fin n)) (y : K), Joined φ x r y ((y * eval θ v : K) : G) := by
        intro v
        induction v with
        | nil => intro y; simp only [eval, List.map_nil, List.prod_nil, mul_one]; exact .refl
        | cons a v ih =>
          intro y
          rw [eval_cons, ← mul_assoc]
          refine Relation.ReflTransGen.trans ?_ (ih (y * θ a))
          rw [Subgroup.coe_mul, ← hw a]
          refine joined_walk _ _ fun s hs => ?_
          have h1 := hx y y.2
          have h2 := dd_take (σ := φ) (y : G) (w a) (Nat.zero_le s)
          have h3 := dd_tri hφ x (y * eval φ ((w a).take s)) (y : G)
          rw [dd_comm hφ (y * eval φ ((w a).take s) : G)] at h3
          rw [List.take_zero, show (y : G) * eval φ [] = y by simp [eval]] at h2
          have h4 := hℓ a trivial
          change r < dd φ x _
          change r + ℓ < dd φ x y at h1
          omega
      have := walk v ⟨h, hh⟩
      rwa [hv, mul_inv_cancel_left] at this
  refine ⟨max Δ r, le_max_right _ _, fun x g h hh h' hh' h1 h2 => ?_⟩
  have := Joined.smul (all (g⁻¹ * x) h hh h' hh'
    (by rw [show (g⁻¹ * x)⁻¹ * h = x⁻¹ * (g * h) by group]; omega)
    (by rw [show (g⁻¹ * x)⁻¹ * h' = x⁻¹ * (g * h') by group]; omega)) g
  simpa using this

/-- **Proposition F.5**, from the theorems of Dicks and Dunwoody and of Araújo and Silva. The
hypothesis that no subgroup is one-ended is not used. -/
theorem chainStatement (hT : TightCutsInput) (hB : BottleneckInput) : ChainStatement := by
  intro G _ k φ hφ _ H ⟨m, σ, hσ⟩ hH r _
  have hsph : {u : G | wlen φ u = r + 1}.Finite :=
    (finite_wlen_le hφ (r + 1)).subset fun u hu => le_of_eq hu
  obtain ⟨F, h1, h2, h3, h4⟩ := exists_cuts hT hφ (𝒞 := comp φ r '' {u | wlen φ u = r + 1})
    (hsph.image _) (by rintro _ ⟨u, -, rfl⟩; exact comp_bd_finite hφ u)
  obtain ⟨C, hC⟩ := hσ.2
  obtain ⟨D, hE⟩ := exists_fam hφ hσ.1 H.subtype hC h1 h2 h3
  obtain ⟨o, ho, hV, n, τ, hτ, hu⟩ := exists_vertex hB hσ.1 hE hH
  obtain ⟨h5, h6, h7⟩ := transfer hσ (Stab o) hV hτ hu
  refine ⟨_, h5, h6, h7, ?_⟩
  have := infinite_of_not_vf h7
  obtain ⟨n', θ, hθ, -⟩ := h6
  refine seesOne_of_oneSide hφ hθ fun u hu x => ?_
  refine OneSide.of_boolGen (F := F) (fun A hA g => ?_) (h4 _ ⟨u, hu, rfl⟩) x
  have h8 : H.subtype ⁻¹' (g • A) ∈ traces H.subtype F := ⟨A, hA, g, Or.inl rfl⟩
  rcases stab_side' hσ.1 hE ho h8 with h | h
  · refine Or.inl ((h.image H.subtype).subset ?_)
    rintro _ ⟨⟨j, hj, rfl⟩, h9⟩
    exact ⟨j, ⟨hj, h9⟩, rfl⟩
  · refine Or.inr ((h.image H.subtype).subset ?_)
    rintro _ ⟨⟨j, hj, rfl⟩, h9⟩
    exact ⟨j, ⟨hj, h9⟩, rfl⟩

/-- info: 'Et0l.CaseB.chainStatement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms chainStatement

end Et0l.CaseB

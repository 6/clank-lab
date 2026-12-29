import Et0l.Geometry.CaseB.Key

/-!
# Families from tight cuts, and what a vertex stabilizer sees

The common part of Proposition F.5 and Lemma G.1: a finite set of nested cuts of a Cayley graph of
`G` gives a family in each undistorted group `H` with an injection to `G`. Lemma F.4 of the paper is
`exists_vertex` and `stab_side'`.
-/

namespace Et0l.CaseB

open Families Pointwise

/-! ## Virtually free groups -/

theorem vf_of_equiv {G G' : Type} [Group G] [Group G'] (e : G ≃* G')
    (h : VirtuallyFree G) : VirtuallyFree G' := by
  obtain ⟨K, h1, h2⟩ := h
  refine ⟨K.map e.toMonoidHom, ⟨?_⟩, IsFreeGroup.ofMulEquiv (e.subgroupMap K)⟩
  have := Subgroup.index_map_equiv K e
  rw [show K.map e.toMonoidHom = K.map (e : G →* G') from rfl, this]
  exact h1.index_ne_zero

theorem infinite_of_not_vf {G : Type} [Group G] (h : ¬ VirtuallyFree G) : Infinite G := by
  by_contra hn
  rw [not_infinite_iff_finite] at hn
  refine h ⟨⊥, inferInstance, ?_⟩
  exact IsFreeGroup.ofMulEquiv (G := FreeGroup PEmpty.{1}) MulEquiv.ofUnique

/-! ## The Cayley graph -/

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G}

/-- The Cayley graph as a simple graph. -/
def cay (hφ : IsSymmGen φ) : SimpleGraph G where
  Adj u v := u ≠ v ∧ ∃ a, v = u * φ a
  symm := ⟨by
    rintro u v ⟨h, a, rfl⟩
    obtain ⟨b, hb⟩ := hφ.symm a
    exact ⟨h.symm, b, by rw [hb]; group⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

theorem cay_reach (hφ : IsSymmGen φ) (u : G) (w : List (Fin k)) :
    (cay hφ).Reachable u (u * eval φ w) := by
  induction w generalizing u with
  | nil => simp [eval]
  | cons a w ih =>
    rw [eval_cons, ← mul_assoc]
    refine SimpleGraph.Reachable.trans ?_ (ih (u * φ a))
    by_cases h : u = u * φ a
    · rw [← h]
    · exact SimpleGraph.Adj.reachable ⟨h, a, rfl⟩

theorem cay_connected (hφ : IsSymmGen φ) : (cay hφ).Connected := by
  have : Nonempty G := ⟨1⟩
  refine ⟨fun u v => ?_⟩
  obtain ⟨w, hw⟩ := exists_word hφ (u⁻¹ * v)
  have := cay_reach hφ u w
  rwa [hw, mul_inv_cancel_left] at this

theorem cay_smul (hφ : IsSymmGen φ) (g u v : G) (h : (cay hφ).Adj u v) :
    (cay hφ).Adj (g • u) (g • v) := by
  obtain ⟨h1, a, rfl⟩ := h
  exact ⟨fun h => h1 (mul_left_cancel h), a, by simp [mul_assoc]⟩

theorem bd_finite_of_cob (hφ : IsSymmGen φ) {A : Set G} (h : (Cuts.cob (cay hφ) A).Finite) :
    (bd φ A).Finite := by
  refine (h.biUnion (t := fun e => {x | x ∈ e}) fun e _ => ?_).subset ?_
  · induction e with | _ x y
    exact (Set.toFinite {x, y}).subset fun z hz => by simpa using hz
  · rintro u ⟨a, ha⟩
    refine Set.mem_biUnion (x := s(u, u * φ a)) ?_ (by simp)
    have hne : u ≠ u * φ a := fun h => ha (by rw [← h])
    by_cases hu : u ∈ A
    · exact ⟨u, hu, u * φ a, fun h => ha ⟨fun _ => h, fun _ => hu⟩, ⟨hne, a, rfl⟩, rfl⟩
    · have h2 : u * φ a ∈ A := by_contra fun h => ha ⟨fun h' => absurd h' hu, fun h' => absurd h' h⟩
      exact ⟨u * φ a, h2, u, hu, (cay hφ).symm.symm _ _ ⟨hne, a, rfl⟩, Sym2.eq_swap⟩

theorem cob_finite_of_bd (hφ : IsSymmGen φ) {A : Set G} (h : (bd φ A).Finite) :
    (Cuts.cob (cay hφ) A).Finite := by
  refine ((h.prod (Set.finite_univ (α := Fin k))).image fun p => s(p.1, p.1 * φ p.2)).subset ?_
  rintro e ⟨u, hu, v, hv, ⟨-, a, rfl⟩, rfl⟩
  exact ⟨(u, a), ⟨⟨a, fun h => hv (h.1 hu)⟩, trivial⟩, rfl⟩

/-! ## Boolean combinations -/

theorem BoolGen.mono {V : Type} {E E' : Set (Set V)} (h : E ⊆ E') {A : Set V} (hA : BoolGen E A) :
    BoolGen E' A := by
  induction hA with
  | mem h1 => exact .mem (h h1)
  | empty => exact .empty
  | compl _ ih => exact .compl ih
  | inter _ _ ih ih' => exact .inter ih ih'

theorem BoolGen.finite {V : Type} {E : Set (Set V)} {A : Set V} (hA : BoolGen E A) :
    ∃ F ⊆ E, F.Finite ∧ BoolGen F A := by
  induction hA with
  | @mem A h1 => exact ⟨{A}, by simpa using h1, Set.finite_singleton _, .mem rfl⟩
  | empty => exact ⟨∅, Set.empty_subset _, Set.finite_empty, .empty⟩
  | compl _ ih => obtain ⟨F, h1, h2, h3⟩ := ih; exact ⟨F, h1, h2, .compl h3⟩
  | inter _ _ ih ih' =>
    obtain ⟨F, h1, h2, h3⟩ := ih
    obtain ⟨F', h1', h2', h3'⟩ := ih'
    exact ⟨F ∪ F', Set.union_subset h1 h1', h2.union h2',
      .inter (h3.mono Set.subset_union_left) (h3'.mono Set.subset_union_right)⟩

/-! ## Traces of cuts -/

variable {H : Type} [Group H] {m : ℕ} {σ : Fin m → H}

/-- The traces on `H` of the translates of the members of `F` and of their complements. -/
def traces (ι : H →* G) (F : Set (Set G)) : Set (Set H) :=
  {B | ∃ A ∈ F, ∃ g : G, B = ι ⁻¹' (g • A) ∨ B = (ι ⁻¹' (g • A))ᶜ}

theorem Nested.compl_left {V : Type} {A B : Set V} (h : Nested A B) : Nested Aᶜ B := by
  unfold Nested at *; rw [compl_compl]; tauto

theorem Nested.compl_right {V : Type} {A B : Set V} (h : Nested A B) : Nested A Bᶜ := by
  unfold Nested at *; rw [compl_compl]; tauto

theorem Nested.preimage {V W : Type} (f : W → V) {A B : Set V} (h : Nested A B) :
    Nested (f ⁻¹' A) (f ⁻¹' B) := by
  unfold Nested at *
  simp only [← Set.preimage_compl, ← Set.preimage_inter]
  rcases h with h | h | h | h <;> simp [h]

theorem bd_compl (A : Set H) : bd σ Aᶜ = bd σ A := by
  ext h; simp only [bd, Set.mem_ofPred_eq, Set.mem_compl_iff, not_iff_not]

theorem mem_bd_smul {g u : G} {A : Set G} : u ∈ bd φ (g • A) ↔ g⁻¹ * u ∈ bd φ A := by
  simp only [bd, Set.mem_ofPred_eq, mem_smul_cut, mul_assoc]

theorem exists_fam (hφ : IsSymmGen φ) (hσ : IsSymmGen σ) (ι : H →* G) {C : ℕ}
    (hC : ∀ h, wlen σ h ≤ C * (wlen φ (ι h) + 1)) {F : Set (Set G)} (hF : F.Finite)
    (hbd : ∀ A ∈ F, (bd φ A).Finite)
    (hn : ∀ A ∈ F, ∀ B ∈ F, ∀ g g' : G, Nested (g • A) (g' • B)) :
    ∃ D, Fam σ (traces ι F) D := by
  -- walks for the generators of `H`
  have hw : ∀ a, ∃ w : List (Fin k), eval φ w = ι (σ a) := fun a => exists_word hφ _
  choose w hw using hw
  have hpass : ∀ (A : Set G) (h : H) a, ¬ (ι h ∈ A ↔ ι (h * σ a) ∈ A) →
      ∃ s ≤ (w a).length, ι h * eval φ ((w a).take s) ∈ bd φ A := by
    intro A h a hn
    obtain ⟨s, -, h1, h2⟩ := cross (g := ι h) (σ := φ) (M := A) (w := w a) (Nat.zero_le _) le_rfl (by
      rw [List.take_length, hw, ← map_mul]; simpa [eval] using hn)
    exact ⟨s, h1, h2⟩
  obtain ⟨ℓ, hℓ⟩ := finite_bound (Set.finite_univ (α := Fin m)) (fun a n => (w a).length ≤ n)
    (fun _ _ _ h1 h2 => h2.trans h1) fun a _ => ⟨_, le_rfl⟩
  obtain ⟨D₀, hD₀⟩ := finite_bound hF (fun A n => ∀ u ∈ bd φ A, ∀ v ∈ bd φ A, dd φ u v ≤ n)
    (fun _ _ _ h1 h2 u hu v hv => (h2 u hu v hv).trans h1) (by
      intro A hA
      obtain ⟨n, hn⟩ := finite_bound ((hbd A hA).prod (hbd A hA)) (fun p n => dd φ p.1 p.2 ≤ n)
        (fun _ _ _ h1 h2 => h2.trans h1) fun p _ => ⟨_, le_rfl⟩
      exact ⟨n, fun u hu v hv => hn (u, v) ⟨hu, hv⟩⟩)
  -- each boundary point of a trace is close to a boundary point of the cut
  have near : ∀ A ∈ F, ∀ g : G, ∀ h ∈ bd σ (ι ⁻¹' (g • A)), ∃ u ∈ bd φ (g • A),
      dd φ (ι h) u ≤ ℓ := by
    rintro A - g h ⟨a, ha⟩
    obtain ⟨s, h1, h2⟩ := hpass (g • A) h a ha
    refine ⟨_, h2, ?_⟩
    have h3 := dd_take (σ := φ) (ι h) (w a) (Nat.zero_le s)
    have h4 := hℓ a trivial
    simp only [List.take_zero, eval, List.map_nil, List.prod_nil, mul_one] at h3
    exact h3.trans (by omega)
  have bdd : ∀ A ∈ F, ∀ g : G, ∀ h ∈ bd σ (ι ⁻¹' (g • A)), ∀ h' ∈ bd σ (ι ⁻¹' (g • A)),
      dd σ h h' ≤ C * (2 * ℓ + D₀ + 1) := by
    intro A hA g h hh h' hh'
    obtain ⟨u, h1, h2⟩ := near A hA g h hh
    obtain ⟨u', h1', h2'⟩ := near A hA g h' hh'
    have h3 := hD₀ A hA _ (mem_bd_smul.1 h1) _ (mem_bd_smul.1 h1')
    rw [dd_mul_left] at h3
    have h4 := dd_tri hφ (ι h) u (ι h')
    have h5 := dd_tri hφ u u' (ι h')
    rw [dd_comm hφ u' (ι h')] at h5
    refine (hC _).trans (Nat.mul_le_mul_left C ?_)
    rw [map_mul, map_inv]
    change dd φ (ι h) (ι h') + 1 ≤ _
    omega
  refine ⟨C * (2 * ℓ + D₀ + 1), ?_, ?_, ?_, ?_, ?_⟩
  · have e : ∀ (h : H) (S : Set G), h • (ι ⁻¹' S) = ι ⁻¹' (ι h • S) := by
      intro h S; ext x
      rw [mem_smul_cut, Set.mem_preimage, Set.mem_preimage, mem_smul_cut, map_mul, map_inv]
    rintro h _ ⟨A, hA, g, rfl | rfl⟩
    · exact ⟨A, hA, ι h * g, Or.inl (by rw [e, mul_smul])⟩
    · exact ⟨A, hA, ι h * g, Or.inr (by rw [Set.smul_set_compl, e, mul_smul])⟩
  · rintro _ ⟨A, hA, g, rfl | rfl⟩
    · exact ⟨A, hA, g, Or.inr rfl⟩
    · exact ⟨A, hA, g, Or.inl (compl_compl _)⟩
  · rintro _ ⟨A, hA, g, h1⟩ _ ⟨B, hB, g', h2⟩
    have h3 := (hn A hA B hB g g').preimage ι
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    exacts [h3, h3.compl_right, h3.compl_left, h3.compl_left.compl_right]
  · rintro _ ⟨A, hA, g, rfl | rfl⟩
    · exact bdd A hA g
    · rw [bd_compl]; exact bdd A hA g
  · intro h a
    let T : Set G := ⋃ A ∈ F, ⋃ s ∈ Set.Iic (w a).length,
      (fun x => ι h * eval φ ((w a).take s) * x⁻¹) '' bd φ A
    have hT : T.Finite := hF.biUnion fun A hA => (Set.finite_Iic _).biUnion fun s _ =>
      (hbd A hA).image _
    have key : ∀ A ∈ F, ∀ g : G, ¬ (ι h ∈ g • A ↔ ι (h * σ a) ∈ g • A) → g ∈ T := by
      intro A hA g hg
      obtain ⟨s, h1, h2⟩ := hpass _ h a hg
      refine Set.mem_biUnion hA (Set.mem_biUnion (x := s) h1 ⟨_, mem_bd_smul.1 h2, ?_⟩)
      group
    refine (((hF.prod hT).image fun p => ι ⁻¹' (p.2 • p.1)).union
      ((hF.prod hT).image fun p => (ι ⁻¹' (p.2 • p.1))ᶜ)).subset ?_
    rintro _ ⟨⟨A, hA, g, rfl | rfl⟩, h2, h3⟩
    · exact Or.inl ⟨(A, g), ⟨hA, key A hA g fun h => h3 (h.1 h2)⟩, rfl⟩
    · exact Or.inr ⟨(A, g), ⟨hA, key A hA g fun h => h3 fun h4 => h2 (h.2 h4)⟩, rfl⟩

/-! ## The stabilizer of a vertex -/

variable {E o : Set (Set H)} {D : ℕ}

theorem Fam.bd_finite (hσ : IsSymmGen σ) (hE : Fam σ E D) {A : Set H} (hA : A ∈ E) :
    (bd σ A).Finite := by
  by_cases h : (bd σ A).Nonempty
  · obtain ⟨u, hu⟩ := h
    refine ((finite_wlen_le hσ D).image fun x => u * x).subset fun v hv => ?_
    exact ⟨u⁻¹ * v, hE.bdd A hA u hu v hv, by group⟩
  · rw [Set.not_nonempty_iff_eq_empty.1 h]; exact Set.finite_empty

theorem stab_zone (hE : Fam σ E D) (ho : o ∈ Near σ E) {j : H} (hj : j ∈ Stab o) :
    j ∈ Zone σ E o := by
  have := (zone_smul (σ := σ) (o := o) hE (g := j) (h := 1)).2 ho.2
  rwa [MulAction.mem_stabilizer_iff.1 hj, mul_one] at this

/-- All but finitely many elements of the stabilizer are on the side of the vertex. -/
theorem stab_side (hσ : IsSymmGen σ) (hE : Fam σ E D) (ho : o ∈ Near σ E) {A : Set H}
    (hA : A ∈ E) (hA' : A ∉ o) : {j | j ∈ Stab o ∧ j ∈ A}.Finite :=
  (hE.bd_finite hσ hA).subset fun _ hj => mem_bd hA hA' hj.2 (stab_zone hE ho hj.1)

theorem stab_side' (hσ : IsSymmGen σ) (hE : Fam σ E D) (ho : o ∈ Near σ E) {A : Set H}
    (hA : A ∈ E) : {j | j ∈ Stab o ∧ j ∈ A}.Finite ∨ {j | j ∈ Stab o ∧ j ∉ A}.Finite := by
  by_cases h : A ∈ o
  · exact Or.inr (stab_side hσ hE ho (hE.compl A hA) fun h2 => (ho.1.xor A hA).1 h2 h)
  · exact Or.inl (stab_side hσ hE ho hA h)

/-- There is a vertex near `1` whose stabilizer is not virtually free. It is finitely generated
and undistorted. -/
theorem exists_vertex (hB : BottleneckInput) (hσ : IsSymmGen σ) (hE : Fam σ E D)
    (hH : ¬ VirtuallyFree H) : ∃ o ∈ Near σ E, ¬ VirtuallyFree (Stab o) ∧
      ∃ (n : ℕ) (τ : Fin n → Stab o), IsSymmGen τ ∧ ∀ j : Stab o, wlen τ j ≤ wlen σ (j : H) := by
  by_contra hcon
  push Not at hcon
  refine hH (virtuallyFree_of_stab hB hσ hE fun o ho => ?_)
  by_contra hV
  obtain ⟨N, hN⟩ := exists_proj hσ hE
  obtain ⟨r, hr⟩ := exists_retr hσ hE ho.1
  obtain ⟨n, τ, ρ, hc⟩ := exists_coarse hσ hE ho (hN o ho) hr
  obtain ⟨j, hj⟩ := hcon o ho hV n τ hc.symm
  exact absurd (hc.undist j) (not_le.2 hj)

/-- From a subgroup of `H` to a subgroup of `G`. -/
theorem transfer {K : Subgroup G} {σ : Fin m → K} (hσ : UndistGen φ K σ) (J : Subgroup K)
    (hJ : ¬ VirtuallyFree J) {n : ℕ} {τ : Fin n → J} (hτ : IsSymmGen τ)
    (hu : ∀ j : J, wlen τ j ≤ wlen σ (j : K)) :
    J.map K.subtype ≤ K ∧ Undist φ (J.map K.subtype) ∧ ¬ VirtuallyFree (J.map K.subtype) := by
  let e : J ≃* J.map K.subtype := J.equivMapOfInjective K.subtype K.subtype_injective
  have he : ∀ j : J, ((e j : J.map K.subtype) : G) = ((j : K) : G) := fun j => rfl
  obtain ⟨-, C, hC⟩ := hσ
  refine ⟨Subgroup.map_subtype_le J, ⟨n, fun c => e (τ c), ⟨⟨fun a => ?_, ?_⟩, C, fun x => ?_⟩⟩,
    fun h => hJ (vf_of_equiv e.symm h)⟩
  · obtain ⟨b, hb⟩ := hτ.symm a
    exact ⟨b, by rw [hb, map_inv]⟩
  · have h1 : Set.range (fun c => e (τ c)) = e.toMonoidHom '' Set.range τ := by
      rw [← Set.range_comp]; rfl
    rw [h1, ← MonoidHom.map_closure, hτ.gen, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top]
    exact e.surjective
  · obtain ⟨j, rfl⟩ := e.surjective x
    obtain ⟨w, h1, h2⟩ := wlen_spec hτ j
    have h3 : eval (fun c => e (τ c)) w = e j := by
      rw [← h2, eval, eval, map_list_prod, List.map_map]; rfl
    have h4 := wlen_le_of_eval (φ := fun c => e (τ c)) w
    rw [h3, h1] at h4
    rw [he]
    exact h4.trans ((hu j).trans (hC _))

end Et0l.CaseB

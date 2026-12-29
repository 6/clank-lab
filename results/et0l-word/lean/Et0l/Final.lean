import Et0l.Marks

/-! # The tree argument -/

namespace Et0l

section Counts
variable {A V G : Type*} [Group G] {φ : A → G} {H P : ℕ} {F : Families φ H P (rk H)}
  {n : ℕ} {x : Port → Fin (n ^ P)} {τ : Tour F n x} {t₀ : ℕ}
  {Γ : System A V} {ts : List (Finset ((A ⊕ V) × List (A ⊕ V)))} {L : List (Seg A V)}

/-- the radius condition used for the bound of equal wide factors -/
def Radius (F : Families φ H P (rk H)) (n t : ℕ) : Prop :=
  ∀ p q : Port, IsEdge H p.1 → IsEdge H q.1 → p.vtx = q.vtx → p ≠ q →
    ∀ k l, ∀ i ≤ n, ∀ i' ≤ n, ∀ b b', wlen φ b ≤ max (F.R (lmax H)) (F.T (lmax H + 1)) →
      wlen φ b' ≤ max (F.R (lmax H)) (F.T (lmax H + 1)) →
      wlen φ ((F.a p * F.U p n k i * b)⁻¹ * (F.a q * F.U q n l i' * b')) ≤
        max (F.R (lmax H)) (F.T (lmax H + 1)) →
      wlen φ (F.a p * F.U p n k i * b) ≤ t ∧ wlen φ (F.a q * F.U q n l i' * b') ≤ t

open Classical in
/-- the finite set of wide segments of a layer -/
noncomputable def wides (τ : Tour F n x) (L : List (Seg A V)) : Finset (Seg A V) :=
  L.toFinset.filter fun y => WS τ y

theorem mem_wides {y : Seg A V} : y ∈ wides τ L ↔ y ∈ L ∧ WS τ y := by simp [wides]

theorem wides_card [Fintype A] [Fintype V] (hφ : IsSymmGen φ) (hτ : τ.Good t₀)
    (ht : Radius F n t₀) (hn : n ∈ F.scales) (hΓ : Γ.language = wordProblem φ)
    (hL : Layer Γ τ.word ts L) {K : ℕ} (hK : 1 ≤ K) (hno : NoEq Γ F x K) :
    (wides τ L).card ≤ 24 * Fintype.card (A ⊕ V) := by
  classical
  refine (Finset.card_le_mul_card_image (f := Prod.fst) (wides τ L) 24 fun c _ => ?_).trans
    (Nat.mul_le_mul_left _ (Finset.card_le_univ _))
  set S := (wides τ L).filter fun y => y.1 = c with hS
  rcases S.eq_empty_or_nonempty with e | ⟨y₀, hy₀⟩
  · rw [e]; simp
  have mem : ∀ y ∈ S, y ∈ L ∧ WS τ y ∧ y.1 = c := by
    intro y hy
    rw [hS, Finset.mem_filter, mem_wides] at hy
    exact ⟨hy.1.1, hy.1.2, hy.2⟩
  have hinj : Set.InjOn (fun y : Seg A V => y.2) S := by
    intro y hy y' hy' e
    exact Prod.ext ((mem y hy).2.2.trans (mem y' hy').2.2.symm) e
  rw [← Finset.card_image_of_injOn hinj]
  have hfam : Fam τ ((τ.PT y₀.2.1)⁻¹ * τ.PT y₀.2.2) (S.image fun y => y.2) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro I hI
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hI
      exact (hL.segs.mem y (mem y hy).1).2.2
    · intro I hI
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hI
      exact (mem y hy).2.1
    · intro I hI
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hI
      have m := mem y hy; have m₀ := mem y₀ hy₀
      rw [← τ.slice_val (hL.segs.mem y m.1).2.1, ← τ.slice_val (hL.segs.mem y₀ m₀.1).2.1]
      exact hL.val_eq hΓ m.1 m₀.1 (m.2.2.trans m₀.2.2.symm)
    · intro I hI J hJ hne
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hI
      obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hJ
      exact hL.segs.disj y (mem y hy).1 y' (mem y' hy').1 fun e => hne (by rw [e])
  exact hfam.card_le hφ hn hK hno hτ ht

open Classical in
theorem filter_card (hs : Segs 0 L τ.word.length) :
    (L.filter fun y => WS τ y).length = (wides τ L).card := by
  have : (L.filter fun y => WS τ y).Nodup := by
    refine (hs.pairwise.filter _).imp_of_mem ?_
    intro a b ha hb hab e
    subst e
    have h1 : WS τ a := by simpa using (List.mem_filter.1 ha).2
    have := h1.lt; omega
  unfold wides
  rw [← List.toFinset_card_of_nodup this, List.toFinset_filter]
  congr 1
  ext y; simp

/-- the unmarked slots whose edge has a marked slot -/
def Lone (τ : Tour F n x) (L : List (Seg A V)) (s : ℕ) : Prop :=
  ¬ Marked τ L s ∧ ∃ s' < nn τ.o H, (dt τ.o H s').1 = (dt τ.o H s).1 ∧ Marked τ L s'

open Classical in
theorem lone_card [Fintype A] [Fintype V] (hφ : IsSymmGen φ) (hτ : τ.Good t₀)
    (ht : Radius F n t₀) (hn : n ∈ F.scales) (hΓ : Γ.language = wordProblem φ)
    (hL : Layer Γ τ.word ts L) (hno : NoEq Γ F x (48 * Fintype.card (A ⊕ V) + 1)) :
    ((Finset.range (nn τ.o H)).filter fun s => Lone τ L s).card ≤
      50 * Fintype.card (A ⊕ V) := by
  have hw := wides_card hφ hτ ht hn hΓ hL (by omega) hno
  have pick : ∀ c, ∃ y : Seg A V, (∃ y ∈ L, y.1 = c ∧ ¬ WS τ y ∧ y.2.1 < y.2.2) →
      y ∈ L ∧ y.1 = c ∧ ¬ WS τ y ∧ y.2.1 < y.2.2 := by
    intro c
    by_cases h : ∃ y ∈ L, y.1 = c ∧ ¬ WS τ y ∧ y.2.1 < y.2.2
    · exact ⟨h.choose, fun _ => h.choose_spec⟩
    · exact ⟨(c, 0, 0), fun h' => absurd h' h⟩
  choose wt hwt using pick
  let U₁ := (wides τ L).image fun y => τ.so y.2.1
  let U₂ := (wides τ L).image fun y => τ.so (y.2.2 - 1)
  let U₃ := (Finset.univ : Finset (A ⊕ V)).image fun c => τ.so (wt c).2.1
  let U₄ := (Finset.univ : Finset (A ⊕ V)).image fun c => τ.so ((wt c).2.2 - 1)
  have hsub : ((Finset.range (nn τ.o H)).filter fun s => Lone τ L s) ⊆ (U₁ ∪ U₂) ∪ (U₃ ∪ U₄) := by
    intro s hs
    rw [Finset.mem_filter, Finset.mem_range] at hs
    obtain ⟨hs1, hs2, s', hs3, hs4, hs5⟩ := hs
    by_contra hcon
    simp only [Finset.mem_union, not_or, U₁, U₂, U₃, U₄, Finset.mem_image, not_exists, not_and,
      Finset.mem_univ, true_imp_iff, mem_wides, and_imp] at hcon
    refine no_single hφ hτ hΓ hL hno (fun u => ?_) wt hwt hs3 hs1 hs4 hs5 hs2
      (fun y hy hyw => ⟨fun e => hcon.1.1 y hy hyw e.symm, fun e => hcon.1.2 y hy hyw e.symm⟩)
      (fun c => ⟨fun e => hcon.2.1 c e.symm, fun e => hcon.2.2 c e.symm⟩)
    rw [fac_length, filter_card hL.segs]; omega
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le U₁ U₂
  have h3 := Finset.card_union_le U₃ U₄
  have h4 : U₁.card ≤ (wides τ L).card := Finset.card_image_le
  have h5 : U₂.card ≤ (wides τ L).card := Finset.card_image_le
  have h6 : U₃.card ≤ Fintype.card (A ⊕ V) := Finset.card_image_le
  have h7 : U₄.card ≤ Fintype.card (A ⊕ V) := Finset.card_image_le
  omega

open Classical in
/-- Marks change at most twice for each wide segment. -/
theorem change_card : ((Finset.range (nn τ.o H)).filter fun s =>
    ¬ (Marked τ L s ↔ Marked τ L (s + 1))).card ≤ 2 * (wides τ L).card := by
  have hsub : ((Finset.range (nn τ.o H)).filter fun s => ¬ (Marked τ L s ↔ Marked τ L (s + 1))) ⊆
      ((wides τ L).image fun y => τ.so y.2.1) ∪
        (wides τ L).image fun y => τ.so (y.2.2 - 1) - 1 := by
    intro s hs
    have hs := (Finset.mem_filter.1 hs).2
    simp only [Finset.mem_union, Finset.mem_image, mem_wides]
    by_cases h : Marked τ L s
    · obtain ⟨y, h1, h2, h3, h4⟩ := h
      right
      refine ⟨y, ⟨h1, h2⟩, ?_⟩
      by_contra h5
      exact hs (iff_of_true ⟨y, h1, h2, h3, h4⟩ ⟨y, h1, h2, by omega, by omega⟩)
    · have h' : Marked τ L (s + 1) := by by_contra h'; exact hs (iff_of_false h h')
      obtain ⟨y, h1, h2, h3, h4⟩ := h'
      left
      refine ⟨y, ⟨h1, h2⟩, ?_⟩
      by_contra h5
      exact h ⟨y, h1, h2, by omega, by omega⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : ((wides τ L).image fun y => τ.so y.2.1).card ≤ _ := Finset.card_image_le
  have h3 : ((wides τ L).image fun y => τ.so (y.2.2 - 1) - 1).card ≤ _ := Finset.card_image_le
  omega

/-- A slot whose first letter lies in a segment is an end slot of it or is marked by it. -/
theorem slot_in {y : Seg A V} (hy : y ∈ L) {s : ℕ} (hs : s < nn τ.o H) (h1 : y.2.1 ≤ τ.pos s)
    (h2 : τ.pos s < y.2.2) : Marked τ L s ∨ s = τ.so y.2.1 ∨ s = τ.so (y.2.2 - 1) := by
  have a1 : τ.so y.2.1 ≤ s := by have := τ.so_mono h1; rwa [τ.so_pos hs] at this
  have a2 : s ≤ τ.so (y.2.2 - 1) := (τ.le_so hs.le).2 (by omega)
  by_cases h3 : s = τ.so y.2.1
  · exact Or.inr (Or.inl h3)
  by_cases h4 : s = τ.so (y.2.2 - 1)
  · exact Or.inr (Or.inr h4)
  · exact Or.inl ⟨y, hy, by unfold WS Tour.Wide; omega, by omega, by omega⟩

open Classical in
theorem unmarked_card (hs : Segs 0 L τ.word.length) :
    ((Finset.range (nn τ.o H)).filter fun s => ¬ Marked τ L s).card ≤ 2 * L.length := by
  have hsub : ((Finset.range (nn τ.o H)).filter fun s => ¬ Marked τ L s) ⊆
      (L.toFinset.image fun y => τ.so y.2.1) ∪ L.toFinset.image fun y => τ.so (y.2.2 - 1) := by
    intro s h
    rw [Finset.mem_filter, Finset.mem_range] at h
    have hp : τ.pos s < τ.word.length := by rw [← τ.pos_N]; exact τ.pos_mono h.1
    obtain ⟨y, h1, h2, h3⟩ := hs.cover (Nat.zero_le _) hp
    simp only [Finset.mem_union, Finset.mem_image, List.mem_toFinset]
    rcases slot_in h1 h.1 h2 h3 with h4 | h4 | h4
    · exact absurd h4 h.2
    · exact Or.inl ⟨y, h1, h4.symm⟩
    · exact Or.inr ⟨y, h1, h4.symm⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : (L.toFinset.image fun y => τ.so y.2.1).card ≤ _ := Finset.card_image_le
  have h3 : (L.toFinset.image fun y => τ.so (y.2.2 - 1)).card ≤ _ := Finset.card_image_le
  have h4 := L.toFinset_card_le
  omega

theorem marked_anti {B : ℕ} {L' : List (Seg A V)} (h : Refines B L L') {s : ℕ}
    (hs : Marked τ L' s) : Marked τ L s := by
  obtain ⟨f, rfl, hf⟩ := h
  obtain ⟨y', h1, h2, h3, h4⟩ := hs
  obtain ⟨y, hy, hy'⟩ := List.mem_flatMap.1 h1
  have h5 := (hf y hy).2.mem y' hy'
  have a1 := τ.so_mono h5.1
  have a2 := τ.so_mono (r := y'.2.2 - 1) (r' := y.2.2 - 1) (by omega)
  exact ⟨y, hy, by unfold WS Tour.Wide; omega, by omega, by omega⟩

open Classical in
theorem lost_card {B : ℕ} {L' : List (Seg A V)} (h : Refines B L L') :
    ((Finset.range (nn τ.o H)).filter fun s => Marked τ L s ∧ ¬ Marked τ L' s).card ≤
      2 * (B * (wides τ L).card) := by
  obtain ⟨f, rfl, hf⟩ := h
  let C := (wides τ L).biUnion fun y => (f y).toFinset
  have hC : C.card ≤ B * (wides τ L).card := by
    rw [mul_comm]
    refine Finset.card_biUnion_le_card_mul _ _ _ fun y hy => ?_
    exact (List.toFinset_card_le _).trans (hf y (mem_wides.1 hy).1).1
  have hsub : ((Finset.range (nn τ.o H)).filter fun s =>
      Marked τ L s ∧ ¬ Marked τ (L.flatMap f) s) ⊆
      (C.image fun y => τ.so y.2.1) ∪ C.image fun y => τ.so (y.2.2 - 1) := by
    intro s h
    rw [Finset.mem_filter, Finset.mem_range] at h
    obtain ⟨hs, ⟨y, h1, h2, h3, h4⟩, h5⟩ := h
    have b1 : y.2.1 ≤ τ.pos s := by
      by_contra h6
      have := (τ.le_so (t := s) (r := y.2.1) hs.le).2 (by omega); omega
    have b2 : τ.pos s < y.2.2 := by
      have := (τ.le_so (t := s) (r := y.2.2 - 1) hs.le).1 (by omega)
      have := h2.lt; omega
    obtain ⟨y', c1, c2, c3⟩ := (hf y h1).2.cover b1 b2
    have hy'C : y' ∈ C := Finset.mem_biUnion.2 ⟨y, mem_wides.2 ⟨h1, h2⟩, List.mem_toFinset.2 c1⟩
    simp only [Finset.mem_union, Finset.mem_image]
    rcases slot_in (List.mem_flatMap.2 ⟨y, h1, c1⟩) hs c2 c3 with h6 | h6 | h6
    · exact absurd h6 h5
    · exact Or.inl ⟨y', hy'C, h6.symm⟩
    · exact Or.inr ⟨y', hy'C, h6.symm⟩
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : (C.image fun y => τ.so y.2.1).card ≤ _ := Finset.card_image_le
  have h3 : (C.image fun y => τ.so (y.2.2 - 1)).card ≤ _ := Finset.card_image_le
  omega

end Counts

/-! ## Changes at a mixed vertex -/

/-- If the edges at a vertex do not all have the same status, the status changes between two
consecutive slots at this vertex. -/
theorem change_at {o : Vtx → Bool} {H : ℕ} (St : Vtx → Prop) {u c c' : Vtx}
    (hc : IsEdge H c) (hc' : IsEdge H c') (h : c = u ∨ c.tail = u) (h' : c' = u ∨ c'.tail = u)
    (hs : ¬ (St c ↔ St c')) : ∃ s, s + 1 < nn o H ∧ cor o H (s + 1) = u ∧
      ¬ (St (dt o H s).1 ↔ St (dt o H (s + 1)).1) := by
  have child : ∀ c, IsEdge H c → c.tail = u → ∃ b : Bool, c = b :: u := by
    intro c h1 h2
    obtain ⟨b, v, rfl⟩ := List.exists_cons_of_ne_nil h1.1
    exact ⟨b, by rw [← h2]; rfl⟩
  have hu : u.length < H := by
    by_contra h1
    have key : ∀ c, IsEdge H c → (c = u ∨ c.tail = u) → c = u := by
      intro c h2 h3
      refine h3.resolve_right fun h4 => ?_
      obtain ⟨b, rfl⟩ := child c h2 h4
      have := h2.2; simp at this; omega
    exact hs (by rw [key c hc h, key c' hc' h'])
  obtain ⟨s, h1, h2, h3⟩ := turn_consecutive (o := o) hu
  by_cases h4 : St (o u :: u) ↔ St ((!o u) :: u)
  · have h5 : ∀ b, St (b :: u) ↔ St (o u :: u) := by
      intro b
      rcases Bool.eq_or_eq_not b (o u) with rfl | rfl
      exacts [Iff.rfl, h4.symm]
    have h6 : IsEdge H u ∧ ¬ (St u ↔ St (o u :: u)) := by
      rcases h with rfl | h <;> rcases h' with rfl | h'
      · exact absurd Iff.rfl hs
      · obtain ⟨b, rfl⟩ := child c' hc' h'
        exact ⟨hc, by rwa [h5 b] at hs⟩
      · obtain ⟨b, rfl⟩ := child c hc h
        exact ⟨hc', by rw [h5 b] at hs; exact fun h7 => hs h7.symm⟩
      · obtain ⟨b, rfl⟩ := child c hc h
        obtain ⟨b', rfl⟩ := child c' hc' h'
        exact absurd ((h5 b).trans (h5 b').symm) hs
    obtain ⟨s, g1, g2, g3⟩ := enter_consecutive (o := o) h6.1.1 hu
    refine ⟨s, g1, ?_, by rw [g2, g3]; exact h6.2⟩
    rw [← dt_src g1, g3]; rfl
  · refine ⟨s, h1, ?_, by rw [h2, h3]; exact h4⟩
    rw [← dt_src h1, h3]; rfl

open Classical in
/-- The combinatorial end of the argument: marks on the slots of a high tree cannot disappear
gradually while they form few runs and few edges have exactly one marked slot. -/
theorem no_gradual {o : Vtx → Bool} {H h m C D E : ℕ} (Mk : ℕ → ℕ → Prop) (hH : H = 2 * h + 1)
    (hh : 2 * C + D + 2 * E ≤ h)
    (h0 : ((Finset.range (nn o H)).filter fun s => ¬ Mk 0 s).card ≤ C)
    (hanti : ∀ i < m, ∀ s, Mk (i + 1) s → Mk i s)
    (hlost : ∀ i < m, ((Finset.range (nn o H)).filter fun s =>
      Mk i s ∧ ¬ Mk (i + 1) s).card ≤ C)
    (hend : ∀ s, ¬ Mk m s)
    (hchange : ∀ i ≤ m, ((Finset.range (nn o H)).filter fun s =>
      ¬ (Mk i s ↔ Mk i (s + 1))).card ≤ D)
    (hlone : ∀ i ≤ m, ((Finset.range (nn o H)).filter fun s => ¬ Mk i s ∧
      ∃ s' < nn o H, (dt o H s').1 = (dt o H s).1 ∧ Mk i s').card
        ≤ E) : False := by
  let St : ℕ → Vtx → Prop := fun i c => ∀ s < nn o H, (dt o H s).1 = c → Mk i s
  have stop : ∀ c, IsEdge H c → ¬ St m c := by
    intro c hc h1
    obtain ⟨s, hs, e⟩ := dt_surj (o := o) hc true
    exact hend s (h1 s hs (by rw [e]))
  let first : Vtx → ℕ := fun c => if hc : ∃ i, ¬ St i c then Nat.find hc else 0
  have first_le : ∀ c, IsEdge H c → first c ≤ m := by
    intro c hc
    have h1 : ∃ i, ¬ St i c := ⟨m, stop c hc⟩
    simp only [first, dite_eq_left h1]
    exact Nat.find_min' h1 (stop c hc)
  have first_spec : ∀ c, IsEdge H c → ¬ St (first c) c := by
    intro c hc
    have h1 : ∃ i, ¬ St i c := ⟨m, stop c hc⟩
    simp only [first, dite_eq_left h1]
    exact Nat.find_spec h1
  have first_min : ∀ c i, i < first c → St i c := by
    intro c i hi
    by_cases h1 : ∃ i, ¬ St i c
    · simp only [first, dite_eq_left h1] at hi
      exact not_not.1 (Nat.find_min h1 hi)
    · simp [first, h1] at hi
  have anti : ∀ i j, i ≤ j → j ≤ m → ∀ s, Mk j s → Mk i s := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => intro _ s h; exact h
    | succ j hij ih => intro hj s h; exact ih (by omega) s (hanti j (by omega) s h)
  let vs := (List.finite_length_le Bool H).toFinset
  let K := vs.sup Encodable.encode + 1
  have enc_lt : ∀ c : Vtx, c.length ≤ H → Encodable.encode c < K := fun c hc =>
    Nat.lt_succ_of_le (Finset.le_sup (f := Encodable.encode)
      ((Set.Finite.mem_toFinset _).2 (show c ∈ {l : List Bool | l.length ≤ H} from hc)))
  let θ : Vtx → ℕ := fun c => first c * K + Encodable.encode c
  have hθ : ∀ c c' : Vtx, c.length ≤ H → c'.length ≤ H → θ c = θ c' → c = c' := by
    intro c c' hc hc' e
    have h1 := congrArg (· % K) e
    simp only [θ, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (enc_lt c hc),
      Nat.mod_eq_of_lt (enc_lt c' hc')] at h1
    exact Encodable.encode_injective h1
  obtain ⟨t, M, hM, hmix⟩ := frontier hθ h [] (by simp [hH])
  set i := t / K with hi
  have hKpos : 0 < K := Nat.succ_pos _
  -- the slots that lose their marks at stage `i`
  let Ls : Finset ℕ := (Finset.range (nn o H)).filter fun s =>
    ¬ Mk i s ∧ (i = 0 ∨ Mk (i - 1) s)
  let Ch : Finset ℕ := (Finset.range (nn o H)).filter fun s =>
    s + 1 < nn o H ∧ ¬ (St i (dt o H s).1 ↔ St i (dt o H (s + 1)).1)
  have cover : ∀ u ∈ M, i ≤ m ∧ u ∈ (Ls.image fun s => (dt o H s).1) ∪
      ((Ls.image fun s => (dt o H s).1.tail) ∪ Ch.image fun s => cor o H (s + 1)) := by
    intro u hu
    obtain ⟨-, c, c', ⟨-, a1, a2, a3⟩, ⟨-, b1, b2, b3⟩, t1, t2⟩ := hmix u hu
    have hc : IsEdge H c := ⟨a1, by simpa [hH] using a2⟩
    have hc' : IsEdge H c' := ⟨b1, by simpa [hH] using b2⟩
    have e1 : first c ≤ i := by
      rw [hi, Nat.le_div_iff_mul_le hKpos]; simp only [θ] at t1; omega
    have e2 : i ≤ first c' := by
      rw [hi, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hKpos]
      have := enc_lt c' hc'.2
      simp only [θ] at t2
      rw [Nat.succ_mul]; omega
    have him : i ≤ m := e2.trans (first_le c' hc')
    refine ⟨him, ?_⟩
    have n1 : ¬ St i c := fun h1 => first_spec c hc fun s hs e =>
      anti _ _ e1 him s (h1 s hs e)
    simp only [Finset.mem_union, Finset.mem_image]
    by_cases n2 : St i c'
    · right; right
      obtain ⟨s, s1, s2, s3⟩ := change_at (o := o) (St i) hc hc' a3 b3 (fun h1 => n1 (h1.2 n2))
      exact ⟨s, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), s1, s3⟩, s2⟩
    · have : ∃ s ∈ Ls, (dt o H s).1 = c' := by
        simp only [St] at n2
        push Not at n2
        obtain ⟨s, s1, s2, s3⟩ := n2
        refine ⟨s, Finset.mem_filter.2 ⟨Finset.mem_range.2 s1, s3, ?_⟩, s2⟩
        rcases Nat.eq_zero_or_pos i with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (first_min c' (i - 1) (by omega) s s1 s2)
      obtain ⟨s, s1, s2⟩ := this
      rcases b3 with b3 | b3
      · left; exact ⟨s, s1, s2.trans b3⟩
      · right; left; exact ⟨s, s1, by rw [s2]; exact b3⟩
  obtain ⟨u₀, hu₀⟩ : M.Nonempty := Finset.card_pos.1 (by omega)
  have him := (cover u₀ hu₀).1
  have cL : Ls.card ≤ C := by
    rcases Nat.eq_zero_or_pos i with h1 | h1
    · refine (Finset.card_le_card fun s hs => ?_).trans h0
      simp only [Ls, Finset.mem_filter] at hs ⊢
      exact ⟨hs.1, by rw [← h1]; exact hs.2.1⟩
    · refine (Finset.card_le_card fun s hs => ?_).trans (hlost (i - 1) (by omega))
      simp only [Ls, Finset.mem_filter] at hs ⊢
      rw [Nat.sub_add_cancel h1]
      exact ⟨hs.1, hs.2.2.resolve_left (by omega), hs.2.1⟩
  -- slots that are marked although their edge does not remain
  let Bd : Finset ℕ := (Finset.range (nn o H)).filter fun s => Mk i s ∧ ¬ St i (dt o H s).1
  have cB : Bd.card ≤ E := by
    have opp : ∀ s ∈ Bd, ∃ s' < nn o H, (dt o H s').1 = (dt o H s).1 ∧ ¬ Mk i s' := by
      intro s hs
      have h1 := (Finset.mem_filter.1 hs).2.2
      simp only [St] at h1
      push Not at h1
      exact h1
    choose! g g1 g2 g3 using opp
    refine (Finset.card_le_card_of_injOn g (fun s hs => ?_) ?_).trans (hlone i him)
    · have hs' := Finset.mem_filter.1 hs
      exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_range.2 (g1 s hs), g3 s hs, s,
        Finset.mem_range.1 hs'.1, (g2 s hs).symm, hs'.2.1⟩)
    · intro s hs s' hs' e
      have a := Finset.mem_filter.1 (Finset.mem_coe.1 hs)
      have b := Finset.mem_filter.1 (Finset.mem_coe.1 hs')
      have ne : s ≠ g s := fun h1 => g3 s hs (h1 ▸ a.2.1)
      have ne' : s' ≠ g s := fun h1 => g3 s' hs' (by rw [← e, ← h1]; exact b.2.1)
      have := two_slots (o := o) (H := H) (s := s) (s' := g s) (s'' := s')
        (Finset.mem_range.1 a.1) (g1 s hs) (Finset.mem_range.1 b.1) (g2 s hs).symm
        (by rw [e, g2 s' hs']) ne
      rcases this with h1 | h1
      · exact h1.symm
      · exact absurd h1 ne'
  have cC : Ch.card ≤ D + 2 * E := by
    have hsub : Ch ⊆ ((Finset.range (nn o H)).filter fun s => ¬ (Mk i s ↔ Mk i (s + 1))) ∪
        (Bd ∪ Bd.image fun s => s - 1) := by
      intro s hs
      obtain ⟨h1, h2, h3⟩ := Finset.mem_filter.1 hs
      by_contra hcon
      simp only [Finset.mem_union, not_or] at hcon
      obtain ⟨n1, n2, n3⟩ := hcon
      have st : ∀ s, s < nn o H → s ∉ Bd → (St i (dt o H s).1 ↔ Mk i s) := by
        intro s hs hB
        refine ⟨fun h => h s hs rfl, fun h => ?_⟩
        by_contra h'
        exact hB (Finset.mem_filter.2 ⟨Finset.mem_range.2 hs, h, h'⟩)
      have n4 : s + 1 ∉ Bd := fun h => n3 (Finset.mem_image.2 ⟨s + 1, h, by simp⟩)
      rw [st s (by omega) n2, st (s + 1) h2 n4] at h3
      exact n1 (Finset.mem_filter.2 ⟨h1, h3⟩)
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 := Finset.card_union_le Bd (Bd.image fun s => s - 1)
    have h3 : (Bd.image fun s => s - 1).card ≤ _ := Finset.card_image_le
    have h4 := hchange i him
    omega
  have h1 := (Finset.card_le_card fun u hu => (cover u hu).2).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le (Ls.image fun s => (dt o H s).1.tail)
    (Ch.image fun s => cor o H (s + 1))
  have h3 : (Ls.image fun s => (dt o H s).1).card ≤ _ := Finset.card_image_le
  have h4 : (Ls.image fun s => (dt o H s).1.tail).card ≤ _ := Finset.card_image_le
  have h5 : (Ch.image fun s => cor o H (s + 1)).card ≤ _ := Finset.card_image_le
  omega

/-- **The tree argument.** If the geometry supplies tours, the word problem is not ET0L. -/
theorem treeArgument : TreeArgument := by
  classical
  intro G _ k φ hφ hT ⟨k', Γ, hΓ⟩
  set q := Fintype.card (Fin k ⊕ Fin k') with hq
  obtain ⟨B, hB⟩ := exists_layers Γ
  obtain ⟨K, hK⟩ : ∃ K, K = 48 * q + 1 := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 2 * (q + 1 + 2 * K) + 1 := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = 2 * B + 2 * (B * (24 * q)) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h, h = 2 * C + 2 * (24 * q) + 2 * (50 * q) := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = 2 * h + 1 := ⟨_, rfl⟩
  obtain ⟨F, hF⟩ := hT H P (rk H) (rk_inj H)
  obtain ⟨t, ht⟩ := F.near (max (F.R (lmax H)) (F.T (lmax H + 1)))
  obtain ⟨n₀, hn₀⟩ := hF t
  obtain ⟨n₁, hn₁⟩ := exists_free_choice (F := F) (Γ := Γ) hφ (2 * F.R (lmax H)) K (by omega)
  obtain ⟨n, hn, hle⟩ := F.scales_infinite.exists_gt (max n₀ n₁)
  obtain ⟨x, hx⟩ := hn₁ n hn ((le_max_right _ _).trans hle.le)
  obtain ⟨τ, hτ⟩ := hn₀ n hn ((le_max_left _ _).trans hle.le) x
  have hno : NoEq Γ F x K := hx
  have hW : τ.word ∈ Γ.language := by
    rw [hΓ]
    have h1 := τ.PT_last
    unfold Tour.PT at h1
    rw [List.take_length] at h1
    exact mul_left_cancel (h1.trans (by simp [eval]))
  obtain ⟨m, lay, hlay, hlen, href, hlast⟩ := hB τ.word hW
  have hrad : Radius F n t := ht n hn
  have hwide : ∀ i ≤ m, (wides τ (lay i)).card ≤ 24 * q := fun i hi =>
    let ⟨_, hL⟩ := hlay i hi
    wides_card hφ hτ hrad hn hΓ hL (by omega) hno
  refine no_gradual (o := τ.o) (h := h) (m := m) (C := C) (D := 2 * (24 * q)) (E := 50 * q)
    (fun i s => Marked τ (lay i) s) hH hh.ge ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨_, hL⟩ := hlay 0 (Nat.zero_le _)
    have := unmarked_card (τ := τ) hL.segs
    refine this.trans ?_
    omega
  · intro i hi s hs; exact marked_anti (href i hi) hs
  · intro i hi
    have h1 := lost_card (τ := τ) (href i hi)
    have h2 := Nat.mul_le_mul_left B (hwide i hi.le)
    refine h1.trans ?_
    omega
  · rintro s ⟨y, h1, h2, h3, h4⟩
    have h5 := hlast y h1
    have := τ.so_mono (r := y.2.2 - 1) (r' := y.2.1) (by omega)
    omega
  · intro i hi
    refine (change_card (τ := τ) (L := lay i)).trans ?_
    have := hwide i hi; omega
  · intro i hi
    obtain ⟨_, hL⟩ := hlay i hi
    refine (Finset.card_le_card fun s hs => ?_).trans (lone_card hφ hτ hrad hn hΓ hL (hK ▸ hno))
    simp only [Finset.mem_filter] at hs ⊢; exact hs

end Et0l

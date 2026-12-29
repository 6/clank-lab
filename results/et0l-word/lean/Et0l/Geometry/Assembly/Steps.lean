import Et0l.Geometry.Assembly.Main

/-!
# The ends of the edges and the stages as separate statements

`endBounds` is Lemma H.2 of the paper and `stages` is Lemma K.1. Both treat Case A and Case B together.
They only put together what `Assembly.Main` uses.
-/

namespace Et0l.Assembly

open Et0l.Families Et0l.Edge Et0l.Junction

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G}

/-- The subgroups of the stages. In Case A the subgroup is `G`. In Case B it is undistorted and not
virtually free. -/
def StageSub (φ : Fin k → G) (K : Subgroup G) : Prop :=
  (OneEnded φ ∧ ¬ Group.IsVirtuallyNilpotent G ∧ K = ⊤) ∨
    (NoOneEnded G ∧ Undist φ K ∧ ¬ VirtuallyFree K)

theorem supplies_mono {𝓗 𝓗' : Subgroup G → Prop} (h : ∀ K, 𝓗 K → 𝓗' K) {H : Subgroup G}
    {Δ₀ T d : ℕ} (hS : Supplies φ 𝓗 H Δ₀ T d) : Supplies φ 𝓗' H Δ₀ T d := by
  obtain ⟨H', h1, h2, h3⟩ := hS
  exact ⟨H', h1, h _ h2, h3⟩

theorem supplies (hT : CaseB.TightCutsInput) (hB : CaseB.BottleneckInput) (hφ : IsSymmGen φ)
    {H : Subgroup G} (hH : StageSub φ H) (Δ₀ T d : ℕ) (h1 : 1 ≤ T) (h2 : 1 ≤ d) (h3 : d ≤ 3) :
    Supplies φ (StageSub φ) H Δ₀ T d := by
  rcases hH with ⟨h4, h5, rfl⟩ | ⟨h4, h5, h6⟩
  · exact supplies_mono (fun K hK => .inl ⟨h4, h5, hK⟩)
      (JunctionA.statement G k φ hφ h4 h5 Δ₀ T d h1 h2 h3)
  · exact supplies_mono (fun K hK => .inr ⟨h4, hK⟩)
      (junctionB hT hB G k φ hφ h4 H h5 h6 Δ₀ T d h1 h2 h3)

/-- The ends of the edges at a vertex of degree `d` with the width `T`. The subgroup `H` and the
number `Δ₀` come from the earlier stages. First a subgroup `H'` and the steps `st` are chosen, then
`K` families with these steps, the members `b j` of the list `F` of all families. Then there are ends
`E j` with the properties (a), (c) and (d) of the lemma, with constants that depend neither on the
scale `n` nor on the word `x` nor on the position `i` of the anchor. The last part is (b). -/
theorem endBounds (hT : CaseB.TightCutsInput) (hB : CaseB.BottleneckInput) (hφ : IsSymmGen φ)
    {H : Subgroup G} (hH : StageSub φ H) (Δ₀ : ℕ) {T d : ℕ} (h1 : 1 ≤ T) (h2 : 1 ≤ d) (h3 : d ≤ 3) :
    ∃ H' ≤ H, StageSub φ H' ∧ ∃ (a K : ℕ) (st : Fin a → G), Allowed φ st ∧
    ∀ (P M : ℕ) (F : Fin M → Families.Fam G P) (N : Set ℕ), N.Infinite → Good φ F N →
    ∀ (b : Fin K → Fin M), Function.Injective b →
    ∀ (w : Fin K → (n : ℕ) → Fin (n ^ P) → ℕ → Fin a) (ω : Fin K → ℕ → Fin a),
      (∀ j, F (b j) = ⟨a, st, w j⟩) →
      (∀ j r, ∃ n₀, ∀ n ∈ N, n₀ ≤ n → ∀ x, ∀ i < r, w j n x i = ω j i) →
    d ≤ K ∧ ∃ E : Fin K → EndFam φ,
      (∀ j, (E j).H = H' ∧ (E j).β.s = 1000 * T ∧ Δ₀ ≤ (E j).β.Δ) ∧
      (∀ j i, ∀ n ∈ N, ∀ x, IsHalf φ (E j).H (E j).β ((E j).L i) ((E j).D i) n ((F (b j)).U n x)) ∧
      (∀ j, ∃ (c p q : ℕ) (f : ℕ → ℕ), ∀ i,
        (∀ x t, {g | g ∈ (E j).L i ∧ dst φ x g ≤ t}.encard ≤ (c * (t + 1) ^ p : ℕ)) ∧
        (∀ n ∈ N, ∀ x g t, {m | m ≤ n ∧ dst φ g ((F (b j)).U n x m) ≤ t}.encard ≤
          (c * (t + 1) ^ p : ℕ)) ∧
        (∀ n ∈ N, ∀ x, ∀ m ≤ n, ∀ t, ∀ g ∈ (E j).L i, dst φ g ((F (b j)).U n x m) ≤ t → m ≤ f t) ∧
        ∀ x, ∃ g ∈ H', g ∈ (E j).L i ∧ (E j).β.Δ < dst φ x g ∧
          Link (cay φ) {g' | g' ∈ (E j).L i ∧ dst φ 1 g' ≤ q} 1 g ∧
          ∃ s, ∃ g₁ ∈ (E j).D i s,
            Link (cay φ) {g' | g' ∈ (E j).L i ∧ 4000 * (E j).β.s < dst φ x g'} g g₁) ∧
      ∃ κ : ℕ → ℕ, ∀ c c', c ≠ c' → ∀ n ∈ N, ∀ x x' (y y' : G),
        y * (F c).U n x n = y' * (F c').U n x' n → ∀ t, ∀ i ≤ n, ∀ i' ≤ n,
          dst φ (y * (F c).U n x i) (y' * (F c').U n x' i') ≤ t → (n - i) + (n - i') ≤ κ t := by
  obtain ⟨H', h4, h5, a, K, st, h6, h7⟩ := supplies hT hB hφ hH Δ₀ T d h1 h2 h3
  refine ⟨H', h4, h5, a, K, st, h6, fun P M F N hN hF b hb w ω hw hω => ?_⟩
  obtain ⟨E, h8, h9, h10⟩ := h7 P M F N hN hF b hb w ω hw hω
  refine ⟨?_, E, h8, h9, fun j => ⟨(E j).β.c, (E j).β.e, (E j).β.q, (E j).β.far, fun i => ?_⟩,
    exists_kappa hF⟩
  · obtain ⟨c, -, -, -, hc, -⟩ := h10 (fun _ => 0) (fun _ => 0) fun j => (E j).ne.some
    simpa using Fintype.card_le_of_injective c hc
  · have hE := (E j).isEnd i
    refine ⟨hE.poly, fun n hn x => (h9 j i n hn x).poly,
      fun n hn x m hm t g hg h => (h9 j i n hn x).far t m hm g hg h, fun x => ?_⟩
    obtain ⟨g, h11, h12, h13, s, g₁, h14, h15⟩ := hE.clear x
    exact ⟨g, (h8 j).1 ▸ h11, h12.right.1, h13, h12, s, g₁, h14, h15⟩

/-- The stages. `ml`, `Rl` and `i₀` are the numbers and positions of Proposition H.1. The structure
`Inv` for `j + 1` holds what is known after stage `j`: (i) is its parts `vtx`, `Rl_le` and `idx_inj`,
and (ii) is its part `edge`. (iii) is `Inter`. -/
theorem stages (hrushovski : DoublingInput) (H : Routing.TwoPathsInput)
    (hT : CaseB.TightCutsInput) (hB : CaseB.BottleneckInput) (hφ : IsSymmGen φ)
    (hG : (OneEnded φ ∧ ¬ Group.IsVirtuallyNilpotent G) ∨ (¬ VirtuallyFree G ∧ NoOneEnded G))
    {h : ℕ} (hH : 1 ≤ h) {rank : Vtx → ℕ} (hr : Function.Injective rank) (P : ℕ) :
    ∃ (ml Rl : EndFam φ → ℕ) (i₀ : ∀ E : EndFam φ, E.ι), EdgeOK φ ml Rl i₀ ∧
      ∀ j, ∃ S : Dat φ P, Inv (StageSub φ) ml Rl i₀ h rank S (j + 1) ∧
        ∀ i ≤ j, Inter h rank S i := by
  obtain ⟨ml, Rl, i₀, hE⟩ := Edge.goal H G k φ hφ
  refine ⟨ml, Rl, i₀, hE, fun j => ?_⟩
  have h0 : StageSub φ (⊤ : Subgroup G) := by
    rcases hG with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact .inl ⟨h1, h2, rfl⟩
    · exact .inr ⟨h2, undist_top hφ, fun h3 => h1 (CaseB.vf_of_equiv Subgroup.topEquiv h3)⟩
  obtain ⟨S, h1, h2⟩ := exists_stages (P := P) hφ (propositionB1 hrushovski).1
    (propositionB1 hrushovski).2 hE h0 (fun K hK Δ₀ T d => supplies hT hB hφ hK Δ₀ T d) hH hr (j + 1)
  exact ⟨S, h1, fun i hi => h2 i (Nat.lt_succ_of_le hi)⟩

end Et0l.Assembly

/-- info: 'Et0l.Assembly.endBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Et0l.Assembly.endBounds

/-- info: 'Et0l.Assembly.stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Et0l.Assembly.stages

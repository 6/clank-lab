import Et0l.Geometry.Assembly.Pairs

/-!
# The state after the first stages

`Dat` holds everything chosen so far, and `Inv` what is known about it when all vertices of rank less
than `j` have been treated. Later stages add families, thin out the scales and enlarge the numbers
`T i`, `R i` that have not been used yet.
-/

namespace Et0l.Assembly

open Et0l.Families Et0l.Edge

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G} {P : ℕ}

/-! ## Families -/

/-- Finitely many families at a common infinite set of scales. -/
structure Core (φ : Fin k → G) (M : ℕ) (F : ℕ → Fam G P) (N : Set ℕ) : Prop where
  inf : N.Infinite
  sc : N ⊆ Set.range scale
  good : Good φ (fun i : Fin M => F i) N
  inj : ∀ i < M, ∀ n ∈ N, Function.Injective fun x => (F i).U n x n

theorem add_fams (hStep : StepStatement) (hφ : IsSymmGen φ) {a : ℕ} {st : Fin a → G}
    (hst : Allowed φ st) (M : ℕ) (F : ℕ → Fam G P) (N : Set ℕ) (h : Core φ M F N) :
    ∀ K, ∃ F' N', Core φ (M + K) F' N' ∧ N' ⊆ N ∧ (∀ i < M, F' i = F i) ∧
      ∀ j < K, ∃ (w : (n : ℕ) → Fin (n ^ P) → ℕ → Fin a) (ω : ℕ → Fin a),
        F' (M + j) = ⟨a, st, w⟩ ∧ ∀ r, ∃ n₀, ∀ n ∈ N', n₀ ≤ n → ∀ x, ∀ i < r, w n x i = ω i
  | 0 => ⟨F, N, h, subset_rfl, fun _ _ => rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | K + 1 => by
    obtain ⟨F₁, N₁, h1, h2, h3, h4⟩ := add_fams hStep hφ hst M F N h K
    obtain ⟨w, N₂, h5, h6, h7, h8, ω, h9⟩ :=
      hStep G k φ hφ P (M + K) _ N₁ h1.inf h1.sc h1.good a st hst
    have old : ∀ i < M + K, Function.update F₁ (M + K) ⟨a, st, w⟩ i = F₁ i := fun i hi =>
      Function.update_of_ne hi.ne _ _
    refine ⟨Function.update F₁ (M + K) ⟨a, st, w⟩, N₂, ⟨h5, h6.trans h1.sc, ?_, ?_⟩, h6.trans h2,
      fun i hi => (old i (by omega)).trans (h3 i hi), fun j hj => ?_⟩
    · convert h7 using 1
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simp only [Fin.val_castSucc, Fin.snoc_castSucc]
        exact old i i.2
    · intro i hi n hn
      rcases Nat.lt_succ_iff_lt_or_eq.1 (show i < (M + K) + 1 from hi) with h10 | rfl
      · rw [old i h10]; exact h1.inj i h10 n (h6 hn)
      · rw [Function.update_self]; exact h8 n hn
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h10 | rfl
      · obtain ⟨w', ω', h11, h12⟩ := h4 j h10
        refine ⟨w', ω', (old _ (by omega)).trans h11, fun r => ?_⟩
        obtain ⟨n₀, h13⟩ := h12 r
        exact ⟨n₀, fun n hn => h13 n (h6 hn)⟩
      · exact ⟨w, ω, Function.update_self _ _ _, h9⟩

/-! ## The state -/

structure Dat (φ : Fin k → G) (P : ℕ) where
  /-- number of the families -/
  M : ℕ
  F : ℕ → Fam G P
  /-- the scales that are left -/
  N : Set ℕ
  /-- the family of a port -/
  idx : Port → ℕ
  /-- the anchors -/
  a : Port → G
  /-- the ends of the edges and the terminals -/
  E : Port → EndFam φ
  D : Port → Bool → Set G
  T : ℕ → ℕ
  R : ℕ → ℕ
  /-- the last subgroup and radius -/
  K : Subgroup G
  Δ : ℕ

/-- The port has been treated before stage `j`. -/
def Dn (H : ℕ) (rank : Vtx → ℕ) (j : ℕ) (p : Port) : Prop := IsEdge H p.1 ∧ rank p.vtx < j

/-- the words of a port -/
def Dat.U (S : Dat φ P) (p : Port) (n : ℕ) (x : Fin (n ^ P)) (i : ℕ) : G := (S.F (S.idx p)).U n x i

/-- `ml`, `Rl` and `i₀` are the numbers and members of `Edge.Statement`. -/
structure Inv (𝓗 : Subgroup G → Prop) (ml Rl : EndFam φ → ℕ) (i₀ : ∀ E : EndFam φ, E.ι) (H : ℕ)
    (rank : Vtx → ℕ) (S : Dat φ P) (j : ℕ) : Prop where
  core : Core φ S.M S.F S.N
  idx_lt : ∀ p, S.idx p < S.M
  T_mono : StrictMono S.T
  T_pos : 1 ≤ S.T 0
  R_mono : Monotone S.R
  R_const : ∀ i, j ≤ i + 1 → S.R i = S.R j
  good : 𝓗 S.K
  idx_inj : ∀ p q, Dn H rank j p → Dn H rank j q → S.idx p = S.idx q → p = q
  s_eq : ∀ p, Dn H rank j p → (S.E p).β.s = 1000 * S.T (rank p.vtx)
  Δ_le : ∀ p, Dn H rank j p → (S.E p).β.Δ ≤ S.Δ
  K_le : ∀ p, Dn H rank j p → S.K ≤ (S.E p).H
  Rl_le : ∀ p, Dn H rank j p → Rl (S.E p) ≤ S.R (rank p.vtx)
  half : ∀ p, Dn H rank j p → ∃ i, (S.E p).Agree (i₀ (S.E p)) (ml (S.E p)) i ∧ S.D p = (S.E p).D i ∧
    ∀ n ∈ S.N, ∀ x, IsHalf φ (S.E p).H (S.E p).β ((S.E p).L i) ((S.E p).D i) n
      ((S.F (S.idx p)).U n x)
  vtx : ∀ v : Vtx, v.length ≤ H → rank v < j → ∃ Q, 2 * Q ≤ S.R (rank v) ∧
    (∀ p : Port, IsEdge H p.1 → p.vtx = v → wlen φ (S.a p) ≤ Q) ∧
    JOK φ (deg H v) (S.T (rank v)) Q S.N (fun i => Rl (S.E (prt v i))) (fun i => S.D (prt v i))
      (fun i => S.a (prt v i)) fun i => S.F (S.idx (prt v i))
  edge : ∀ c, IsEdge H c → (∀ s, rank (Port.vtx (c, s)) < j) →
    ∃ Rg ≤ S.R (max (rank c) (rank c.tail)), EOK φ S.N Rg (1000 * S.T (min (rank c) (rank c.tail)))
      (fun s => 1000 * S.T (rank (Port.vtx (c, s)))) (fun s => Rl (S.E (c, s)))
      (fun s => S.D (c, s)) fun s => S.F (S.idx (c, s))

/-- The condition `inter` of `Families` for one stage. -/
def Inter (H : ℕ) (rank : Vtx → ℕ) (S : Dat φ P) (j : ℕ) : Prop :=
  ∀ n ∈ S.N, ∀ ps qs : List Port, ∀ z,
    (∀ p ∈ ps ++ qs, IsEdge H p.1 ∧ rank p.vtx ≤ j) → (ps ++ qs).Nodup → Et0l.SameSide S.idx ps qs →
    Et0l.IsProd φ (fun p => {t | ∃ x, ∃ i ≤ n, ∃ i' ≤ n, t = (S.U p n x i)⁻¹ * S.U p n x i'})
      (2 * S.R j) ps z →
    Et0l.IsProd φ (fun p => {t | ∃ x, ∃ i ≤ n, ∃ i' ≤ n, t = (S.U p n x i)⁻¹ * S.U p n x i'})
      (2 * S.R j) qs z →
    wlen φ z < S.T (j + 1)

variable {𝓗 : Subgroup G → Prop} {ml Rl : EndFam φ → ℕ} {i₀ : ∀ E : EndFam φ, E.ι} {H : ℕ}
  {rank : Vtx → ℕ} {S : Dat φ P} {j : ℕ}

/-- A stage without a vertex. -/
theorem Inv.skip (h : Inv 𝓗 ml Rl i₀ H rank S j) (hj : ∀ v : Vtx, v.length ≤ H → rank v ≠ j) :
    Inv 𝓗 ml Rl i₀ H rank S (j + 1) := by
  have hv : ∀ v : Vtx, v.length ≤ H → rank v < j + 1 → rank v < j := fun v h1 h2 => by
    have := hj v h1; omega
  have hp : ∀ p, Dn H rank (j + 1) p → Dn H rank j p := fun p h1 =>
    ⟨h1.1, hv _ (by
      have := h1.1.2; unfold Port.vtx; split_ifs
      · exact this
      · simp; omega) h1.2⟩
  have hR := h.R_const j (by omega)
  exact
  { core := h.core
    idx_lt := h.idx_lt
    T_mono := h.T_mono
    T_pos := h.T_pos
    R_mono := h.R_mono
    R_const := fun i hi => (h.R_const i (by omega)).trans (h.R_const (j + 1) (by omega)).symm
    good := h.good
    idx_inj := fun p q h1 h2 => h.idx_inj p q (hp p h1) (hp q h2)
    s_eq := fun p h1 => h.s_eq p (hp p h1)
    Δ_le := fun p h1 => h.Δ_le p (hp p h1)
    K_le := fun p h1 => h.K_le p (hp p h1)
    Rl_le := fun p h1 => h.Rl_le p (hp p h1)
    half := fun p h1 => h.half p (hp p h1)
    vtx := fun v h1 h2 => h.vtx v h1 (hv v h1 h2)
    edge := fun c h1 h2 => h.edge c h1 fun s => (hp (c, s) ⟨h1, h2 s⟩).2 }

/-! ## The next width -/

theorem prod_of_ports {f : Port → ℕ} (hf : ∀ p, f p < S.M) (hfS : ∀ p, f p = S.idx p) {n ρ : ℕ}
    (hn : n ∈ S.N) {ps : List Port} {z : G}
    (h : Et0l.IsProd φ (fun p => {t | ∃ x, ∃ i ≤ n, ∃ i' ≤ n,
      t = (S.U p n x i)⁻¹ * S.U p n x i'}) ρ ps z) :
    (ps.length = 1 ∨ ps.length = 2) ∧
    ∃ s, Families.IsProd φ (fun i : Fin S.M => S.F i) S.N ρ (ps.map fun p => ⟨f p, hf p⟩) s z := by
  have term : ∀ p, ∀ t ∈ {t | ∃ x, ∃ i ≤ n, ∃ i' ≤ n, t = (S.U p n x i)⁻¹ * S.U p n x i'},
      ∃ s, (S.F (f p)).Term S.N s t := by
    rintro p t ⟨x, i, hi, i', hi', rfl⟩
    rw [hfS]
    rcases le_total i i' with h1 | h1
    · exact ⟨i' - i, n, hn, x, i, i', h1, hi', rfl, Or.inl rfl⟩
    · exact ⟨i - i', n, hn, x, i', i, h1, hi, rfl, Or.inr rfl⟩
  match ps, h with
  | [p], ⟨b₀, b₁, t, h1, h2, h3, h4⟩ =>
    obtain ⟨s, h5⟩ := term p t h3
    exact ⟨Or.inl rfl, s, b₀, t, b₁, s, 0, h1, h5, ⟨rfl, h2⟩, by simp, h4⟩
  | [p, q], ⟨b₀, b₁, b₂, t, t', h1, h2, h3, h4, h5, h6⟩ =>
    obtain ⟨s, h7⟩ := term p t h4
    obtain ⟨s', h8⟩ := term q t' h5
    exact ⟨Or.inr rfl, max s s', b₀, t, b₁ * t' * b₂, s, s', h1, h7,
      ⟨b₁, t', b₂, s', 0, h2, h8, ⟨rfl, h3⟩, by simp, rfl⟩, rfl, by rw [h6]; group⟩

/-- The number `T (j + 1)` can be chosen so large that `Inter` holds at the stage `j`. -/
theorem Inv.widen (hFin : FiniteStatement) (hφ : IsSymmGen φ)
    (h : Inv 𝓗 ml Rl i₀ H rank S (j + 1)) (hi : ∀ i < j, Inter H rank S i) :
    ∃ S' : Dat φ P, Inv 𝓗 ml Rl i₀ H rank S' (j + 1) ∧ ∀ i < j + 1, Inter H rank S' i := by
  classical
  -- a bound for all pairs of lists
  have one : ∀ l l' : List (Fin S.M), ∃ W, (l ++ l').Nodup → Families.SameSide l l' →
      ∀ s s' g, Families.IsProd φ (fun i : Fin S.M => S.F i) S.N (2 * S.R j) l s g →
        Families.IsProd φ (fun i : Fin S.M => S.F i) S.N (2 * S.R j) l' s' g → wlen φ g ≤ W := fun l l' => by
    by_cases hl : (l ++ l').Nodup ∧ Families.SameSide l l'
    · obtain ⟨W, hW⟩ := ((hFin G k φ hφ P S.M _ S.N h.core.good l l' hl.1 hl.2 (2 * S.R j)).image
        (wlen φ)).bddAbove
      exact ⟨W, fun _ _ s s' g h1 h2 => hW ⟨g, ⟨s, s', h1, h2⟩, rfl⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hl⟩
  choose W hW using one
  obtain ⟨B, hB⟩ := (((List.finite_length_le (Fin S.M) 2).prod
    (List.finite_length_le (Fin S.M) 2)).image fun p => W p.1 p.2).bddAbove
  let T' : ℕ → ℕ := fun i => if i ≤ j then S.T i else S.T i + (B + 1)
  have hT : ∀ i ≤ j, T' i = S.T i := fun i hi => ite_eq_left hi
  have hT' : ∀ i, j < i → T' i = S.T i + (B + 1) := fun i hi => ite_eq_right (by omega)
  have hrk : ∀ v : Vtx, rank v < j + 1 → T' (rank v) = S.T (rank v) := fun v hv => hT _ (by omega)
  refine ⟨{ S with T := T' }, ?_, fun i hij n hn ps qs z h1 h2 h3 h4 h5 => ?_⟩
  · exact
    { core := h.core
      idx_lt := h.idx_lt
      T_mono := fun i i' hii => by
        have := h.T_mono hii
        change T' i < T' i'
        simp only [T']
        split_ifs <;> omega
      T_pos := by change 1 ≤ T' 0; rw [hT 0 (Nat.zero_le _)]; exact h.T_pos
      R_mono := h.R_mono
      R_const := h.R_const
      good := h.good
      idx_inj := h.idx_inj
      s_eq := fun p h1 => by change _ = 1000 * T' _; rw [hrk _ h1.2]; exact h.s_eq p h1
      Δ_le := h.Δ_le
      K_le := h.K_le
      Rl_le := h.Rl_le
      half := h.half
      vtx := fun v h1 h2 => by
        obtain ⟨Q, h3, h4, h5⟩ := h.vtx v h1 h2
        refine ⟨Q, h3, h4, ?_⟩
        change JOK φ _ (T' _) _ _ _ _ _ _
        rw [hrk _ h2]; exact h5
      edge := fun c h1 h2 => by
        obtain ⟨Rg, h3, h4⟩ := h.edge c h1 h2
        have h5 : min (rank c) (rank c.tail) ≤ j := by
          have h6 := h2 true
          have h7 : Port.vtx (c, true) = c := rfl
          rw [h7] at h6
          omega
        refine ⟨Rg, h3, ?_⟩
        change EOK φ _ _ (1000 * T' _) (fun s => 1000 * T' _) _ _ _
        rw [hT _ h5]
        simp only [hrk _ (h2 _)]
        exact h4 }
  · rcases Nat.lt_succ_iff_lt_or_eq.1 hij with h6 | rfl
    · have h7 := hi i h6 n hn ps qs z h1 h2 h3 h4 h5
      change _ < T' (i + 1)
      rw [hT _ (by omega)]
      exact h7
    · change _ < T' (i + 1)
      rw [hT' _ (by omega)]
      obtain ⟨l1, s, h7⟩ := prod_of_ports (S := S) h.idx_lt (fun _ => rfl) hn h4
      obtain ⟨l2, s', h8⟩ := prod_of_ports (S := S) h.idx_lt (fun _ => rfl) hn h5
      have h9 := hW _ _ (by
          rw [← List.map_append]
          refine List.Nodup.map_on (fun p hp q hq hpq => ?_) h2
          exact h.idx_inj p q ⟨(h1 p hp).1, Nat.lt_succ_of_le (h1 p hp).2⟩
            ⟨(h1 q hq).1, Nat.lt_succ_of_le (h1 q hq).2⟩ (congrArg Fin.val hpq)) (by
          match ps, qs, l1, l2 with
          | [_], [_], _, _ => trivial
          | [_], [_, _], _, _ => trivial
          | [_, _], [_], _, _ => trivial
          | [_, _], [_, _], _, _ => exact h3) s s' z h7 h8
      have h10 := hB ⟨(ps.map fun p => (⟨S.idx p, h.idx_lt p⟩ : Fin S.M),
        qs.map fun p => (⟨S.idx p, h.idx_lt p⟩ : Fin S.M)),
        ⟨by simp only [Set.mem_ofPred_eq, List.length_map]; omega,
          by simp only [Set.mem_ofPred_eq, List.length_map]; omega⟩, rfl⟩
      simp only at h10
      omega

end Et0l.Assembly

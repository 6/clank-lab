import Et0l.Geometry.Assembly.Glue
import Et0l.Geometry.Assembly.Stage
import Et0l.Geometry.CaseB.Main
import Et0l.Geometry.Edge.Main
import Et0l.Geometry.Families.Main
import Et0l.Geometry.JunctionA.Main
import Et0l.Geometry.JunctionB.Main
import Et0l.Reduction

/-!
# From the pieces to tours

The stages are carried out in the order of the ranks. The result is the structure `Families`, and
`glue` gives the tours. This derives Proposition 2.2 from the statements on families, edges and
junctions. The last theorem is Theorem 1.1, from four published theorems.
-/

namespace Et0l.Assembly

open Et0l.Families Et0l.Edge Et0l.Junction

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G} {P : ℕ} {𝓗 : Subgroup G → Prop}
  {ml Rl : EndFam φ → ℕ} {i₀ : ∀ E : EndFam φ, E.ι} {H : ℕ} {rank : Vtx → ℕ} {S : Dat φ P} {j : ℕ}

/-- The first state. One set of families is added that belongs to no port. -/
theorem exists_start (hφ : IsSymmGen φ) (hStep : StepStatement) {K₀ : Subgroup G} (hK₀ : 𝓗 K₀)
    (hSup : ∀ K, 𝓗 K → ∀ Δ₀ T d, 1 ≤ T → 1 ≤ d → d ≤ 3 → Supplies φ 𝓗 K Δ₀ T d) (H : ℕ)
    (rank : Vtx → ℕ) : ∃ S : Dat φ P, Inv 𝓗 ml Rl i₀ H rank S 0 := by
  obtain ⟨K', -, hK', a, K, st, hst, hS⟩ := hSup K₀ hK₀ 0 1 1 le_rfl le_rfl (by omega)
  obtain ⟨F', N', hF', -, -, hnew⟩ := add_fams (P := P) hStep hφ hst 0
    (fun _ => ⟨1, fun _ => 1, fun _ _ _ => 0⟩) (Set.range scale)
    ⟨Set.infinite_range_of_injective scale_strictMono.injective, subset_rfl, good_nil _ _ _,
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩ K
  choose w ω hw hω using hnew
  obtain ⟨E, -, -, hE⟩ := hS P (0 + K) (fun i => F' i) N' hF'.inf hF'.good
    (fun i => ⟨0 + i, by omega⟩) (fun i i' hii => by
      have := congrArg Fin.val hii; simp only at this; exact Fin.ext (by omega))
    (fun i => w i i.2) (fun i => ω i i.2) (fun i => hw i i.2) fun i => hω i i.2
  obtain ⟨c, -⟩ := hE (fun _ => 0) (fun _ => 0) fun i => i₀ (E i)
  have no : ∀ p, ¬ Dn H rank 0 p := fun p hp => absurd hp.2 (Nat.not_lt_zero _)
  refine ⟨⟨0 + K, F', N', fun _ => 0, fun _ => 1, fun _ => E (c 0), fun _ _ => ∅, fun i => i + 1,
    fun _ => 0, K', 0⟩, ?_⟩
  exact
  { core := hF'
    idx_lt := fun _ => by have := (c 0).2; change 0 < 0 + K; omega
    T_mono := fun i i' h => Nat.succ_lt_succ h
    T_pos := le_rfl
    R_mono := fun _ _ _ => le_rfl
    R_const := fun _ _ => rfl
    good := hK'
    idx_inj := fun p _ hp => absurd hp (no p)
    s_eq := fun p hp => absurd hp (no p)
    Δ_le := fun p hp => absurd hp (no p)
    K_le := fun p hp => absurd hp (no p)
    Rl_le := fun p hp => absurd hp (no p)
    half := fun p hp => absurd hp (no p)
    vtx := fun _ _ h => absurd h (Nat.not_lt_zero _)
    edge := fun _ _ h => absurd (h true) (Nat.not_lt_zero _) }

theorem exists_stages (hφ : IsSymmGen φ) (hStep : StepStatement) (hFin : FiniteStatement)
    (hE : EdgeOK φ ml Rl i₀) {K₀ : Subgroup G} (hK₀ : 𝓗 K₀)
    (hSup : ∀ K, 𝓗 K → ∀ Δ₀ T d, 1 ≤ T → 1 ≤ d → d ≤ 3 → Supplies φ 𝓗 K Δ₀ T d) (hH : 1 ≤ H)
    (hr : Function.Injective rank) :
    ∀ j, ∃ S : Dat φ P, Inv 𝓗 ml Rl i₀ H rank S j ∧ ∀ i < j, Inter H rank S i
  | 0 => by
    obtain ⟨S, hS⟩ := exists_start (P := P) (ml := ml) (Rl := Rl) (i₀ := i₀) hφ hStep hK₀ hSup H rank
    exact ⟨S, hS, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | j + 1 => by
    obtain ⟨S, h1, h2⟩ := exists_stages hφ hStep hFin hE hK₀ hSup hH hr j
    by_cases hj : ∃ v : Vtx, v.length ≤ H ∧ rank v = j
    · obtain ⟨v, hv, hj⟩ := hj
      obtain ⟨S', h3, h4⟩ := h1.stage hφ hH hr hStep hE hSup h2 hv hj
      exact h3.widen hFin hφ h4
    · exact (h1.skip fun v hv h3 => hj ⟨v, hv, h3⟩).widen hFin hφ h2

/-- The structure `Families` from a state. -/
def toFam (hφ : IsSymmGen φ) (S : Dat φ P) (hF : Core φ S.M S.F S.N) (hidx : ∀ p, S.idx p < S.M)
    (hT : StrictMono S.T) (hR : Monotone S.R)
    (ha : ∀ p : Port, IsEdge H p.1 → wlen φ (S.a p) ≤ S.R (rank p.vtx))
    (hinj : ∀ p q : Port, IsEdge H p.1 → IsEdge H q.1 → S.idx p = S.idx q → p = q)
    (hI : ∀ j, Inter H rank S j) {A : ℕ} (hA : ∀ p : Port, IsEdge H p.1 → wlen φ (S.a p) ≤ A) :
    Et0l.Families φ H P rank where
  a := S.a
  idx := S.idx
  T := S.T
  R := S.R
  scales := S.N
  U := S.U
  scales_infinite := hF.inf
  T_mono := hT
  R_mono := hR
  U_zero p n x := by simp [Dat.U, Fam.U]
  U_inj p n hn := hF.inj _ (hidx p) n hn
  a_le := ha
  inter j n hn ps qs z := hI j n hn ps qs z
  near ρ := by
    obtain ⟨l, hl⟩ := exists_step hφ S.F S.M
    obtain ⟨t, ht⟩ := exists_near hφ hF.good (l := l) (A := A)
      (fun c n _ x i => hl c c.2 n x i) ρ
    refine ⟨t, fun n hn p q hp hq _ hne x x' i hi i' hi' b b' hb hb' h => ?_⟩
    exact ht ⟨_, hidx p⟩ ⟨_, hidx q⟩ (fun h1 => hne (hinj p q hp hq (congrArg Fin.val h1))) n hn x x'
      _ _ (hA p hp) (hA q hq) i hi i' hi' b b' hb hb' h

/-- A group admits tours if it has the families, edges and junctions. -/
theorem hasTours (hφ : IsSymmGen φ) (hk : Nonempty (Fin k)) (hStep : StepStatement)
    (hFin : FiniteStatement) (hEdge : Edge.Statement) {K₀ : Subgroup G} (hK₀ : 𝓗 K₀)
    (hSup : ∀ K, 𝓗 K → ∀ Δ₀ T d, 1 ≤ T → 1 ≤ d → d ≤ 3 → Supplies φ 𝓗 K Δ₀ T d) : HasTours φ := by
  intro H P rank hr
  obtain ⟨ml, Rl, i₀, hE⟩ := hEdge G k φ hφ
  by_cases hH : 1 ≤ H
  swap
  · -- a tree without edges
    obtain rfl : H = 0 := by omega
    have no : ∀ c, ¬ IsEdge 0 c := fun c hc => hc.1 (List.length_eq_zero_iff.1 (Nat.le_zero.1 hc.2))
    obtain ⟨S, h⟩ := exists_start (P := P) (ml := ml) (Rl := Rl) (i₀ := i₀) hφ hStep hK₀ hSup 0 rank
    refine ⟨toFam hφ S h.core h.idx_lt h.T_mono h.R_mono (fun p hp => absurd hp (no _))
      (fun p _ hp => absurd hp (no _)) (fun j n hn ps qs z h1 _ _ h2 => ?_) (A := 0)
      fun p hp => absurd hp (no _), fun t => ⟨0, fun n _ _ x => ?_⟩⟩
    · match ps, h2 with
      | [p], _ => exact absurd (h1 p (by simp)).1 (no _)
      | [p, q], _ => exact absurd (h1 p (by simp)).1 (no _)
    · obtain ⟨r⟩ := hk
      refine ⟨⟨fun _ => true, fun _ => [r, r], fun i => eval φ ((List.range i).flatMap
        fun _ => [r, r]), fun i => ?_, fun _ => le_rfl, rfl⟩, ?_⟩
      · simp [List.range_succ, eval]
      · exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _),
          fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _),
          fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  obtain ⟨J, hJ⟩ := exists_bound H rank
  obtain ⟨S, h, hI⟩ := exists_stages (P := P) hφ hStep hFin hE hK₀ hSup hH hr (J + 1)
  have dn : ∀ p : Port, IsEdge H p.1 → Dn H rank (J + 1) p := fun p hp =>
    ⟨hp, Nat.lt_succ_of_le (hJ _ (vtx_le hp))⟩
  have hv : ∀ v : Vtx, ∃ Q, v.length ≤ H → 2 * Q ≤ S.R (rank v) ∧
      (∀ p : Port, IsEdge H p.1 → p.vtx = v → wlen φ (S.a p) ≤ Q) ∧
      JOK φ (deg H v) (S.T (rank v)) Q S.N (fun i => Rl (S.E (prt v i))) (fun i => S.D (prt v i))
        (fun i => S.a (prt v i)) fun i => S.F (S.idx (prt v i)) := fun v => by
    by_cases h1 : v.length ≤ H
    · obtain ⟨Q, h2⟩ := h.vtx v h1 (Nat.lt_succ_of_le (hJ v h1))
      exact ⟨Q, fun _ => h2⟩
    · exact ⟨0, fun h2 => absurd h2 h1⟩
  choose Q hQ using hv
  have ha : ∀ p : Port, IsEdge H p.1 → wlen φ (S.a p) ≤ Q p.vtx := fun p hp =>
    (hQ _ (vtx_le hp)).2.1 p hp rfl
  have ha' : ∀ p : Port, IsEdge H p.1 → wlen φ (S.a p) ≤ S.R (rank p.vtx) := fun p hp => by
    have := ha p hp
    have := (hQ _ (vtx_le hp)).1
    omega
  have hA : ∀ p : Port, IsEdge H p.1 → wlen φ (S.a p) ≤ S.R J := fun p hp =>
    (ha' p hp).trans (h.R_mono (hJ _ (vtx_le hp)))
  have hinj : ∀ p q : Port, IsEdge H p.1 → IsEdge H q.1 → S.idx p = S.idx q → p = q :=
    fun p q hp hq => h.idx_inj p q (dn p hp) (dn q hq)
  have hI' : ∀ j, Inter H rank S j := fun j => by
    by_cases h1 : j < J + 1
    · exact hI j h1
    · intro n hn ps qs z h2 h3 h4 h5 h6
      rw [h.R_const j (by omega), ← h.R_const J le_rfl] at h5 h6
      refine (hI J (Nat.lt_succ_self J) n hn ps qs z
        (fun p hp => ⟨(h2 p hp).1, hJ _ (vtx_le (h2 p hp).1)⟩) h3 h4 h5 h6).trans_le ?_
      exact h.T_mono.monotone (by omega)
  let F := toFam hφ S h.core h.idx_lt h.T_mono h.R_mono ha' hinj hI' hA
  refine ⟨F, fun t => ?_⟩
  obtain ⟨n₀, h1⟩ := glue hφ hH F (f := fun p => S.F (S.idx p)) (fun _ _ _ _ => rfl)
    (R := fun p => Rl (S.E p)) (D := S.D) (Q := Q) (fun v hv => (hQ v hv).2.2)
    (fun c hc => h.edge c hc fun s => (dn (c, s) hc).2) (fun L => by
      obtain ⟨n₀, h1⟩ := exists_far h.core.good (S.R J) L
      have down : ∀ n ∈ F.scales, n₀ ≤ n → ∀ x, ∀ c, IsEdge H c →
          L < dst φ (F.origin n x (Port.vtx (c, false))) (F.origin n x (Port.vtx (c, true))) := by
        intro n hn hn' x c hc
        have h2 := h1 n hn hn' ⟨_, h.idx_lt (c, false)⟩ ⟨_, h.idx_lt (c, true)⟩ (fun h2 => by
          have := hinj (c, false) (c, true) hc hc (congrArg Fin.val h2)
          simp at this) (x (c, false)) (x (c, true)) (S.a (c, false)) (S.a (c, true))
          (hA (c, false) hc) (by rw [wlen_inv hφ]; exact hA (c, true) hc)
        obtain ⟨b, v, rfl⟩ := List.exists_cons_of_ne_nil hc.1
        have h3 : F.origin n x (Port.vtx (b :: v, true)) =
            F.origin n x (Port.vtx (b :: v, false)) * F.g n x (b :: v) := rfl
        rw [h3, dst, inv_mul_cancel_left]
        exact h2
      refine ⟨n₀, fun n hn hn' x p hp => ?_⟩
      obtain ⟨c, s⟩ := p
      cases s
      · exact down n hn hn' x c hp
      · rw [dst_comm hφ]; exact down n hn hn' x c hp)
    (fun v hv => (hQ v hv).1) ha (fun p hp => h.Rl_le p (dn p hp)) t
  refine ⟨n₀, fun n hn hn' x => ?_⟩
  obtain ⟨t₁, e, Ψ, Z, A, h2⟩ := h1 n hn hn' x
  exact h2.tour hφ hk hH

theorem nonempty_of_infinite (hφ : IsSymmGen φ) (hG : Infinite G) : Nonempty (Fin k) := by
  by_contra h
  rw [not_nonempty_iff] at h
  have one : ∀ g : G, g = 1 := fun g => by
    obtain ⟨w, -, rfl⟩ := wlen_spec hφ g
    cases w with
    | nil => rfl
    | cons a _ => exact h.elim a
  have : Subsingleton G := ⟨fun g g' => (one g).trans (one g').symm⟩
  exact not_finite_iff_infinite.2 hG inferInstance

theorem undist_top (hφ : IsSymmGen φ) : Undist φ (⊤ : Subgroup G) := by
  let σ : Fin k → (⊤ : Subgroup G) := fun i => ⟨φ i, trivial⟩
  have hval : ∀ w : List (Fin k), ((eval σ w : (⊤ : Subgroup G)) : G) = eval φ w := fun w => by
    induction w with
    | nil => rfl
    | cons a w ih =>
      have h1 : eval σ (a :: w) = σ a * eval σ w := by simp [eval]
      have h2 : eval φ (a :: w) = φ a * eval φ w := by simp [eval]
      rw [h1, h2, Subgroup.coe_mul, ih]
  have hσ : ∀ g : (⊤ : Subgroup G), ∃ w : List (Fin k), w.length = wlen φ (g : G) ∧ eval σ w = g :=
    fun g => by
      obtain ⟨w, h1, h2⟩ := wlen_spec hφ (g : G)
      exact ⟨w, h1, Subtype.ext ((hval w).trans h2)⟩
  refine ⟨k, σ, ⟨⟨fun i => ?_, ?_⟩, 1, fun g => ?_⟩⟩
  · obtain ⟨j, hj⟩ := hφ.symm i
    exact ⟨j, Subtype.ext (by simpa [σ] using hj)⟩
  · rw [eq_top_iff]
    intro g _
    obtain ⟨w, -, rfl⟩ := hσ g
    refine Subgroup.list_prod_mem _ fun x hx => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact Subgroup.subset_closure ⟨i, rfl⟩
  · obtain ⟨w, h1, h2⟩ := hσ g
    have := wlen_le_of_eval (φ := σ) w
    rw [h2] at this
    omega

/-- Proposition 2.2 from the statements on families, edges and the junctions in Case B. -/
theorem admits_of (hStep : StepStatement) (hFin : FiniteStatement) (hEdge : Edge.Statement)
    (hB : StatementB) : AdmitsStatement := by
  rintro G _ k φ hφ (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · refine hasTours (𝓗 := fun K => K = ⊤) hφ (nonempty_of_infinite hφ h1.1) hStep hFin hEdge rfl ?_
    rintro K rfl Δ₀ T d hT hd hd3
    exact JunctionA.statement G k φ hφ h1 h2 Δ₀ T d hT hd hd3
  · exact hasTours (𝓗 := fun K => Undist φ K ∧ ¬ VirtuallyFree K) (K₀ := ⊤) hφ
      (nonempty_of_infinite hφ (CaseB.infinite_of_not_vf h1)) hStep hFin hEdge
      ⟨undist_top hφ, fun h3 => h1 (CaseB.vf_of_equiv Subgroup.topEquiv h3)⟩
      fun K hK Δ₀ T d hT hd hd3 => hB G k φ hφ h2 K hK.1 hK.2 Δ₀ T d hT hd hd3

/-- Theorem 1.1 from four published theorems and Appendix J (`Junction.GoalB`). -/
theorem main_of_junctionB (h₁ : DoublingInput) (h₂ : Routing.TwoPathsInput)
    (h₃ : CaseB.TightCutsInput) (h₄ : CaseB.BottleneckInput) (hJ : GoalB) : MainStatement :=
  main_of_admits (admits_of (propositionB1 h₁).1 (propositionB1 h₁).2 (Edge.goal h₂)
    (hJ (CaseB.chainStatement h₃ h₄) (CaseB.exitStatement h₃ h₄) (CaseB.lineStatement h₄)))

/-- Appendix J, from the theorems of Dicks and Dunwoody and of Araújo and Silva. -/
theorem junctionB (hT : CaseB.TightCutsInput) (hB : CaseB.BottleneckInput) : StatementB :=
  JunctionB.goal (CaseB.chainStatement hT hB) (CaseB.exitStatement hT hB) (CaseB.lineStatement hB)

/-- Proposition 2.2 from four published theorems. -/
theorem admits (hrushovski : DoublingInput) (H : Routing.TwoPathsInput)
    (hT : CaseB.TightCutsInput) (hB : CaseB.BottleneckInput) : AdmitsStatement :=
  admits_of (propositionB1 hrushovski).1 (propositionB1 hrushovski).2 (Edge.goal H)
    (junctionB hT hB)

/-- Theorem 1.1 from four published theorems. -/
theorem main (hrushovski : DoublingInput) (H : Routing.TwoPathsInput)
    (hT : CaseB.TightCutsInput) (hB : CaseB.BottleneckInput) : MainStatement :=
  main_of_junctionB hrushovski H hT hB JunctionB.goal

end Et0l.Assembly

/-- info: 'Et0l.Assembly.main_of_junctionB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Et0l.Assembly.main_of_junctionB

/-- info: 'Et0l.Assembly.main' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Et0l.Assembly.main

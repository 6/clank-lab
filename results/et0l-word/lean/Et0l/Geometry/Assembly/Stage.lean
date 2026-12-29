import Et0l.Geometry.Assembly.State

/-!
# One stage

The stage of the vertex `v` of rank `j`. The families for its ports are added, then the ends, ports
and numbers are chosen as `Supplies` allows. The tracks of the edges to vertices treated earlier
come from `Edge.Statement`.
-/

namespace Et0l.Assembly

open Et0l.Families Et0l.Edge Et0l.Junction

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G} {P : ℕ} {𝓗 : Subgroup G → Prop}
  {ml Rl : EndFam φ → ℕ} {i₀ : ∀ E : EndFam φ, E.ι} {H : ℕ} {rank : Vtx → ℕ} {S : Dat φ P} {j : ℕ}

/-- `Edge.Statement` for one group, with the numbers it gives. -/
def EdgeOK (φ : Fin k → G) (ml Rl : EndFam φ → ℕ) (i₀ : ∀ E : EndFam φ, E.ι) : Prop :=
  ∀ E : Bool → EndFam φ, (E false).β.s < (E true).β.s → (E false).β.Δ ≤ (E true).β.Δ →
      (E true).H ≤ (E false).H → ∀ κ : ℕ → ℕ, ∃ Rg, ∀ t, ∃ n₀, ∀ n, n₀ ≤ n →
    ∀ (i : ∀ v, (E v).ι), (∀ v, (E v).Agree (i₀ (E v)) (ml (E v)) (i v)) →
    ∀ (y : Bool → G) (u : Bool → ℕ → G),
      (∀ v, IsHalf φ (E v).H (E v).β ((E v).L (i v)) ((E v).D (i v)) n (u v)) →
      y false * u false n = y true * u true n →
      (∀ r, ∀ a ≤ n, ∀ b ≤ n, dst φ (y false * u false a) (y true * u true b) ≤ r →
        (n - a) + (n - b) ≤ κ r) →
    ∃ σ T, σ false = true ∧
      Tracks φ n t Rg (fun v => (E v).β) (fun v => Rl (E v)) (fun v => (E v).D (i v)) y u σ T

/-- The tracks of one edge, from its two ends. The end `false` was chosen first. -/
theorem edge_ok (hE : EdgeOK φ ml Rl i₀) {M : ℕ} {F : ℕ → Fam G P} {N : Set ℕ} (hF : Core φ M F N)
    (E : Bool → EndFam φ) (D : Bool → Bool → Set G) (c : Bool → ℕ) (hc : ∀ v, c v < M)
    (hne : c false ≠ c true) (hs : (E false).β.s < (E true).β.s)
    (hΔ : (E false).β.Δ ≤ (E true).β.Δ) (hH : (E true).H ≤ (E false).H)
    (hh : ∀ v, ∃ i, (E v).Agree (i₀ (E v)) (ml (E v)) i ∧ D v = (E v).D i ∧
      ∀ n ∈ N, ∀ x, IsHalf φ (E v).H (E v).β ((E v).L i) ((E v).D i) n ((F (c v)).U n x)) :
    ∃ Rg, EOK φ N Rg (E false).β.s (fun v => (E v).β.s) (fun v => Rl (E v)) D fun v => F (c v) := by
  obtain ⟨κ, hκ⟩ := exists_kappa hF.good
  obtain ⟨Rg, h1⟩ := hE E hs hΔ hH κ
  refine ⟨Rg, fun t => ?_⟩
  obtain ⟨n₀, h2⟩ := h1 t
  choose i hi hD hU using hh
  refine ⟨n₀, fun n hn hn' x y hy => ?_⟩
  obtain ⟨σ, T, -, h3⟩ := h2 n hn' i hi y (fun v => (F (c v)).U n (x v)) (fun v => hU v n hn (x v)) hy
    (hκ ⟨c false, hc false⟩ ⟨c true, hc true⟩ (fun h => hne (congrArg Fin.val h)) n hn
      (x false) (x true) (y false) (y true) hy)
  refine ⟨σ, T, ?_⟩
  have h4 := trk_of_tracks h3
  rw [show D = fun v => (E v).D (i v) from funext hD]
  exact h4

theorem vtx_flip_ne {c : Vtx} (hc : c ≠ []) (s : Bool) : Port.vtx (c, !s) ≠ Port.vtx (c, s) := by
  obtain ⟨b, v, rfl⟩ := List.exists_cons_of_ne_nil hc
  cases s <;> simp [Port.vtx]

theorem Inv.stage (hφ : IsSymmGen φ) (hH : 1 ≤ H) (hr : Function.Injective rank)
    (hStep : StepStatement) (hE : EdgeOK φ ml Rl i₀)
    (hSup : ∀ K, 𝓗 K → ∀ Δ₀ T d, 1 ≤ T → 1 ≤ d → d ≤ 3 → Supplies φ 𝓗 K Δ₀ T d)
    (h : Inv 𝓗 ml Rl i₀ H rank S j) (hi : ∀ i < j, Inter H rank S i) {v : Vtx} (hv : v.length ≤ H)
    (hj : rank v = j) :
    ∃ S' : Dat φ P, Inv 𝓗 ml Rl i₀ H rank S' (j + 1) ∧ ∀ i < j, Inter H rank S' i := by
  classical
  set d := deg H v
  have hTj : 1 ≤ S.T j := h.T_pos.trans (h.T_mono.monotone (Nat.zero_le j))
  obtain ⟨K', hK', hgood, a, K, st, hst, hS⟩ :=
    hSup S.K h.good S.Δ (S.T j) d hTj (deg_pos H v).1 (deg_pos H v).2
  obtain ⟨F', N', hF', hN', hold, hnew⟩ := add_fams hStep hφ hst S.M S.F S.N h.core K
  choose w ω hw hω using hnew
  obtain ⟨E, hE1, hE2, hE3⟩ := hS P (S.M + K) (fun i => F' i) N' hF'.inf hF'.good
    (fun i => ⟨S.M + i, by omega⟩) (fun i i' hii => by
      have := congrArg Fin.val hii; simp only at this; exact Fin.ext (by omega))
    (fun i => w i i.2) (fun i => ω i i.2) (fun i => hw i i.2) fun i => hω i i.2
  obtain ⟨c, y, i, Q, hc, hag, hy, hJ⟩ := hE3 (fun i => ml (E i)) (fun i => Rl (E i))
    fun i => i₀ (E i)
  -- the ports at `v`
  let sel : Port → Option (Fin d) := fun p =>
    if hp : p.vtx = v ∧ pos p < d then some ⟨pos p, hp.2⟩ else none
  have sel_none : ∀ p : Port, p.vtx ≠ v → sel p = none := fun p hp =>
    dite_eq_right fun h1 => hp h1.1
  have sel_some : ∀ p : Port, IsEdge H p.1 → p.vtx = v → ∃ q : Fin d, (q : ℕ) = pos p ∧
      sel p = some q := fun p hp hpv => by
    have h1 : pos p < d := by have := pos_lt hp; rwa [hpv] at this
    exact ⟨⟨pos p, h1⟩, rfl, dite_eq_left ⟨hpv, h1⟩⟩
  have sel_prt : ∀ q : Fin d, sel (prt v q) = some q := fun q => by
    obtain ⟨h1, h2, h3⟩ := prt_spec hv hH q.2
    obtain ⟨q', h4, h5⟩ := sel_some _ h1 h2
    rw [h5]; congr 1; exact Fin.ext (h4.trans h3)
  let idx' : Port → ℕ := fun p => (sel p).elim (S.idx p) fun q => S.M + c q
  let a' : Port → G := fun p => (sel p).elim (S.a p) y
  let E' : Port → EndFam φ := fun p => (sel p).elim (S.E p) fun q => E (c q)
  let D' : Port → Bool → Set G := fun p => (sel p).elim (S.D p) fun q => (E (c q)).D (i q)
  have Fidx : ∀ p, sel p = none → F' (idx' p) = S.F (S.idx p) := fun p hp => by
    simp only [idx', hp, Option.elim_none]; exact hold _ (h.idx_lt p)
  have idx_lt : ∀ p, idx' p < S.M + K := fun p => by
    simp only [idx']
    cases sel p with
    | none => have := h.idx_lt p; simp only [Option.elim_none]; omega
    | some q => have := (c q).2; simp only [Option.elim_some]; omega
  -- ports treated earlier and ports at `v`
  have split : ∀ p, Dn H rank (j + 1) p → (Dn H rank j p ∧ sel p = none) ∨
      ∃ q, sel p = some q ∧ p.vtx = v := fun p hp => by
    by_cases h1 : p.vtx = v
    · obtain ⟨q, -, h2⟩ := sel_some p hp.1 h1
      exact Or.inr ⟨q, h2, h1⟩
    · refine Or.inl ⟨⟨hp.1, ?_⟩, sel_none p h1⟩
      have h2 := hp.2
      have h3 : rank p.vtx ≠ j := fun h3 => h1 (hr (h3.trans hj.symm))
      omega
  have half' : ∀ p, Dn H rank (j + 1) p → ∃ i, (E' p).Agree (i₀ (E' p)) (ml (E' p)) i ∧
      D' p = (E' p).D i ∧ ∀ n ∈ N', ∀ x, IsHalf φ (E' p).H (E' p).β ((E' p).L i) ((E' p).D i) n
        ((F' (idx' p)).U n x) := by
    intro p hp
    rcases split p hp with ⟨h1, h2⟩ | ⟨q, h2, -⟩
    · obtain ⟨i, h3, h4, h5⟩ := h.half p h1
      rw [Fidx p h2, show E' p = S.E p by simp only [E', h2, Option.elim_none],
        show D' p = S.D p by simp only [D', h2, Option.elim_none]]
      exact ⟨i, h3, h4, fun n hn => h5 n (hN' hn)⟩
    · rw [show E' p = E (c q) by simp only [E', h2, Option.elim_some],
        show D' p = (E (c q)).D (i q) by simp only [D', h2, Option.elim_some],
        show idx' p = S.M + c q by simp only [idx', h2, Option.elim_some]]
      exact ⟨i q, hag q, rfl, fun n hn x => hE2 (c q) (i q) n hn x⟩
  have idx_inj' : ∀ p q, Dn H rank (j + 1) p → Dn H rank (j + 1) q → idx' p = idx' q → p = q := by
    intro p q hp hq hpq
    rcases split p hp with ⟨h1, h2⟩ | ⟨r, h2, h3⟩ <;> rcases split q hq with ⟨h1', h2'⟩ | ⟨r', h2', h3'⟩
    · simp only [idx', h2, h2', Option.elim_none] at hpq
      exact h.idx_inj p q h1 h1' hpq
    · simp only [idx', h2, h2', Option.elim_none, Option.elim_some] at hpq
      have := h.idx_lt p; omega
    · simp only [idx', h2, h2', Option.elim_none, Option.elim_some] at hpq
      have := h.idx_lt q; omega
    · simp only [idx', h2, h2', Option.elim_some] at hpq
      have h4 : r = r' := hc (Fin.ext (by omega))
      obtain ⟨s, h5, h6⟩ := sel_some p hp.1 h3
      obtain ⟨s', h5', h6'⟩ := sel_some q hq.1 h3'
      rw [h2] at h6; rw [h2'] at h6'
      refine pos_inj hp.1 hq.1 (h3.trans h3'.symm) ?_
      rw [← h5, ← h5', ← Option.some.inj h6, ← Option.some.inj h6', h4]
  -- the edges from `v` to vertices treated earlier
  have edges : ∀ q : Fin d, ∃ Rg, Dn H rank j ((prt v q).1, !(prt v q).2) →
      EOK φ N' Rg (1000 * S.T (min (rank (prt v q).1) (rank (prt v q).1.tail)))
        (fun s => 1000 * S.T (rank (Port.vtx ((prt v q).1, s)))) (fun s => Rl (E' ((prt v q).1, s)))
        (fun s => D' ((prt v q).1, s)) fun s => F' (idx' ((prt v q).1, s)) := by
    intro q
    by_cases hD : Dn H rank j ((prt v q).1, !(prt v q).2)
    swap
    · exact ⟨0, fun h1 => absurd h1 hD⟩
    obtain ⟨h1, h2, -⟩ := prt_spec hv hH q.2
    have h3 := sel_prt q
    generalize prt v q = p at hD h1 h2 h3 ⊢
    have h4 : Dn H rank (j + 1) p := ⟨h1, by rw [h2, hj]; omega⟩
    have h5 : Dn H rank (j + 1) (p.1, !p.2) := ⟨h1, hD.2.trans (Nat.lt_succ_self j)⟩
    have h6 : sel (p.1, !p.2) = none := sel_none _ fun h7 => by
      have := hD.2; rw [h7, hj] at this; omega
    let e : Bool → Port := fun b => (p.1, xor p.2 (!b))
    have e1 : e true = p := by simp [e]
    have e0 : e false = (p.1, !p.2) := by simp [e]
    have s1 : (E' p).β.s = 1000 * S.T j := by
      simp only [E', h3, Option.elim_some]; exact (hE1 (c q)).2.1
    have s0 : (E' (p.1, !p.2)).β.s = 1000 * S.T (rank (Port.vtx (p.1, !p.2))) := by
      simp only [E', h6, Option.elim_none]; exact h.s_eq _ hD
    obtain ⟨Rg, h7⟩ := edge_ok hE hF' (fun b => E' (e b)) (fun b => D' (e b)) (fun b => idx' (e b))
      (fun b => idx_lt _)
      (fun h7 => by
        have := idx_inj' _ _ (e0 ▸ h5) (e1 ▸ h4) h7
        rw [e0, e1] at this
        have := congrArg Prod.snd this
        cases h8 : p.2 <;> simp [h8] at this)
      (by
        rw [e0, e1, s0, s1]
        have := h.T_mono hD.2
        omega)
      (by
        rw [e0, e1]
        simp only [E', h3, h6, Option.elim_none, Option.elim_some]
        exact (h.Δ_le _ hD).trans (hE1 (c q)).2.2)
      (by
        rw [e0, e1]
        simp only [E', h3, h6, Option.elim_none, Option.elim_some]
        rw [(hE1 (c q)).1]
        exact hK'.trans (h.K_le _ hD))
      (fun b => by
        cases b
        · rw [e0]; exact half' _ h5
        · rw [e1]; exact half' _ h4)
    refine ⟨Rg, fun _ => ?_⟩
    have hmin : min (rank p.1) (rank p.1.tail) = rank (Port.vtx (p.1, !p.2)) := by
      have h8 := hD.2
      have h9 : rank p.vtx = j := by rw [h2, hj]
      obtain ⟨c, s⟩ := p
      cases s <;> simp only [Port.vtx, Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true,
        ite_false] at h8 h9 ⊢ <;> omega
    have hs : ∀ s, (E' (p.1, s)).β.s = 1000 * S.T (rank (Port.vtx (p.1, s))) := fun s => by
      by_cases h8 : s = p.2
      · subst h8
        change (E' p).β.s = 1000 * S.T (rank p.vtx)
        rw [s1, h2, hj]
      · obtain rfl : s = !p.2 := by revert h8; cases s <;> cases p.2 <;> simp
        exact s0
    rw [hmin, ← s0]
    simp only [← hs]
    rw [← e0]
    obtain ⟨c, s⟩ := p
    cases s
    · refine EOK.flip ?_
      simpa [e] using h7
    · simpa [e] using h7
  choose Rg hRg using edges
  set X := 2 * Q + ∑ i, Rl (E i) + ∑ q, Rg q
  have X1 : ∀ i, Rl (E i) ≤ X := fun i => by
    have := Finset.single_le_sum (f := fun i => Rl (E i)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
    omega
  have X2 : ∀ q, Rg q ≤ X := fun q => by
    have := Finset.single_le_sum (f := Rg) (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
    omega
  let R' : ℕ → ℕ := fun i => if i < j then S.R i else S.R j + X
  have R1 : ∀ i < j, R' i = S.R i := fun i hi => ite_eq_left hi
  have R2 : ∀ i, j ≤ i → R' i = S.R j + X := fun i hi => ite_eq_right (by omega)
  have R3 : ∀ i, S.R i ≤ R' i := fun i => by
    by_cases h1 : i < j
    · rw [R1 i h1]
    · rw [R2 i (by omega), h.R_const i (by omega)]; omega
  let S' : Dat φ P := ⟨S.M + K, F', N', idx', a', E', D', S.T, R', K', S.Δ + ∑ i, (E i).β.Δ⟩
  refine ⟨S', ?_, fun i' hij n hn ps qs z h1 h2 h3 h4 h5 => ?_⟩
  · exact
    { core := hF'
      idx_lt := idx_lt
      T_mono := h.T_mono
      T_pos := h.T_pos
      R_mono := fun i i' hii => by
        change R' i ≤ R' i'
        by_cases h1 : i' < j
        · rw [R1 _ h1, R1 _ (by omega)]; exact h.R_mono hii
        · rw [R2 i' (by omega)]
          by_cases h2 : i < j
          · rw [R1 _ h2]; have := h.R_mono h2.le; omega
          · rw [R2 _ (by omega)]
      R_const := fun i hi => by
        change R' i = R' (j + 1)
        rw [R2 _ (by omega), R2 _ (by omega)]
      good := hgood
      idx_inj := idx_inj'
      s_eq := fun p hp => by
        change (E' p).β.s = 1000 * S.T (rank p.vtx)
        rcases split p hp with ⟨h1, h2⟩ | ⟨q, h2, h3⟩
        · simp only [E', h2, Option.elim_none]; exact h.s_eq p h1
        · simp only [E', h2, Option.elim_some]; rw [(hE1 (c q)).2.1, h3, hj]
      Δ_le := fun p hp => by
        change (E' p).β.Δ ≤ S.Δ + ∑ i, (E i).β.Δ
        rcases split p hp with ⟨h1, h2⟩ | ⟨q, h2, h3⟩
        · simp only [E', h2, Option.elim_none]; have := h.Δ_le p h1; omega
        · simp only [E', h2, Option.elim_some]
          have := Finset.single_le_sum (f := fun i => (E i).β.Δ) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ (c q))
          omega
      K_le := fun p hp => by
        change K' ≤ (E' p).H
        rcases split p hp with ⟨h1, h2⟩ | ⟨q, h2, h3⟩
        · simp only [E', h2, Option.elim_none]; exact hK'.trans (h.K_le p h1)
        · simp only [E', h2, Option.elim_some]; exact (hE1 (c q)).1.ge
      Rl_le := fun p hp => by
        change Rl (E' p) ≤ R' (rank p.vtx)
        rcases split p hp with ⟨h1, h2⟩ | ⟨q, h2, h3⟩
        · simp only [E', h2, Option.elim_none]; exact (h.Rl_le p h1).trans (R3 _)
        · simp only [E', h2, Option.elim_some]
          rw [h3, hj, R2 j le_rfl]; have := X1 (c q); omega
      half := half'
      vtx := fun v' h1 h2 => by
        change ∃ Q, 2 * Q ≤ R' (rank v') ∧ (∀ p : Port, IsEdge H p.1 → p.vtx = v' →
          wlen φ (a' p) ≤ Q) ∧ JOK φ (deg H v') (S.T (rank v')) Q N' (fun i => Rl (E' (prt v' i)))
            (fun i => D' (prt v' i)) (fun i => a' (prt v' i)) fun i => F' (idx' (prt v' i))
        by_cases h3 : v' = v
        · subst h3
          refine ⟨Q, by rw [hj, R2 j le_rfl]; omega, fun p hp hpv => ?_, ?_⟩
          · obtain ⟨q, -, h4⟩ := sel_some p hp hpv
            simp only [a', h4, Option.elim_some]
            have := hy q
            rwa [dst, inv_one, one_mul] at this
          · simp only [E', D', a', idx', sel_prt, Option.elim_some, hj]
            exact hJ
        · have h4 : rank v' < j := by
            have : rank v' ≠ j := fun h4 => h3 (hr (h4.trans hj.symm))
            omega
          obtain ⟨Q', h5, h6, h7⟩ := h.vtx v' h1 h4
          have h8 : ∀ q : Fin (deg H v'), sel (prt v' q) = none := fun q =>
            sel_none _ (by rw [(prt_spec h1 hH q.2).2.1]; exact h3)
          refine ⟨Q', h5.trans (R3 _), fun p hp hpv => ?_, ?_⟩
          · simp only [a', sel_none p (by rw [hpv]; exact h3), Option.elim_none]
            exact h6 p hp hpv
          · simp only [Fidx _ (h8 _)]
            simp only [E', D', a', h8, Option.elim_none]
            exact h7.mono hN'
      edge := fun c h1 h2 => by
        change ∃ Rg ≤ R' _, EOK φ N' Rg (1000 * S.T _) (fun s => 1000 * S.T _)
          (fun s => Rl (E' (c, s))) (fun s => D' (c, s)) fun s => F' (idx' (c, s))
        by_cases h3 : ∃ s, Port.vtx (c, s) = v
        · obtain ⟨s, h3⟩ := h3
          have h4 : Dn H rank j (c, !s) := ⟨h1, by
            have h5 := h2 (!s)
            have h6 : rank (Port.vtx (c, !s)) ≠ j := fun h6 =>
              vtx_flip_ne h1.1 s ((hr (h6.trans hj.symm)).trans h3.symm)
            omega⟩
          have h5 : pos (c, s) < d := by have := pos_lt (p := (c, s)) h1; rwa [h3] at this
          have h6 : prt v (⟨pos (c, s), h5⟩ : Fin d) = (c, s) := by
            have := prt_pos (p := (c, s)) h1; rwa [h3] at this
          have h7 := hRg ⟨pos (c, s), h5⟩
          rw [h6] at h7
          refine ⟨_, ?_, h7 h4⟩
          have h8 := (vtx_max (rank := rank) c s).1
          rw [h3, hj] at h8
          rw [R2 _ h8]; have := X2 ⟨pos (c, s), h5⟩; omega
        · have h4 : ∀ s, sel (c, s) = none := fun s => sel_none _ fun h5 => h3 ⟨s, h5⟩
          obtain ⟨Rg', h5, h6⟩ := h.edge c h1 fun s => by
            have h5 := h2 s
            have h6 : rank (Port.vtx (c, s)) ≠ j := fun h6 => h3 ⟨s, hr (h6.trans hj.symm)⟩
            omega
          refine ⟨Rg', h5.trans (R3 _), ?_⟩
          simp only [Fidx _ (h4 _)]
          simp only [E', D', h4, Option.elim_none]
          exact h6.mono hN' }
  · have hp : ∀ p ∈ ps ++ qs, sel p = none := fun p hp => sel_none p fun h6 => by
      have := (h1 p hp).2; rw [h6, hj] at this; omega
    have hidx : ∀ p ∈ ps ++ qs, idx' p = S.idx p := fun p h6 => by
      simp only [idx', hp p h6, Option.elim_none]
    have hU : ∀ p ∈ ps ++ qs, ∀ n x i, S'.U p n x i = S.U p n x i := fun p h6 n x i => by
      change (F' (idx' p)).U n x i = _
      rw [Fidx p (hp p h6)]; rfl
    have conv : ∀ l : List Port, (∀ p ∈ l, p ∈ ps ++ qs) → Et0l.IsProd φ (fun p => {t | ∃ x,
        ∃ i ≤ n, ∃ i' ≤ n, t = (S'.U p n x i)⁻¹ * S'.U p n x i'}) (2 * R' i') l z →
        Et0l.IsProd φ (fun p => {t | ∃ x, ∃ i ≤ n, ∃ i' ≤ n, t = (S.U p n x i)⁻¹ * S.U p n x i'})
          (2 * S.R i') l z := by
      intro l hl h6
      rw [R1 _ hij] at h6
      match l, h6 with
      | [p], ⟨b₀, b₁, t, h7, h8, h9, h10⟩ =>
        simp only [hU p (hl p (by simp))] at h9
        exact ⟨b₀, b₁, t, h7, h8, h9, h10⟩
      | [p, q], ⟨b₀, b₁, b₂, t, t', h7, h8, h9, h10, h11, h12⟩ =>
        simp only [hU p (hl p (by simp))] at h10
        simp only [hU q (hl q (by simp))] at h11
        exact ⟨b₀, b₁, b₂, t, t', h7, h8, h9, h10, h11, h12⟩
    refine hi i' hij n (hN' hn) ps qs z h1 h2 ?_
      (conv ps (fun p hp => List.mem_append_left _ hp) h4)
      (conv qs (fun p hp => List.mem_append_right _ hp) h5)
    match ps, qs, h3 with
    | [p, q], [p', q'], h3 =>
      have h3 : idx' p < idx' q ↔ idx' p' < idx' q' := h3
      rw [hidx p (by simp), hidx q (by simp), hidx p' (by simp), hidx q' (by simp)] at h3
      exact h3
    | [], _, _ => trivial
    | [_], _, _ => trivial
    | _ :: _ :: _ :: _, _, _ => trivial
    | [_, _], [], _ => trivial
    | [_, _], [_], _ => trivial
    | [_, _], _ :: _ :: _ :: _, _ => trivial

end Et0l.Assembly

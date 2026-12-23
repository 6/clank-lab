import Flow

open Set Filter Topology MeasureTheory

namespace HofbauerBR
variable {g : Payoffs} {R Q : Fin 3 → ℝ → ℝ}

/-- From a crossing, `(0,0)` until column 1 catches column 0 (if it is behind), then
`(0,1)` until row 1 catches row 0. -/
lemma Play.leg1 [Near g] (h : Play g R Q) {τ : ℝ} (hc : Crossing g R Q τ) : ∃ t0 x : ℝ, 0 ≤ t0 ∧ 0 < x ∧
    (g.L - g.α) * x = U g Q 0 τ - U g Q 1 τ + g.a * t0 ∧
    (g.e * t0 = V g R 0 τ - V g R 1 τ ∨ t0 = 0 ∧ V g R 0 τ ≤ V g R 1 τ) ∧
    (∀ s ∈ Ioc τ (τ + t0 + x), V g R 2 s < V g R 1 s) ∧
    U g Q 0 (τ + t0 + x) = U g Q 0 τ + g.a * t0 + g.α * x ∧
    U g Q 1 (τ + t0 + x) = U g Q 1 τ + g.L * x ∧
    U g Q 2 (τ + t0 + x) = U g Q 2 τ ∧ V g R 0 (τ + t0 + x) = V g R 0 τ ∧
    V g R 1 (τ + t0 + x) = V g R 1 τ + g.e * (t0 + x) ∧
    V g R 2 (τ + t0 + x) = V g R 2 τ + g.f * (t0 + x) := by
  have hτ := hc.nonneg; have e := hc.tie; have o1 := hc.u12; have o2 := hc.u20
  obtain ⟨pa, α0, L0, β0, e0, f0, C0, l0, ef, mb⟩ := Near.pos g
  rcases lt_or_ge (V g R 1 τ) (V g R 0 τ) with hZ | hZ
  · obtain ⟨t0, ht0⟩ : ∃ t0, g.e * t0 = V g R 0 τ - V g R 1 τ :=
      ⟨(V g R 0 τ - V g R 1 τ) / g.e, by field_simp⟩
    obtain ⟨x, hx⟩ : ∃ x, (g.L - g.α) * x = U g Q 0 τ - U g Q 1 τ + g.a * t0 :=
      ⟨(U g Q 0 τ - U g Q 1 τ + g.a * t0) / (g.L - g.α), by field_simp⟩
    have t0p : 0 < t0 := pos_of_mul_pos_right (by linarith) e0.le
    have a1 := mul_pos pa t0p; have a2 := mul_pos ef t0p
    have xp : 0 < x := pos_of_mul_pos_right (by linarith) l0.le
    have a3 := mul_pos l0 xp; have a4 := mul_pos ef xp; have a5 := mul_pos e0 xp
    have a6 := mul_pos α0 xp
    have f := h.flow00 (τ' := τ + t0) hτ (Or.inr (Or.inl (forall_ne0.2 ⟨hZ, by linarith⟩)))
      (fun s hs => by sg pa hs; linarith [hs.1, hs.2]) (fun s hs => by sg pa hs; linarith [hs.1, hs.2])
      (fun s hs => by sg e0 hs; linarith [hs.1, hs.2]) (fun s hs => by sg f0 hs; linarith [hs.1, hs.2])
    obtain ⟨a0, a1, a2, b0, b1, b2⟩ := f _ (right_mem_Icc.2 (by linarith))
    have g := h.flow01 (τ := τ + t0) (τ' := τ + t0 + x) (by linarith)
      (Or.inl (forall_ne0.2 ⟨by linarith, by linarith⟩))
      (fun s hs => by sg l0 hs; linarith [hs.1, hs.2]) (fun s hs => by sg α0 hs; linarith [hs.1, hs.2])
      (fun s hs => by sg e0 hs; linarith [hs.1, hs.2]) (fun s hs => by sg ef hs; linarith [hs.1, hs.2])
    obtain ⟨c0, c1, c2, d0, d1, d2⟩ := g _ (right_mem_Icc.2 (by linarith))
    refine ⟨t0, x, t0p.le, xp, hx, Or.inl ht0, fun s hs => ?_, by linarith, by linarith,
      by linarith, by linarith, by linarith, by linarith⟩
    rcases le_total s (τ + t0) with hs' | hs'
    · obtain ⟨-, -, -, k0, k1, k2⟩ := f s ⟨hs.1.le, hs'⟩; linarith [mul_pos ef (sub_pos.2 hs.1)]
    · obtain ⟨-, -, -, k0, k1, k2⟩ := g s ⟨hs', hs.2⟩; linarith [mul_pos ef (sub_pos.2 hs.1)]
  · have hd := h.lead hc hZ
    obtain ⟨x, hx⟩ : ∃ x, (g.L - g.α) * x = U g Q 0 τ - U g Q 1 τ :=
      ⟨(U g Q 0 τ - U g Q 1 τ) / (g.L - g.α), by field_simp⟩
    have xp : 0 < x := pos_of_mul_pos_right (by linarith) l0.le
    -- column 2 is out just after the crossing, hence row 2, hence column 0
    have hb : Begins g R Q 0 1 τ (τ + x) := by
      obtain ⟨δ, hδ, hv⟩ := hc.after
      obtain ⟨δ', hδ', hu⟩ := persist hτ (h.U_cont 1) (h.U_cont 0) hd
      have q2 : ∀ s, τ ≤ s → s < τ + δ → Q 2 τ = Q 2 s := fun s h1 h2 =>
        h.Q_stuck hτ h1 fun σ hσ => ⟨1, hv σ ⟨hσ.1, by linarith [hσ.2]⟩⟩
      have r : ∀ s, τ ≤ s → s < τ + δ → s ≤ τ + δ' → Only R 0 τ s := fun s h1 h2 h3 =>
        only_of_others h.R_sum hτ h1 (forall_ne0.2
          ⟨h.R_stuck hτ h1 fun σ hσ => ⟨0, hu σ ⟨hσ.1.le, by linarith [hσ.2]⟩⟩,
           h.R_stuck hτ h1 fun σ hσ => ⟨0, by
            have := q2 σ hσ.1.le (by linarith [hσ.2])
            have := h.Q_sum τ hτ; have := h.Q_sum σ (hτ.trans hσ.1.le)
            have := (h.Q_le hτ hσ.1.le 0).1; have := (h.Q_le hτ hσ.1.le 1).1
            have := hσ.1
            bd g (Q 0 σ - Q 0 τ); bd g (Q 1 σ - Q 1 τ)
            simp only [U0, U2] at *; rw [← q2 σ hσ.1.le (by linarith [hσ.2])]; linarith⟩⟩)
      refine Or.inr (Or.inr ⟨min (δ / 2) δ', lt_min (by linarith) hδ', fun s hs _ => ?_⟩)
      have l1 := min_le_left (δ / 2) δ'; have l2 := min_le_right (δ / 2) δ'
      have s1 : s < τ + δ := by linarith [hs.2]
      have s2 : s ≤ τ + δ' := by linarith [hs.2]
      refine ⟨r s hs.1 s1 s2, only_of_others h.Q_sum hτ hs.1 (forall_ne1.2
        ⟨h.Q_stuck hτ hs.1 fun σ hσ => ⟨1, ?_⟩, q2 s hs.1 s1⟩)⟩
      obtain ⟨c0, c1, c2⟩ := only0 (r σ hσ.1.le (by linarith [hσ.2]) (by linarith [hσ.2]))
      have := mul_pos e0 (sub_pos.2 hσ.1)
      simp only [V0, V1] at *; rw [c0, c2]; linarith
    have g := h.flow01 (τ' := τ + x) hτ hb
      (fun s hs => by sg l0 hs; linarith [hs.1, hs.2]) (fun s hs => by sg α0 hs; linarith [hs.1, hs.2])
      (fun s hs => by sg e0 hs; linarith [hs.1, hs.2]) (fun s hs => by sg ef hs; linarith [hs.1, hs.2])
    obtain ⟨c0, c1, c2, d0, d1, d2⟩ := g _ (right_mem_Icc.2 (by linarith))
    refine ⟨0, x, le_rfl, xp, by linarith, Or.inr ⟨rfl, hZ⟩, ?_⟩
    simp only [add_zero, zero_add, mul_zero]
    refine ⟨fun s hs => ?_, by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩
    obtain ⟨-, -, -, k0, k1, k2⟩ := g s ⟨hs.1.le, hs.2⟩; linarith [mul_pos ef (sub_pos.2 hs.1)]

/-- From the tie of rows 0 and 1, pairs `(1,1)`, `(1,2)`, `(2,2)`, `(2,0)`, up to the tie of
rows 0 and 2. -/
lemma Play.leg2 [Near g] (h : Play g R Q) {τ t0 x : ℝ}
    (hτ : 0 ≤ τ) (ht0 : 0 ≤ t0) (hx : 0 < x)
    (e01 : U g Q 0 τ = U g Q 1 τ) (hR0 : U g Q 2 τ ≤ U g Q 0 τ)
    (hR : U g Q 0 τ - U g Q 2 τ ≤ g.L * x) (hg : V g R 1 τ - V g R 2 τ = (g.e - g.f) * (t0 + x))
    (hJ : g.e * x ≤ V g R 1 τ - V g R 0 τ) :
    ∃ t1 t2 t3 t4 σ : ℝ, 0 < t1 ∧ 0 < t2 ∧ 0 < t3 ∧ 0 < t4 ∧ σ = τ + t1 + t2 + t3 + t4 ∧
      5 * t1 = V g R 1 τ - V g R 2 τ ∧ 210 * t2 = U g Q 0 τ - U g Q 2 τ + g.L * t1 ∧
      g.C * t3 = V g R 1 τ - V g R 0 τ + 5 * t2 ∧
      g.a * t4 = (g.L - g.α) * t1 - g.β * t2 + (210 - g.β) * t3 ∧
      U g Q 0 σ = U g Q 2 σ ∧ U g Q 0 σ - U g Q 1 σ = 210 * t3 ∧
      V g R 0 σ - V g R 2 σ = g.C * t4 ∧ V g R 2 σ - V g R 1 σ = 5 * t2 ∧
      (∀ s ∈ Ioc (τ + t1) σ, V g R 1 s < V g R 2 s) ∧ (∀ s ∈ Ico τ (τ + t1), V g R 2 s < V g R 1 s) := by
  obtain ⟨pa, α0, L0, β0, e0, f0, C0, l0, ef, mb⟩ := Near.pos g
  obtain ⟨t1, h1⟩ : ∃ t, 5 * t = V g R 1 τ - V g R 2 τ := ⟨(V g R 1 τ - V g R 2 τ) / 5, by ring⟩
  obtain ⟨t2, h2⟩ : ∃ t, 210 * t = U g Q 0 τ - U g Q 2 τ + g.L * t1 :=
    ⟨(U g Q 0 τ - U g Q 2 τ + g.L * t1) / 210, by ring⟩
  obtain ⟨t3, h3⟩ : ∃ t, g.C * t = V g R 1 τ - V g R 0 τ + 5 * t2 :=
    ⟨(V g R 1 τ - V g R 0 τ + 5 * t2) / g.C, by field_simp⟩
  obtain ⟨t4, h4⟩ : ∃ t, g.a * t = (g.L - g.α) * t1 - g.β * t2 + (210 - g.β) * t3 :=
    ⟨((g.L - g.α) * t1 - g.β * t2 + (210 - g.β) * t3) / g.a, by field_simp⟩
  have p0 : 0 < (g.e - g.f) * (t0 + x) := mul_pos ef (by linarith)
  have p1 : 0 < t1 := by linarith
  have a1 := mul_pos L0 p1; have a2 := mul_pos l0 p1
  have p2 : 0 < t2 := by linarith
  have a3 := mul_pos β0 p2; have a4 := mul_pos e0 hx
  have p3 : 0 < t3 := pos_of_mul_pos_right (by linarith) C0.le
  have a5 := mul_pos mb p3; have a6 := mul_pos C0 p3
  have up : 0 < (g.L - g.α) * t1 - g.β * t2 := by
    clear * - ht0 hx hR hg h1 h2 p1 p2
    bd g t0; bd g x; bd g t1; bd g t2; linarith
  have p4 : 0 < t4 := pos_of_mul_pos_right (by linarith) pa.le
  have a7 := mul_pos pa p4; have a8 := mul_pos C0 p4
  have f1 := h.flow11 (τ' := τ + t1) hτ (Or.inr (Or.inl (forall_ne1.2 ⟨by linarith, by linarith⟩)))
    (fun s hs => by sg l0 hs; linarith [hs.1, hs.2]) (fun s hs => by sg L0 hs; linarith [hs.1, hs.2])
    (fun s hs => by linarith [hs.1, hs.2]) (fun s hs => by linarith [hs.1, hs.2])
  obtain ⟨a0, a1, a2, b0, b1, b2⟩ := f1 _ (right_mem_Icc.2 (by linarith))
  have f2 := h.flow12 (τ := τ + t1) (τ' := τ + t1 + t2) (by linarith)
    (Or.inl (forall_ne1.2 ⟨by linarith, by linarith⟩))
    (fun s hs => by sg β0 hs; linarith [hs.1, hs.2]) (fun s hs => by linarith [hs.1, hs.2])
    (fun s hs => by linarith [hs.1, hs.2]) (fun s hs => by linarith [hs.1, hs.2])
  obtain ⟨c0, c1, c2, d0, d1, d2⟩ := f2 _ (right_mem_Icc.2 (by linarith))
  have f3 := h.flow22 (τ := τ + t1 + t2) (τ' := τ + t1 + t2 + t3) (by linarith)
    (Or.inr (Or.inl (forall_ne2.2 ⟨by linarith, by linarith⟩)))
    (fun s hs => by sg mb hs; linarith [hs.1, hs.2]) (fun s hs => by linarith [hs.1, hs.2])
    (fun s hs => by sg C0 hs; linarith [hs.1, hs.2]) (fun s hs => by linarith [hs.1, hs.2])
  obtain ⟨a0', a1', a2', b0', b1', b2'⟩ := f3 _ (right_mem_Icc.2 (by linarith))
  have f4 := h.flow20 (τ := τ + t1 + t2 + t3) (τ' := τ + t1 + t2 + t3 + t4) (by linarith)
    (Or.inl (forall_ne2.2 ⟨by linarith, by linarith⟩))
    (fun s hs => by sg pa hs; linarith [hs.1, hs.2]) (fun s hs => by linarith [hs.1, hs.2])
    (fun s hs => by sg C0 hs; linarith [hs.1, hs.2]) (fun s hs => by sg C0 hs; linarith [hs.1, hs.2])
  obtain ⟨c0', c1', c2', d0', d1', d2'⟩ := f4 _ (right_mem_Icc.2 (by linarith))
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = τ + t1 + t2 + t3 + t4 := ⟨_, rfl⟩
  rw [← hσ] at f4 c0' c1' c2' d0' d1' d2'
  have hσ' : σ - (τ + t1 + t2 + t3) = t4 := by linarith
  rw [hσ'] at c0' d0'
  -- scores at the section `u0 = u2 > u1`, `v0 > v2 > v1`
  have s1 : U g Q 0 σ = U g Q 2 σ := by linarith
  have s2 : U g Q 0 σ - U g Q 1 σ = 210 * t3 := by linarith
  have s3 : V g R 0 σ - V g R 2 σ = g.C * t4 := by linarith
  have s4 : V g R 2 σ - V g R 1 σ = 5 * t2 := by linarith
  -- `v1 < v2` from the end of `(1,1)` to the section
  have neg : ∀ s ∈ Ioc (τ + t1) σ, V g R 1 s < V g R 2 s := fun s hs => by
    rcases le_total s (τ + t1 + t2) with k1 | k1
    · obtain ⟨-, -, -, k0, k1, k2⟩ := f2 s ⟨hs.1.le, k1⟩; linarith [hs.1]
    rcases le_total s (τ + t1 + t2 + t3) with k2 | k2
    · obtain ⟨-, -, -, k0, k1, k2⟩ := f3 s ⟨k1, k2⟩; linarith
    · obtain ⟨-, -, -, k0, k1, k2⟩ := f4 s ⟨k2, hs.2⟩; linarith
  have pos : ∀ s ∈ Ico τ (τ + t1), V g R 2 s < V g R 1 s := fun s hs => by
    obtain ⟨-, -, -, k0, k1, k2⟩ := f1 s ⟨hs.1, hs.2.le⟩; linarith [hs.2]
  exact ⟨t1, t2, t3, t4, σ, p1, p2, p3, p4, hσ, h1, h2, h3, h4, s1, s2, s3, s4, neg, pos⟩

/-- A crossing is certain once `v1 = v2` with row 0 strictly best. -/
lemma Play.crossing_of [Near g] (h : Play g R Q) {τ' : ℝ} (k0 : 0 ≤ τ') (k1 : V g R 1 τ' = V g R 2 τ')
    (k2 : U g Q 1 τ' ≤ U g Q 2 τ') (k3 : U g Q 2 τ' < U g Q 0 τ') : Crossing g R Q τ' := by
  obtain ⟨δ, hδ, hu⟩ := persist k0 (h.U_cont 1) (h.U_cont 0) (k2.trans_lt k3)
  obtain ⟨δ', hδ', hu'⟩ := persist k0 (h.U_cont 2) (h.U_cont 0) k3
  refine ⟨k0, k1, k2, k3.le, min δ δ', lt_min hδ hδ', fun s hs => ?_⟩
  have l1 := min_le_left δ δ'; have l2 := min_le_right δ δ'
  obtain ⟨c0, c1, c2⟩ := only0 (only_of_others (i := 0) h.R_sum k0 hs.1.le (forall_ne0.2
    ⟨h.R_stuck k0 hs.1.le fun y hy => ⟨0, hu y ⟨hy.1.le, by linarith [hy.2, hs.2]⟩⟩,
     h.R_stuck k0 hs.1.le fun y hy => ⟨0, hu' y ⟨hy.1.le, by linarith [hy.2, hs.2]⟩⟩⟩))
  have := hs.1
  obtain ⟨-, -, -, -, -, -, -, -, ef, -⟩ := Near.pos g
  have := mul_pos ef (sub_pos.2 hs.1)
  simp only [V1, V2] at *; rw [c0, c1]; linarith

/-- From the tie of rows 0 and 2, pair `(0,0)` and possibly `(0,2)`, up to the next crossing. -/
lemma Play.leg3 [Near g] (h : Play g R Q) {σ t2 t3 t4 : ℝ} (σ0 : 0 ≤ σ) (p2 : 0 < t2) (p3 : 0 < t3) (p4 : 0 < t4)
    (good : 5225 / 10000 * t2 ≤ t4)
    (s1 : U g Q 0 σ = U g Q 2 σ) (s2 : U g Q 0 σ - U g Q 1 σ = 210 * t3)
    (s3 : V g R 0 σ - V g R 2 σ = g.C * t4) (s4 : V g R 2 σ - V g R 1 σ = 5 * t2) :
    ∃ t5 t6 τ' : ℝ, 0 < t5 ∧ 0 ≤ t6 ∧ τ' = σ + t5 + t6 ∧ (g.e - g.f) * (t5 + t6) = 5 * t2 ∧
      (t6 = 0 ∧ g.f * t5 ≤ g.C * t4 ∨ g.f * t5 = g.C * t4) ∧
      (∀ s ∈ Ico σ τ', V g R 1 s < V g R 2 s) ∧ Crossing g R Q τ' ∧ U g Q 2 τ' < U g Q 0 τ' ∧
      U g Q 0 τ' - U g Q 1 τ' = 210 * t3 + g.a * t5 + g.β * t6 ∧
      U g Q 0 τ' - U g Q 2 τ' = g.a * t5 - (210 - g.β) * t6 ∧
      V g R 0 τ' - V g R 1 τ' = g.C * t4 - g.f * (t5 + t6) := by
  obtain ⟨pa, α0, L0, β0, e0, f0, C0, l0, ef, mb⟩ := Near.pos g
  obtain ⟨W, hW⟩ : ∃ t, (g.e - g.f) * t = 5 * t2 := ⟨5 * t2 / (g.e - g.f), by field_simp⟩
  have pW : 0 < W := pos_of_mul_pos_right (by linarith) ef.le
  have b1 := mul_pos f0 pW; have b2 := mul_pos pa pW; have b3 := mul_pos e0 pW
  have p4C := mul_pos C0 p4
  by_cases hbr : g.f * W ≤ g.C * t4
  · obtain ⟨t5, h5⟩ : ∃ t, t = W := ⟨W, rfl⟩
    subst h5
    have p5 : 0 < t5 := pW
    have f5 := h.flow00 (τ := σ) (τ' := σ + t5) σ0
      (Or.inr (Or.inl (forall_ne0.2 ⟨by linarith, by linarith⟩)))
      (fun s hs => by sg pa hs; linarith [hs.1, hs.2]) (fun s hs => by sg pa hs; linarith [hs.1, hs.2])
      (fun s hs => by sg e0 hs; linarith [hs.1, hs.2]) (fun s hs => by sg f0 hs; linarith [hs.1, hs.2])
    obtain ⟨m0, m1, m2, n0, n1, n2⟩ := f5 _ (right_mem_Icc.2 (by linarith))
    refine ⟨t5, 0, σ + t5, p5, le_rfl, by ring, by rw [add_zero]; exact hW, Or.inl ⟨rfl, by linarith⟩,
      fun s hs => ?_, h.crossing_of (by linarith) (by linarith) (by linarith) (by linarith),
      by linarith, by linarith, by linarith, by linarith⟩
    obtain ⟨-, -, -, k0, k1, k2⟩ := f5 s ⟨hs.1, hs.2.le⟩; linarith [mul_pos ef (sub_pos.2 hs.2)]
  · obtain ⟨t5, h5⟩ : ∃ t, g.f * t = g.C * t4 := ⟨g.C * t4 / g.f, by field_simp⟩
    obtain ⟨t6, h6'⟩ : ∃ t, W = t5 + t := ⟨W - t5, by ring⟩
    subst h6'
    have h6 := hW
    have hbr := not_le.1 hbr
    have p5 : 0 < t5 := pos_of_mul_pos_right (by linarith) f0.le
    have p6 : 0 < t6 := pos_of_mul_pos_right (a := g.f) (by linarith) f0.le
    have good' : (210 - g.β) * t6 < g.a * t5 := by
      clear * - good h5 hW p5 p6 p2 p4
      bd g t5; bd g t6; bd g t4; linarith
    have b4 := mul_pos f0 p5; have b5 := mul_pos f0 p6; have b6 := mul_pos pa p5
    have b7 := mul_pos ef p6; have b8 := mul_pos β0 p6; have b9 := mul_pos mb p6; have b10 := mul_pos ef p5
    have f5 := h.flow00 (τ := σ) (τ' := σ + t5) σ0
      (Or.inr (Or.inl (forall_ne0.2 ⟨by linarith, by linarith⟩)))
      (fun s hs => by sg pa hs; linarith [hs.1, hs.2]) (fun s hs => by sg pa hs; linarith [hs.1, hs.2])
      (fun s hs => by sg e0 hs; linarith [hs.1, hs.2]) (fun s hs => by sg f0 hs; linarith [hs.1, hs.2])
    obtain ⟨m0, m1, m2, n0, n1, n2⟩ := f5 _ (right_mem_Icc.2 (by linarith))
    have f6 := h.flow02 (τ := σ + t5) (τ' := σ + t5 + t6) (by linarith)
      (Or.inl (forall_ne0.2 ⟨by linarith, by linarith⟩))
      (fun s hs => by sg β0 hs; linarith [hs.1, hs.2]) (fun s hs => by sg mb hs; linarith [hs.1, hs.2])
      (fun s hs => by sg f0 hs; linarith [hs.1, hs.2]) (fun s hs => by sg ef hs; linarith [hs.1, hs.2])
    obtain ⟨m0', m1', m2', n0', n1', n2'⟩ := f6 _ (right_mem_Icc.2 (by linarith))
    refine ⟨t5, t6, σ + t5 + t6, p5, p6.le, rfl, h6, Or.inr h5, fun s hs => ?_,
      h.crossing_of (by linarith) (by linarith) (by linarith) (by linarith),
      by linarith, by linarith, by linarith, by linarith⟩
    rcases le_total s (σ + t5) with k' | k'
    · obtain ⟨-, -, -, k0, k1, k2⟩ := f5 s ⟨hs.1, k'⟩; linarith [mul_pos ef (sub_pos.2 hs.2)]
    · obtain ⟨-, -, -, k0, k1, k2⟩ := f6 s ⟨k', hs.2.le⟩; linarith [mul_pos ef (sub_pos.2 hs.2)]

end HofbauerBR

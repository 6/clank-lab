import Et0l.Geometry.Edge.Replace
import Et0l.Geometry.RoutingProof

/-!
# The two tracks of an edge

The numbers are chosen in the order `Rg`, `t₁`, `ρ₁`, `ρ`, `Dc`, `n₀`. The tracks of the ambient
graph are shortened at both ends and projected to the group.
-/

namespace Et0l.Edge

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G}

namespace Dat

variable {X : Dat φ}

/-- Projection of two tracks that are bounded near both pieces. -/
theorem project {t t₁ Rg₀ Rg : ℕ} {R W : Bool → ℕ} {σ : Bool → Bool} {T : Bool → Set X.V}
    (hT : X.Two t₁ Rg₀ R σ T) (hS : ∀ v, X.Short t₁ (R v) (W v) v T)
    (h1 : ∀ v, Rg₀ + R v + W v ≤ Rg) (h2 : t + Rg ≤ t₁) (h3 : 2 * t₁ + X.s true ≤ X.ρ)
    (hn : ∀ a ≤ X.n, ∀ b ≤ X.n, dst φ (X.y false * X.u false a) (X.y true * X.u true b) ≤ t + Rg →
      0 < a ∧ 0 < b) :
    Tracks φ X.n t Rg X.β (fun v => R v + W v) X.D X.y X.u σ (fun τ => Vt.g '' T τ) := by
  have hφ := X.hφ
  have hD := X.hD
  have bIn : ∀ {x : X.V} {v} {a : G}, x.In v → a ∈ X.A v → dst φ a x.g ≤ 2 * t₁ → x.b = v :=
    fun hx ha h => b_of_In ha hx (h.trans (by omega))
  -- points near `A v` are close to the half
  have near : ∀ τ, ∀ x ∈ T τ, ∀ v, X.Cl t₁ v x → x.g ∈ Nb φ (R v + W v) (X.h v) := by
    intro τ x hx v hv
    obtain ⟨c, hc | hc, h⟩ := hT.tube_near τ x hx v hv
    · exact ⟨_, X.y_h v, (hS v τ x hx hv ⟨c, hc, h⟩).trans (by omega)⟩
    · exact ⟨c, hc, h.trans (by omega)⟩
  have tube : ∀ τ, ∀ x ∈ T τ, ∃ v, x.In v ∧ x.g ∈ Nb φ Rg (X.h v) := by
    intro τ x hx
    obtain ⟨v, hv, c, hc | hc, h⟩ := hT.tube τ x hx
    · have := h1 v
      exact ⟨v, hv, Nb.mono (by omega) le_rfl
        (near τ x hx v ⟨bIn hv hc (by omega), c, hc, by omega⟩)⟩
    · exact ⟨v, hv, c, hc, h.trans (by have := h1 v; omega)⟩
  have cl : ∀ τ, ∀ x ∈ T τ, ∀ v, dst φ (X.y v) x.g ≤ t → X.Cl t₁ v x := by
    intro τ x hx v h
    obtain ⟨v', hv', _, ⟨i, hi, rfl⟩, h'⟩ := tube τ x hx
    by_cases e : v' = v
    · subst e
      exact ⟨bIn hv' (X.y_A _) (by omega), _, X.y_A _, by omega⟩
    · exfalso
      have h5 := dst_tri hφ (X.y v) x.g (X.y v' * X.u v' i)
      rw [dst_comm hφ x.g] at h5
      have h6 : X.y v * X.u v 0 = X.y v := by simp [(X.hu v).zero]
      cases v <;> cases v'
      · exact e rfl
      · have := hn 0 (Nat.zero_le _) i hi (by rw [h6]; omega)
        omega
      · have := hn i hi 0 (Nat.zero_le _) (by rw [h6, dst_comm hφ]; omega)
        omega
      · exact e rfl
  have close : ∀ τ τ', ∀ x ∈ T τ, ∀ y ∈ T τ', ∀ d ≤ X.s true, dst φ x.g y.g ≤ d → X.Nr d x y := by
    intro τ τ' x hx y hy d hd h
    obtain ⟨v, hv, hxh⟩ := tube τ x hx
    obtain ⟨v', hv', hyh⟩ := tube τ' y hy
    have hy' := In_of_near hφ hxh hv' hyh (by omega)
    obtain ⟨w, hw, _⟩ := lift_near hφ hv hy' (Nb.mono le_rfl Set.subset_union_right hxh) (by omega)
    exact ⟨w, hw.trans h⟩
  refine ⟨fun τ => (hT.finite τ).image _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ
    obtain ⟨a, ha, c, hc, hl⟩ := hT.link τ
    have key : ∀ {v} {d : X.V}, d ∈ X.TT v (xor (σ v) τ) → d ∈ T τ →
        dst φ 1 ((X.y v)⁻¹ * d.g) ≤ R v + W v := by
      intro v d hd hdT
      have hA := X.Tm_sub _ _ hd.2
      have h0 : dst φ d.g d.g = 0 := dst_self _
      have := hS v τ d hdT ⟨bIn hd.1 hA (by omega), _, hA, by omega⟩ (sub_Nb _ _ hA)
      rw [← dst_mul (X.y v)]
      simp only [mul_one, mul_inv_cancel_left]; omega
    refine ⟨fun v => cond v ((X.y true)⁻¹ * c.g) ((X.y false)⁻¹ * a.g), fun v => ?_, ?_⟩
    · cases v
      · exact ⟨ha.2, key ha hl.left⟩
      · exact ⟨hc.2, key hc hl.right⟩
    · simpa using proj_link (T := Vt.g '' T τ) hl fun x hx => ⟨x, hx, rfl⟩
  · rintro τ _ ⟨x, hx, rfl⟩
    obtain ⟨v, _, _, ⟨i, hi, rfl⟩, h⟩ := tube τ x hx
    exact ⟨v, i, hi, h⟩
  · rintro τ v _ ⟨x, hx, rfl⟩ h
    obtain ⟨_, ⟨i, hi, rfl⟩, h'⟩ := near τ x hx v (cl τ x hx v h)
    exact ⟨i, hi, h'⟩
  · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    by_contra hcon
    exact hT.apart x hx y hy (close _ _ x hx y hy _ (X.s_ge true) (not_lt.1 hcon))
  · rintro v _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ h
    by_contra hcon
    exact hT.apart_near x hx y hy v (cl _ x hx v h)
      (close _ _ x hx y hy _ (X.s_le v) (not_lt.1 hcon))
  · rintro τ v _ ⟨x, hx, rfl⟩ h d hd
    by_contra hcon
    have hd' : X.y v * d ∈ X.Tm v (xor (σ v) !τ) := mul_mem_tr.2 hd
    obtain ⟨d', g1, g2⟩ := ex_A (X := X) (X.Tm_sub v _ hd')
    have hC := cl τ x hx v h
    have hsv := X.s_le v
    have hcon' : dst φ x.g d'.g ≤ X.s v := by rw [g1]; exact not_lt.1 hcon
    obtain ⟨w, hw, _⟩ := lift_near hφ (.inl hC.1) g2 (m := t) ⟨_, .inl (X.y_A v), h⟩ (by omega)
    exact hT.apart_term τ x hx v hC d' ⟨g2, g1 ▸ hd'⟩ ⟨w, hw.trans hcon'⟩

end Dat

theorem statement_of_routing (hR : Routing.Statement) : Statement := by
  obtain ⟨M, m', σ₀, hS⟩ := hR
  intro G _ k φ hφ
  let R₁ : Bd → ℕ := fun β => Dat.RB hφ m' β
  choose i₀ W m hfill using fun E : EndFam φ => fill_uniform hφ E (ballB E.β (R₁ E.β)) (R₁ E.β)
  refine ⟨m, fun E => R₁ E.β + W E, i₀, fun E hsl hΔ hH κ => ?_⟩
  -- the constants of the edge
  let s₁ := (E true).β.s
  let K₀ : Bool → ℕ := fun v => 10 * ((E v).β.q + (E v).β.l + det hφ (4000 * s₁) + (E v).β.Δ
    + 10000 * s₁ + 1)
  let K := K₀ false + K₀ true
  let β : Bool → Bd := fun v => (E v).β
  let e := (β false).e + (β true).e
  let δ := Dat.delta φ
  let lam : ℚ := 1 / (s₁ : ℚ)
  let c := Dat.cG hφ β
  let B : Bool → ℕ := fun v => ballB (β v) (R₁ (β v)) + R₁ (β v)
  let Rg₀ := s₁ * (100000 + M δ lam c e) + K + B false + B true
  let RW : Bool → ℕ := fun v => R₁ (β v) + W (E v)
  let Rg := Rg₀ + RW false + RW true
  refine ⟨Rg, fun t => ?_⟩
  let t₁ := t + Rg + s₁ + 2
  let σv : Bool → ℕ := fun v =>
    σ₀ δ lam c e (1 / ((β v).s : ℚ)) (cstB hφ (β v) (β v).s) (β v).e
  let sg := 2 * t₁ + σv false + σv true
  let mv : Bool → ℕ := fun v =>
    s₁ * (100000 + m' δ (1 / ((β v).s : ℚ)) (cstB hφ (β v) (β v).s) (β v).e)
  let ρ₁ := t₁ + s₁
  let ρ := 10 * K + 2 * ρ₁ + 2 * t₁ + s₁
  let Dc := ρ + 10 * K + 2 * ρ₁ + (s₁ * (2 * sg) + s₁ + 1) + t₁ + mv false + mv true
  let N : Bool → ℕ := fun v => (β v).far (Dc + ρ)
  refine ⟨N false + N true + κ (2 * ρ) + κ (t + Rg) + 1, fun n hn i hi y u hu hz hκ => ?_⟩
  have hN : ∀ v, N v ≤ N false + N true := fun v => by cases v <;> omega
  have hK₀ : ∀ v, K₀ v ≤ K := fun v => by cases v <;> simp only [K] <;> omega
  -- points of the glued region have large index
  have big : ∀ g ∈ glue φ (fun v => hs (y v) n (u v)) ρ, ∀ v, ∃ a ≤ n,
      dst φ (y v * u v a) g ≤ ρ ∧ n ≤ a + κ (2 * ρ) := by
    intro g hg
    obtain ⟨_, ⟨a, ha, rfl⟩, h1⟩ := hg false
    obtain ⟨_, ⟨b, hb, rfl⟩, h2⟩ := hg true
    have h3 := dst_tri hφ (y false * u false a) g (y true * u true b)
    rw [dst_comm hφ g] at h3
    have h4 := hκ (2 * ρ) a ha b hb (by omega)
    intro v
    cases v
    · exact ⟨a, ha, h1, by omega⟩
    · exact ⟨b, hb, h2, by omega⟩
  have hfar : ∀ v, ∀ a ∈ tr (y v) ((E v).L (i v)),
      ∀ g ∈ glue φ (fun v => hs (y v) n (u v)) ρ, Dc < dst φ a g := by
    intro v a ha g hg
    by_contra hcon
    obtain ⟨j, hj, h1, h2⟩ := big g hg v
    have h3 := dst_tri hφ a g (y v * u v j)
    rw [dst_comm hφ g] at h3
    have h4 := (hu v).far (Dc + ρ) j hj _ ha (by
      rw [← dst_mul (y v)]; simp only [mul_inv_cancel_left]; omega)
    have h5 := hN v
    have : N v = (E v).β.far (Dc + ρ) := rfl
    omega
  let X : Dat φ :=
    { hφ := hφ, β := β, H := fun v => (E v).H, L := fun v => (E v).L (i v)
      D := fun v => (E v).D (i v), y := y, u := u, n := n, ρ := ρ, ρ₁ := ρ₁, Dc := Dc, K := K
      hL := fun v => (E v).isEnd (i v), hu := hu, hz := hz
      s_pos := (E false).s_pos, s_lt := hsl, Δ_le := hΔ, H_le := hH
      le := fun v => (E v).le, sees := fun v => (E v).sees
      hK := hK₀
      hρ := by simp only [ρ]; omega
      hD := by simp only [Dc]; omega
      far := hfar }
  have hsv : ∀ v, σv v ≤ sg := fun v => by cases v <;> simp only [sg] <;> omega
  have hmv : ∀ v, t₁ + mv v ≤ Dc := fun v => by cases v <;> simp only [Dc] <;> omega
  have hBv : ∀ v, B v ≤ Rg₀ := fun v => by cases v <;> simp only [Rg₀] <;> omega
  have hRW : ∀ v, Rg₀ + RW v ≤ Rg := fun v => by cases v <;> simp only [Rg] <;> omega
  have hB₀ : ∀ v, ballB (β v) (R₁ (β v)) + R₁ (β v) = B v := fun v => rfl
  have ht₁ : t₁ = t + Rg + s₁ + 2 := rfl
  have hρ' : ρ = 10 * K + 2 * ρ₁ + 2 * t₁ + s₁ := rfl
  have hX : X.s true = s₁ := rfl
  obtain ⟨σ, T, hσ, hT⟩ := Dat.exists_two (X := X) hS (t := t₁) (s := sg) (Rg := Rg₀)
    (by show s₁ * (100000 + M δ lam c e) + K ≤ Rg₀; simp only [Rg₀]; omega)
    (by show Rg₀ ≤ ρ; have := hRW false; omega)
    (by simp only [sg]; omega) hsv
    (by show s₁ * (2 * sg) + s₁ + 1 ≤ Dc; simp only [Dc]; omega)
    (by show t₁ + s₁ ≤ ρ₁; exact le_rfl) hmv
  have fill := fun v => hfill (E v) (i v) (hi v) (σ v)
  have hB₁ : ∀ v, ballB (X.β v) (R₁ (β v)) + R₁ (β v) + X.s true + 2 ≤ t₁ := fun v => by
    have h1 := hBv v
    have h2 := hRW v
    have h3 : ballB (X.β v) (R₁ (β v)) + R₁ (β v) = B v := rfl
    omega
  obtain ⟨T₁, h1, h2, h3⟩ := Dat.replace hT false (fill false) (hB₁ false) (hBv false)
    (by show 2 * t₁ ≤ ρ; omega)
  obtain ⟨T₂, h4, h5, h6⟩ := Dat.replace h1 true (fill true) (hB₁ true) (hBv true)
    (by show 2 * t₁ ≤ ρ; omega)
  refine ⟨σ, _, hσ, Dat.project (W := fun v => W (E v)) h4 (fun v => ?_) (fun v => ?_)
    (t := t) (by omega) (by show 2 * t₁ + s₁ ≤ ρ; omega) fun a ha b hb h => ?_⟩
  · cases v
    · exact h6 false (by simp) _ h2
    · exact h5
  · have : RW v = R₁ (β v) + W (E v) := rfl
    have := hRW v
    show Rg₀ + R₁ (β v) + W (E v) ≤ Rg
    omega
  · have h7 := hκ (t + Rg) a ha b hb h
    change a ≤ n at ha
    change b ≤ n at hb
    omega

/-- The two tracks of an edge, from the theorem of Georgakopoulos and Papasoglu. -/
theorem goal (H : Routing.TwoPathsInput) : Statement := statement_of_routing (Routing.routing H)

end Et0l.Edge

import Et0l.Geometry.Edge.Main

/-!
# The steps of Appendix H as separate statements

Lemmas H.4, H.5, H.7, H.8 and H.9 of the paper, in the ambient graph of one edge at one large scale
(`X : Dat φ`). Lemmas H.3, H.6, H.10 and H.11 are `exists_detour`, `Dat.detour`, `fill_uniform` and
`Dat.replace`. The proofs only put together what `Edge.Main` uses.
-/

namespace Et0l.Edge

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G}

namespace Dat

variable (X : Dat φ)

/-- Local paths. -/
theorem localPaths {v : Bool} {p : X.V} (hp : p.In v) {m m' : ℕ} (hm : m + m' ≤ X.ρ) :
    (p.g ∈ Nb φ m (X.S v) → ∀ (q : X.V) (w : X.Y.Walk p q), w.length ≤ m' →
      ∀ x ∈ w.support, x.In v) ∧
    (p.g ∈ Nb φ m (X.S v) → ∀ q : X.V, q.In v → dst φ p.g q.g ≤ m' →
      X.Y.dist p q = dst φ p.g q.g) ∧
    (p.g ∈ Nb φ m (X.h v) → ∀ (v' : Bool) (q : X.V), q.In v' → q.g ∈ Nb φ m (X.h v') →
      dst φ p.g q.g ≤ m' → q.In v) ∧
    ∀ j j' : ℕ, p.g ∈ Nb φ j (X.A v) → j + j' ≤ X.Dc → ∀ (q : X.V) (w : X.Y.Walk p q),
      w.length ≤ j' → ∀ x ∈ w.support, x.In v ∧ x.g ∉ glue φ X.h X.ρ := by
  have hφ := X.hφ
  refine ⟨fun h q w hw x hx => ?_, fun h q hq hd => ?_, fun h v' q hq hq' hd => ?_,
    fun j j' hj hD q w hw x hx => ?_⟩
  · exact (In_walk hp h (Nr.of_mem hw hx) hm).1
  · obtain ⟨w, hw, -⟩ := lift_near hφ hp hq h (by omega)
    refine le_antisymm ((SimpleGraph.dist_le w).trans hw) ?_
    obtain ⟨w', hw'⟩ := X.conn.exists_walk_length_eq_dist p q
    exact hw' ▸ dst_le_amb hφ w'
  · exact In_of_near hφ h hq hq' (by omega)
  · obtain ⟨a, ha, h1⟩ := hj
    have hb : p.b = v := b_of_In ha hp (by omega)
    obtain ⟨h2, h3, -⟩ := X.core.stay hφ ha w hb (by omega) x hx
    exact ⟨.inl h2, h3⟩

/-- Local scales. -/
theorem localScales {v : Bool} {p : X.V} (hp : p.In v) {j : ℕ} (hj : p.g ∈ Nb φ j (X.A v)) :
    (∀ t : ℕ, j + X.s true * t ≤ X.Dc → ∀ (q : X.V) (w : X.Y.Walk p q),
      Routing.walkLen X.len w ≤ t → w.length ≤ X.s v * t) ∧
    (j + X.s true ≤ X.ρ₁ → ∀ (q : X.V) (w : X.Y.Walk p q), w.length ≤ X.s v →
      Routing.walkLen X.len w ≤ 1) := by
  have hφ := X.hφ
  have hD := X.hD
  obtain ⟨a, ha, h1⟩ := hj
  refine ⟨fun t ht q w hw => ?_, fun ht q w hw => ?_⟩
  · have hb : p.b = v := b_of_In ha hp (by omega)
    have h2 := length_le ((walkLen_ge w).trans hw)
    cases v with
    | true => exact h2
    | false =>
      refine length_le (v := false) ?_
      rw [← walkLen_low w]
      · exact hw
      · intro x hx hx'
        have := (X.core.stay hφ ha w hb (by omega) x hx).1
        rw [hx'.1] at this
        exact absurd this (by simp)
  · have hb : p.b = v := b_of_In ha hp (by omega)
    cases v with
    | false =>
      refine (walkLen_le w).trans ?_
      rw [div_le_one (X.sq_pos false)]
      exact_mod_cast hw
    | true =>
      rw [walkLen_high w, div_le_one (X.sq_pos true)]
      · exact_mod_cast hw
      · intro x hx
        obtain ⟨h2, _, h3⟩ := X.core.stay hφ ha w hb (by omega) x hx
        exact ⟨h2, a, ha, by omega⟩

/-- Ball tests: (R1) and (R2) for the set `CC`. -/
theorem ballTests :
    (∀ x : X.V, ∃ p : Bool → X.V, (∀ v, ∃ b, p v ∈ X.TT v b) ∧
      Link X.Y {q | q ∈ X.CC ∧ ¬ Routing.Near X.Y X.len 3000 x q} (p false) (p true)) ∧
    ∀ v b, ∃ p : Bool → X.V, (∀ v, ∃ b, p v ∈ X.TT v b) ∧
      Link X.Y {q | q ∈ X.CC ∧ ∀ d ∈ X.TT v b, ¬ Routing.Near X.Y X.len 3000 d q}
        (p false) (p true) :=
  ⟨fun x => X.test1 x, fun v b => X.test2 v b⟩

end Dat

/-- Growth. The first two functions give constants of the edge, the last two constants of one end.
None of them depends on `X` otherwise. -/
theorem growth (hφ : IsSymmGen φ) : ∃ (c p : (Bool → Bd) → ℕ) (c' p' : Bd → ℕ), ∀ X : Dat φ,
    (∀ (y : X.V) (t : ℕ), {x | x ∈ X.CC ∧ Routing.Near X.Y X.len t y x}.encard ≤
      (c X.β * (t + 1) ^ p X.β : ℕ)) ∧
    ∀ (v : Bool) (σ : ℕ), 2 * X.s true * σ + X.s true < X.Dc →
      ∀ y : X.V, (∃ o, o.In v ∧ o.g ∈ X.A v ∧ Routing.Near X.Y X.len σ o y) → ∀ t ≤ σ,
        {x | x ∈ X.CC ∧ Routing.Near X.Y X.len t y x}.encard ≤
          (c' (X.β v) * (t + 1) ^ p' (X.β v) : ℕ) := by
  refine ⟨fun β => Dat.cG hφ β, fun β => (β false).e + (β true).e, fun β => cstB hφ β β.s,
    fun β => β.e, fun X => ⟨fun y t => X.poly_all y t, fun v σ hσ y hy t ht => ?_⟩⟩
  obtain ⟨o, h1, h2, h3⟩ := hy
  exact (X.local' v (σ := σ) (by nlinarith)).poly y ⟨o, ⟨h1, h2⟩, h3⟩ t ht

/-- Tracks. `Rv` gives a constant of one end and `R` one of the edge. -/
theorem tracks (H : Routing.TwoPathsInput) (hφ : IsSymmGen φ) :
    ∃ (Rv : Bd → ℕ) (R : (Bool → Bd) → ℕ → ℕ), ∀ (β : Bool → Bd) (K t : ℕ), ∃ N : ℕ,
      ∀ X : Dat φ, X.β = β → X.K = K → N ≤ X.ρ₁ →
        ∃ σ T, σ false = true ∧ X.Two t (R β K) (fun v => Rv (β v)) σ T := by
  obtain ⟨M, m', σ₀, hS⟩ := Routing.routing H
  refine ⟨fun β => Dat.RB hφ m' β, fun β K => (β true).s * (100000 + M (Dat.delta φ)
    (1 / ((β true).s : ℚ)) (Dat.cG hφ β) ((β false).e + (β true).e)) + K, fun β K t => ?_⟩
  let Rg := (β true).s * (100000 + M (Dat.delta φ)
    (1 / ((β true).s : ℚ)) (Dat.cG hφ β) ((β false).e + (β true).e)) + K
  let σv : Bool → ℕ := fun v => σ₀ (Dat.delta φ) (1 / ((β true).s : ℚ)) (Dat.cG hφ β)
    ((β false).e + (β true).e) (1 / ((β v).s : ℚ)) (cstB hφ (β v) (β v).s) (β v).e
  let sg := 2 * t + σv false + σv true
  let mv : Bool → ℕ := fun v => (β true).s * (100000 + m' (Dat.delta φ) (1 / ((β v).s : ℚ))
    (cstB hφ (β v) (β v).s) (β v).e)
  refine ⟨Rg + ((β true).s * (2 * sg) + (β true).s + 1) + (t + (β true).s) + mv false + mv true, ?_⟩
  rintro X rfl rfl hN
  have hρ := X.hρ
  have hD := X.hD
  refine Dat.exists_two (X := X) hS (s := sg) (Rg := Rg) le_rfl (by omega) (by simp only [sg]; omega)
    (fun v => ?_) ?_ ?_ (fun v => ?_)
  · change σv v ≤ sg
    cases v <;> simp only [sg] <;> omega
  · change (X.β true).s * (2 * sg) + (X.β true).s + 1 ≤ X.Dc
    omega
  · change t + (X.β true).s ≤ X.ρ₁
    omega
  · change t + mv v ≤ X.Dc
    cases v <;> omega

end Et0l.Edge

/-- info: 'Et0l.Edge.Dat.localPaths' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Et0l.Edge.Dat.localPaths

/-- info: 'Et0l.Edge.Dat.localScales' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Et0l.Edge.Dat.localScales

/-- info: 'Et0l.Edge.Dat.ballTests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Et0l.Edge.Dat.ballTests

/-- info: 'Et0l.Edge.growth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Et0l.Edge.growth

/-- info: 'Et0l.Edge.tracks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Et0l.Edge.tracks

import Et0l.Geometry.Edge.Raw

/-!
# The tracks given by Proposition E.2
-/

namespace Et0l.Edge

open Et0l.Families

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G}

theorem countable_of_symmGen (hφ : IsSymmGen φ) : Countable G := by
  have : Function.Surjective (fun w : List (Fin k) => eval φ w) := fun g => exists_word hφ g
  exact this.countable

theorem near_symm {V : Type} {Y : SimpleGraph V} {len : Sym2 V → ℚ} {r : ℚ} {u v : V}
    (h : Routing.Near Y len r u v) : Routing.Near Y len r v u := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w.reverse, by simpa [Routing.walkLen] using hw⟩

namespace Dat

variable (X : Dat φ)

/-- `x` lies on the side `v`, at distance at most `t` from the piece `A v`. -/
def Cl (t : ℕ) (v : Bool) (x : X.V) : Prop := x.b = v ∧ ∃ a ∈ X.A v, dst φ a x.g ≤ t

/-- Two tracks in the ambient graph. The track `T τ` ends at `v` in the terminal with the sign
`xor (σ v) τ`. -/
structure Two (t Rg : ℕ) (R : Bool → ℕ) (σ : Bool → Bool) (T : Bool → Set X.V) : Prop where
  finite : ∀ τ, (T τ).Finite
  link : ∀ τ, ∃ a ∈ X.TT false (xor (σ false) τ), ∃ c ∈ X.TT true (xor (σ true) τ),
    Link X.Y (T τ) a c
  tube : ∀ τ, ∀ x ∈ T τ, ∃ v, x.In v ∧ x.g ∈ Nb φ Rg (X.S v)
  tube_near : ∀ τ, ∀ x ∈ T τ, ∀ v, X.Cl t v x → x.g ∈ Nb φ (R v) (X.S v)
  apart : ∀ x ∈ T false, ∀ y ∈ T true, ¬ X.Nr (X.s false) x y
  apart_near : ∀ x ∈ T false, ∀ y ∈ T true, ∀ v, X.Cl t v x → ¬ X.Nr (X.s v) x y
  apart_term : ∀ τ, ∀ x ∈ T τ, ∀ v, X.Cl t v x → ∀ d ∈ X.TT v (xor (σ v) !τ), ¬ X.Nr (X.s v) x d

variable {X}

/-- A walk near the core that starts on a side stays on it. -/
theorem In_walk {v : Bool} {p x : X.V} {m d : ℕ} (hp : p.In v) (hm : p.g ∈ Nb φ m (X.S v))
    (h : X.Nr d p x) (hd : m + d ≤ X.ρ) : x.In v ∧ x.g ∈ Nb φ (m + d) (X.S v) := by
  have hφ := X.hφ
  obtain ⟨w, hw⟩ := h
  refine ⟨?_, Nb.step hφ hm ((dst_le_amb hφ w).trans hw)⟩
  induction w generalizing m d with
  | nil => exact hp
  | @cons p c q e w ih =>
    simp only [SimpleGraph.Walk.length_cons] at hw
    have h1 := ((cay_adj hφ).1 e.1).2
    have hc : c.g ∈ Nb φ (m + 1) (X.S v) := Nb.step hφ hm h1
    refine ih (m := m + 1) (d := d - 1) ?_ hc (by omega) (by omega)
    by_cases hcv : c.b = v
    · exact .inl hcv
    by_cases hcg : c.g ∈ glue φ X.h X.ρ
    · exact .inr hcg
    have hpg : p.g ∈ glue φ X.h X.ρ := by
      rcases hp with hp | hp
      · rcases e.2 with e | e | e
        · exact (hcv (e ▸ hp)).elim
        · exact e
        · exact (hcg e).elim
      · exact hp
    have hD := X.hD
    have hK := X.K_le v
    have hcp : dst φ c.g p.g ≤ 1 := ((cay_adj hφ).1 e.1.symm).2
    have half : ∀ v', c.g ∈ Nb φ X.ρ (X.S v') → c.g ∈ Nb φ X.ρ (X.h v') := by
      rintro v' ⟨a, ha | ha, h2⟩
      · have := X.core.far v' a ha _ hpg
        have := dst_tri hφ a c.g p.g
        omega
      · exact ⟨a, ha, h2⟩
    refine (hcg fun b => ?_).elim
    by_cases hb : b = v
    · exact hb ▸ half v (Nb.mono (by omega) le_rfl hc)
    · have : b = c.b := by cases b <;> cases v <;> cases h : c.b <;> simp_all
      exact this ▸ half _ c.g_mem

theorem TT_eq (v b : Bool) : X.TT v b = X.DD (cond v (cond b 2 3) (cond b 0 1)) := by
  cases v <;> cases b <;> rfl

theorem Cl.nr {t : ℕ} {v : Bool} {x : X.V} (h : X.Cl t v x) (ht : t ≤ X.ρ) :
    ∃ o ∈ X.Om v, X.Nr t o x := by
  obtain ⟨h1, a, ha, h2⟩ := h
  obtain ⟨o, rfl, ho⟩ := ex_A (X := X) ha
  obtain ⟨w, hw, _⟩ := lift_near X.hφ ho (.inl h1) (m := 0) (sub_Nb _ _ (.inl ha)) (by omega)
  exact ⟨o, ⟨ho, ha⟩, w, hw.trans h2⟩

/-- the radius of the tube at the end `v` -/
noncomputable def RB (hφ : IsSymmGen φ) (m' : ℕ → ℚ → ℕ → ℕ → ℕ) (β : Bd) : ℕ :=
  β.s * (100000 + m' (delta φ) (1 / (β.s : ℚ)) (cstB hφ β β.s) β.e) + etaB hφ β

/-- Two tracks. -/
theorem exists_two {M m' : ℕ → ℚ → ℕ → ℕ → ℕ} {σ₀ : ℕ → ℚ → ℕ → ℕ → ℚ → ℕ → ℕ → ℕ}
    (hS : ∀ (V : Type) [Countable V] (Y : SimpleGraph V) (len : Sym2 V → ℚ) (C : Set V)
      (D : Fin 4 → Set V) (δ : ℕ) (lam : ℚ) (c p : ℕ), Routing.Setup Y len C D δ lam c p →
    ∃ j j' : Fin 4, ((j = 2 ∧ j' = 3) ∨ (j = 3 ∧ j' = 2)) ∧
    ∃ a ∈ D 0, ∃ z ∈ D j, ∃ a' ∈ D 1, ∃ z' ∈ D j', ∃ (P : Y.Walk a z) (Q : Y.Walk a' z'),
      Routing.Far Y len 1 {x | x ∈ P.support} {x | x ∈ Q.support} ∧
      Routing.Far Y len 1 {x | x ∈ P.support} (D 1 ∪ D j') ∧
      Routing.Far Y len 1 {x | x ∈ Q.support} (D 0 ∪ D j) ∧
      (∀ x, x ∈ P.support ∨ x ∈ Q.support →
        ∃ y ∈ C, Routing.Near Y len (100000 + M δ lam c p) y x) ∧
      ∀ (Ω : Set V) (σ : ℕ) (lam' : ℚ) (c' p' : ℕ), Routing.Local Y len C Ω σ lam' c' p' →
        σ₀ δ lam c p lam' c' p' ≤ σ →
        ∀ x, x ∈ P.support ∨ x ∈ Q.support → (∃ o ∈ Ω, Routing.Near Y len (σ / 2) o x) →
          ∃ y ∈ C, Routing.Near Y len (100000 + m' δ lam' c' p') y x)
    {t s Rg : ℕ}
    (hRg : X.s true * (100000 + M (delta φ) (1 / (X.s true : ℚ)) (cG X.hφ X.β)
      ((X.β false).e + (X.β true).e)) + X.K ≤ Rg) (hRg' : Rg ≤ X.ρ)
    (hs : 2 * t ≤ s) (hs' : ∀ v, σ₀ (delta φ) (1 / (X.s true : ℚ)) (cG X.hφ X.β)
      ((X.β false).e + (X.β true).e) (1 / (X.s v : ℚ)) (cstB X.hφ (X.β v) (X.s v)) (X.β v).e ≤ s)
    (hD1 : X.s true * (2 * s) + X.s true + 1 ≤ X.Dc) (ht : t + X.s true ≤ X.ρ₁)
    (hD2 : ∀ v, t + X.s true * (100000 + m' (delta φ) (1 / (X.s v : ℚ))
      (cstB X.hφ (X.β v) (X.s v)) (X.β v).e) ≤ X.Dc) :
    ∃ σ T, σ false = true ∧ X.Two t Rg (fun v => RB X.hφ m' (X.β v)) σ T := by
  have hφ := X.hφ
  have := countable_of_symmGen hφ
  have : Countable X.V := Subtype.countable
  obtain ⟨j, j', hj, a, ha, z, hz, a', ha', z', hz', P, Q, f1, f2, f3, f4, f5⟩ :=
    hS X.V X.Y X.len X.CC X.DD _ _ _ _ X.setup
  have hρ := X.hρ
  have hD := X.hD
  -- both tracks at once
  let σ : Bool → Bool := fun v => cond v (decide (j = 2)) true
  let T : Bool → Set X.V := fun τ => cond τ {x | x ∈ Q.support} {x | x ∈ P.support}
  have hT : ∀ τ, ∀ x ∈ T τ, x ∈ P.support ∨ x ∈ Q.support := by
    intro τ x hx; cases τ
    · exact .inl hx
    · exact .inr hx
  have own : ∀ τ, ∃ a ∈ X.TT false (xor (σ false) τ), ∃ c ∈ X.TT true (xor (σ true) τ),
      Link X.Y (T τ) a c := by
    intro τ
    cases τ
    · refine ⟨a, ha, z, ?_, P, fun x hx => hx⟩
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hz
    · refine ⟨a', ha', z', ?_, Q, fun x hx => hx⟩
      rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hz'
  have oth : ∀ τ, ∀ x ∈ T τ, ∀ v, ∀ d ∈ X.TT v (xor (σ v) !τ),
      ¬ Routing.Near X.Y X.len 1 x d := by
    intro τ x hx v d hd
    cases τ
    · refine f2 x hx d ?_
      cases v
      · exact .inl hd
      · refine .inr ?_
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hd
    · refine f3 x hx d ?_
      cases v
      · exact .inl hd
      · refine .inr ?_
        rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hd
  have cl : ∀ {x y : X.V} {v}, X.Cl t v x → X.Nr (X.s v) x y → Routing.Near X.Y X.len 1 x y := by
    rintro x y v ⟨h1, b, hb, h2⟩ h
    exact Near_of_Nr' hb h1 (by omega) h
  refine ⟨σ, T, rfl, ?_, own, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ
    cases τ
    · exact P.support.finite_toSet
    · exact Q.support.finite_toSet
  · intro τ x hx
    obtain ⟨y, ⟨v, h1, h2⟩, h3⟩ := f4 x (hT τ x hx)
    have h4 := Nr_of_Near (t := 100000 + M (delta φ) (1 / (X.s true : ℚ)) (cG X.hφ X.β)
      ((X.β false).e + (X.β true).e)) (by exact_mod_cast h3)
    have hη := X.η_le v
    obtain ⟨h5, h6⟩ := In_walk h1 h2 h4 (by omega)
    exact ⟨v, h5, Nb.mono (by omega) le_rfl h6⟩
  · intro τ x hx v hv
    have hsv := X.s_le v
    obtain ⟨o, ho, w, hw⟩ := hv.nr (by omega)
    have h1 : Routing.Near X.Y X.len (s / 2) o x := by
      refine ⟨w, (walkLen_le w).trans ?_⟩
      have h2 : (w.length : ℚ) / X.s false ≤ w.length :=
        div_le_self (by positivity) (by exact_mod_cast X.s_pos)
      have h3 : (2 * w.length : ℚ) ≤ s := by exact_mod_cast (by omega : 2 * w.length ≤ s)
      linarith
    obtain ⟨y, ⟨v', g1, g2⟩, g3⟩ := f5 (X.Om v) s _ _ _ (X.local' v hD1) (hs' v) x (hT τ x hx)
      ⟨o, ho, h1⟩
    obtain ⟨hb, b, hb', hbx⟩ := hv
    have g4 := Nr_of_Near' (t := 100000 + m' (delta φ) (1 / (X.s v : ℚ))
      (cstB X.hφ (X.β v) (X.s v)) (X.β v).e) hb' hb (by have := hD2 v; omega)
      (by exact_mod_cast near_symm g3)
    obtain ⟨g5, g6⟩ := g4.stay hb' hb (by
      have := hD2 v
      have := Nat.mul_le_mul_right (100000 + m' (delta φ) (1 / (X.s v : ℚ))
        (cstB X.hφ (X.β v) (X.s v)) (X.β v).e) hsv
      omega)
    by_cases e : v = v'
    · subst e
      have := Nb.step hφ g2 g4.symm.dst
      rwa [add_comm] at this
    · exact (not_In e g5 g6 g1).elim
  · exact fun x hx y hy h => f1 x hx y hy (Near_of_Nr h)
  · exact fun x hx y hy v hv h => f1 x hx y hy (cl hv h)
  · exact fun τ x hx v hv d hd h => oth τ x hx v d hd (cl hv h)

end Dat
end Et0l.Edge

import Et0l.Geometry.Edge.Route
import Et0l.Geometry.Edge.Fill

/-!
# Replacing the parts of the tracks near a piece `A v`
-/

namespace Et0l.Edge

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G}

/-- radius of the ball in which records are taken -/
def ballB (β : Bd) (R : ℕ) : ℕ := β.l * β.far (2 * R + β.s + 1) + 2 * R + β.s + 2

namespace Dat

variable {X : Dat φ}

/-- the tracks are bounded near `A v` -/
def Short (X : Dat φ) (t R W : ℕ) (v : Bool) (T : Bool → Set X.V) : Prop :=
  ∀ τ, ∀ x ∈ T τ, X.Cl t v x → x.g ∈ Nb φ R (X.A v) → dst φ (X.y v) x.g ≤ W

/-- Points close to `A v` and points close to the half are far from each other outside a ball. -/
theorem interface {v : Bool} {R : ℕ} {g g' : G} (hg : g ∈ Nb φ R (X.A v))
    (hB : ¬ dst φ (X.y v) g ≤ ballB (X.β v) R) (hg' : g' ∈ Nb φ R (X.h v)) :
    X.s v + 1 < dst φ g g' := by
  have hφ := X.hφ
  by_contra hcon
  obtain ⟨a, ha, h1⟩ := hg
  obtain ⟨_, ⟨i, hi, rfl⟩, h2⟩ := hg'
  have h3 := dst_tri hφ a g g'
  have h4 := dst_tri hφ a g' (X.y v * X.u v i)
  rw [dst_comm hφ g'] at h4
  have hs : (X.β v).s = X.s v := rfl
  have h5 : dst φ ((X.y v)⁻¹ * a) (X.u v i) ≤ 2 * R + (X.β v).s + 1 := by
    rw [← dst_mul (X.y v)]; simp only [mul_inv_cancel_left]; omega
  have h6 := (X.hu v).far _ i hi _ ha h5
  have h7 : ∀ i ≤ X.n, dst φ 1 (X.u v i) ≤ (X.β v).l * i := by
    intro i
    induction i with
    | zero => intro _; rw [(X.hu v).zero, dst_self]; omega
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have h2 := (X.hu v).step i (by omega)
      have h3 := dst_tri hφ 1 (X.u v i) (X.u v (i + 1))
      rw [Nat.mul_succ]; omega
  have h8 := h7 i hi
  have h9 : (X.β v).l * i ≤ (X.β v).l * (X.β v).far (2 * R + (X.β v).s + 1) :=
    Nat.mul_le_mul_left _ h6
  have h10 : dst φ (X.y v) (X.y v * X.u v i) = dst φ 1 (X.u v i) := by
    rw [← dst_mul (X.y v) 1, mul_one]
  have h11 := dst_tri hφ (X.y v) (X.y v * X.u v i) g'
  have h12 := dst_tri hφ (X.y v) g' g
  rw [dst_comm hφ g' g] at h12
  rw [ballB] at hB
  omega

/-- the zone in which the tracks are changed -/
def Zo (X : Dat φ) (R : ℕ) (v : Bool) (x : X.V) : Prop :=
  x.b = v ∧ (dst φ (X.y v) x.g ≤ ballB (X.β v) R ∨ x.g ∈ Nb φ R (X.A v))

theorem replace {t Rg : ℕ} {R : Bool → ℕ} {σ : Bool → Bool} {T : Bool → Set X.V}
    (hT : X.Two t Rg R σ T) (v : Bool) {W : ℕ}
    (hfill : ∀ F, Fil φ (X.L v) (X.D v) (ballB (X.β v) (R v)) (R v) (X.β v).s (σ v) F →
      ∃ F', Fil φ (X.L v) (X.D v) (ballB (X.β v) (R v)) (R v) (X.β v).s (σ v) F' ∧
        rcd φ (X.D v) (ballB (X.β v) (R v)) (σ v) F' = rcd φ (X.D v) (ballB (X.β v) (R v)) (σ v) F
        ∧ ∀ τ, ∀ g ∈ F' τ, dst φ 1 g ≤ W)
    (ht : ballB (X.β v) (R v) + R v + X.s true + 2 ≤ t) (hg : ballB (X.β v) (R v) + R v ≤ Rg)
    (hρ : 2 * t ≤ X.ρ) :
    ∃ T', X.Two t Rg R σ T' ∧ X.Short t (R v) W v T' ∧
      ∀ v' ≠ v, ∀ W', X.Short t (R v') W' v' T → X.Short t (R v') W' v' T' := by
  classical
  have hφ := X.hφ
  have hD := X.hD
  have hsv := X.s_le v
  set B := ballB (X.β v) (R v) with hB
  -- relative coordinates
  have rel : ∀ g g', dst φ ((X.y v)⁻¹ * g) ((X.y v)⁻¹ * g') = dst φ g g' := dst_tr _
  have rel1 : ∀ g, dst φ 1 ((X.y v)⁻¹ * g) = dst φ (X.y v) g := fun g => by
    rw [← rel (X.y v), inv_mul_cancel]
  -- near `A v`
  have pt : ∀ {a g : G}, a ∈ X.A v → dst φ a g ≤ t → g ∈ side φ X.A X.h X.ρ v := fun ha h =>
    ⟨_, .inl ha, h.trans (by omega)⟩
  have bIn : ∀ {x : X.V} {a : G}, x.In v → a ∈ X.A v → dst φ a x.g ≤ 2 * t → x.b = v :=
    fun hx ha h => b_of_In ha hx (h.trans (by omega))
  have zoA : ∀ {g : G}, dst φ (X.y v) g ≤ B ∨ g ∈ Nb φ (R v) (X.A v) →
      ∃ a ∈ X.A v, dst φ a g ≤ B + R v := by
    rintro g (h | ⟨a, ha, h⟩)
    · exact ⟨_, X.y_A v, by omega⟩
    · exact ⟨a, ha, by omega⟩
  have zoCl : ∀ {x : X.V}, X.Zo (R v) v x → X.Cl t v x := by
    rintro x ⟨h1, h2⟩
    obtain ⟨a, ha, h⟩ := zoA h2
    exact ⟨h1, a, ha, by omega⟩
  -- a point that leaves the zone
  have leave : ∀ {τ} {x x' : X.V}, x ∈ T τ → ¬ X.Zo (R v) v x → X.Zo (R v) v x' →
      X.Nr (X.s v) x' x → dst φ (X.y v) x'.g ≤ B := by
    intro τ x x' hx hxZ hx' hn
    obtain ⟨a, ha, h1⟩ := zoA hx'.2
    obtain ⟨h2, h3⟩ := hn.stay ha hx'.1 (by omega)
    have h4 := hn.dst
    have h5 := dst_tri hφ a x'.g x.g
    obtain ⟨c, hc | hc, h6⟩ := hT.tube_near τ x hx v ⟨h2, a, ha, by omega⟩
    · exact (hxZ ⟨h2, .inr ⟨c, hc, h6⟩⟩).elim
    · by_contra hcon
      have := interface (hx'.2.resolve_left hcon) hcon ⟨c, hc, h6⟩
      omega
  -- short distances near `A v` in the group and in the ambient graph
  have lift : ∀ {x x' : X.V}, x.b = v → x'.b = v → (∃ a ∈ X.A v, dst φ a x.g ≤ B + R v) →
      dst φ x.g x'.g ≤ X.s v → X.Nr (X.s v) x x' := by
    rintro x x' h1 h2 ⟨a, ha, h3⟩ h4
    obtain ⟨w, hw, _⟩ := lift_near hφ (.inl h1) (.inl h2) (m := B + R v) ⟨a, .inl ha, h3⟩
      (by omega)
    exact ⟨w, hw.trans h4⟩
  let F : Bool → Set G := fun τ => {g | ∃ x ∈ T τ, X.Zo (R v) v x ∧ g = (X.y v)⁻¹ * x.g}
  have hsB : (X.β v).s = X.s v := rfl
  have hF : Fil φ (X.L v) (X.D v) B (R v) (X.β v).s (σ v) F := by
    refine ⟨fun τ => ?_, ?_, ?_, ?_⟩
    · refine ((hT.finite τ).image fun x => (X.y v)⁻¹ * x.g).subset ?_
      rintro _ ⟨x, hx, _, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro τ _ ⟨x, hx, h, rfl⟩
      refine h.2.imp (fun h => by rw [rel1]; exact h) ?_
      rintro ⟨a, ha, h'⟩
      exact ⟨_, ha, by rw [rel]; exact h'⟩
    · rintro _ ⟨x, hx, h, rfl⟩ _ ⟨x', hx', h', rfl⟩
      rw [rel]
      by_contra hcon
      exact hT.apart_near x hx x' hx' v (zoCl h) (lift h.1 h'.1 (zoA h.2) (by omega))
    · rintro τ _ ⟨x, hx, h, rfl⟩ d hd
      by_contra hcon
      have hd' : X.y v * d ∈ X.Tm v (xor (σ v) !τ) := mul_mem_tr.2 hd
      obtain ⟨d', h1, h2⟩ := ex_A (X := X) (X.Tm_sub v _ hd')
      have h3 : d'.b = v := bIn h2 (h1 ▸ X.Tm_sub v _ hd') (by rw [h1, dst_self]; omega)
      refine hT.apart_term τ x hx v (zoCl h) d' ⟨h2, h1 ▸ hd'⟩ (lift h.1 h3 (zoA h.2) ?_)
      rw [← rel, h1, inv_mul_cancel_left]
      omega
  obtain ⟨F', hF', hrec, hW⟩ := hfill F hF
  let New : Bool → Set X.V := fun τ => {x | x.In v ∧ (X.y v)⁻¹ * x.g ∈ F' τ}
  let T' : Bool → Set X.V := fun τ => {x | x ∈ T τ ∧ ¬ X.Zo (R v) v x} ∪ New τ
  -- facts on new points
  have newZ : ∀ {τ x}, x ∈ New τ → X.Zo (R v) v x := by
    rintro τ x ⟨h1, h2⟩
    have h3 : dst φ (X.y v) x.g ≤ B ∨ x.g ∈ Nb φ (R v) (X.A v) := by
      refine (hF'.sub τ _ h2).imp (fun h => by rw [← rel1]; exact h) ?_
      rintro ⟨a, ha, h'⟩
      refine ⟨X.y v * a, mul_mem_tr.2 ha, ?_⟩
      rw [← rel]; simpa using h'
    obtain ⟨a, ha, h4⟩ := zoA h3
    exact ⟨bIn h1 ha (by omega), h3⟩
  have recM : ∀ τ (x : Bl φ B), x.1 ∈ F' τ ↔ x.1 ∈ F τ := by
    intro τ x
    have := congrArg (fun r => r.1) (congrFun hrec τ)
    exact Set.ext_iff.1 this x
  have recL : ∀ τ (x y : Bl φ B), Link (cay φ) (F' τ) x.1 y.1 ↔ Link (cay φ) (F τ) x.1 y.1 := by
    intro τ x y
    have := congrArg (fun r => r.2.1) (congrFun hrec τ)
    exact Set.ext_iff.1 this (x, y)
  have recD : ∀ τ (x : Bl φ B), (∃ d ∈ X.D v (xor (σ v) τ), Link (cay φ) (F' τ) x.1 d) ↔
      ∃ d ∈ X.D v (xor (σ v) τ), Link (cay φ) (F τ) x.1 d := by
    intro τ x
    have := congrArg (fun r => r.2.2) (congrFun hrec τ)
    exact Set.ext_iff.1 this x
  have newOld : ∀ {τ x}, x ∈ New τ → dst φ (X.y v) x.g ≤ B → x ∈ T τ := by
    intro τ x hx hxB
    have h1 := (recM τ ⟨(X.y v)⁻¹ * x.g, by rw [rel1]; exact hxB⟩).1 hx.2
    obtain ⟨x', hx', h2, h3⟩ := h1
    have : x = x' := Vt.ext' (mul_left_cancel h3) ((newZ hx).1.trans h2.1.symm)
    exact this ▸ hx'
  have oldNew : ∀ {τ x}, x ∈ T τ → X.Zo (R v) v x → dst φ (X.y v) x.g ≤ B → x ∈ New τ := by
    intro τ x hx h hxB
    exact ⟨.inl h.1, (recM τ ⟨(X.y v)⁻¹ * x.g, by rw [rel1]; exact hxB⟩).2 ⟨x, hx, h, rfl⟩⟩
  -- the separation at a new point
  have sep : ∀ τ x y, x ∈ New τ → y ∈ T' (!τ) → ¬ X.Nr (X.s v) x y := by
    intro τ x y hx hy h
    have hxZ := newZ hx
    rcases hy with ⟨hy, hyZ⟩ | hy
    · have h1 := newOld hx (leave hy hyZ hxZ h)
      cases τ
      · exact hT.apart_near x h1 y hy v (zoCl hxZ) h
      · obtain ⟨a, ha, h2⟩ := zoA hxZ.2
        obtain ⟨h3, _⟩ := h.stay ha hxZ.1 (by omega)
        have h4 := dst_tri hφ a x.g y.g
        have h5 := h.dst
        exact hT.apart_near y hy x h1 v ⟨h3, a, ha, by omega⟩ h.symm
    · have h1 := h.dst
      rw [← rel] at h1
      cases τ
      · have := hF'.apart _ hx.2 _ hy.2
        omega
      · have := hF'.apart _ hy.2 _ hx.2
        rw [dst_comm hφ] at this
        omega
  have hs0 : X.s false ≤ X.s v := X.s_ge v
  have newF : ∀ {v' x τ}, v' ≠ v → x.b = v' → x ∉ New τ := fun h1 h2 h3 =>
    h1 (h2.symm.trans (newZ h3).1)
  -- lifting links
  have liftF : ∀ {τ} {x y : X.V}, x.b = v → y.b = v →
      Link (cay φ) (F' τ) ((X.y v)⁻¹ * x.g) ((X.y v)⁻¹ * y.g) → Link X.Y (T' τ) x y := by
    intro τ x y hx hy h
    have h1 := link_tr (T := tr (X.y v) (F' τ)) (X.y v) (fun g hg => mul_mem_tr.2 hg) h
    simp only [mul_inv_cancel_left] at h1
    refine (lift_link (v := v) h1 ?_ (.inl hx) (.inl hy)).mono fun p hp => .inr ⟨hp.1, hp.2⟩
    intro g hg
    have h2 : dst φ (X.y v) g ≤ B ∨ ∃ a ∈ X.A v, dst φ a g ≤ R v := by
      refine (hF'.sub τ _ hg).imp (fun h => by rw [← rel1]; exact h) ?_
      rintro ⟨a, ha, h'⟩
      refine ⟨X.y v * a, mul_mem_tr.2 ha, ?_⟩
      rw [← rel]; simpa using h'
    rcases h2 with h2 | ⟨a, ha, h2⟩
    · exact pt (X.y_A v) (by omega)
    · exact pt ha (by omega)
  -- the new track reaches the terminal
  have reach : ∀ τ (c a : X.V), c.b ≠ v → a ∈ X.TT v (xor (σ v) τ) → Link X.Y (T τ) c a →
      ∃ a' ∈ X.TT v (xor (σ v) τ), Link X.Y (T' τ) c a' := by
    intro τ c a hc ha hl
    have haA := X.Tm_sub v _ ha.2
    have haZ : X.Zo (R v) v a :=
      ⟨bIn ha.1 haA (by rw [dst_self]; omega), .inr (sub_Nb _ _ haA)⟩
    obtain ⟨w, hw⟩ := hl
    have main : ∀ {p q : X.V} (w : X.Y.Walk p q), (∀ x ∈ w.support, x ∈ T τ) → q = a →
        ((¬ X.Zo (R v) v p ∧ Link X.Y (T' τ) c p) ∨ (X.Zo (R v) v p ∧ ∃ e : X.V, e.b = v ∧
          dst φ (X.y v) e.g ≤ B ∧ Link (cay φ) (F τ) ((X.y v)⁻¹ * e.g) ((X.y v)⁻¹ * p.g) ∧
          Link X.Y (T' τ) c e)) →
        ∃ a' ∈ X.TT v (xor (σ v) τ), Link X.Y (T' τ) c a' := by
      intro p q w
      induction w with
      | nil =>
        rintro _ rfl (⟨h, _⟩ | ⟨_, e, h1, h2, h3, h4⟩)
        · exact (h haZ).elim
        · obtain ⟨d, hd, h5⟩ := (recD τ ⟨(X.y v)⁻¹ * e.g, by rw [rel1]; exact h2⟩).2
            ⟨_, ha.2, h3⟩
          have hd' : X.y v * d ∈ X.Tm v (xor (σ v) τ) := mul_mem_tr.2 hd
          obtain ⟨d', g1, g2⟩ := ex_A (X := X) (X.Tm_sub v _ hd')
          have g3 : d'.b = v := bIn g2 (g1 ▸ X.Tm_sub v _ hd') (by rw [g1, dst_self]; omega)
          refine ⟨d', ⟨g2, g1 ▸ hd'⟩, h4.trans (liftF h1 g3 ?_)⟩
          rw [g1, inv_mul_cancel_left]; exact h5
      | @cons p p' q e w ih =>
        intro hw hq hinv
        have hp : p ∈ T τ := hw p (by simp)
        have hp' : p' ∈ T τ := hw p' (by simp)
        have hsp := X.s_pos' v
        have e1 : X.Nr (X.s v) p p' := ⟨.cons e .nil, by simp; omega⟩
        refine ih (fun x hx => hw x (by simp [hx])) hq ?_
        by_cases hZ' : X.Zo (R v) v p'
        · refine .inr ⟨hZ', ?_⟩
          have hFp' : (X.y v)⁻¹ * p'.g ∈ F τ := ⟨p', hp', hZ', rfl⟩
          rcases hinv with ⟨hZ, h1⟩ | ⟨hZ, e', h1, h2, h3, h4⟩
          · have hB' := leave hp hZ hZ' e1.symm
            exact ⟨p', hZ'.1, hB', .refl hFp', h1.trans (.cons e h1.right
              (.refl (.inr (oldNew hp' hZ' hB'))))⟩
          · refine ⟨e', h1, h2, h3.trans (.cons ?_ h3.right (.refl hFp')), h4⟩
            refine (cay_adj hφ).2 ⟨fun h => e.1.ne (mul_left_cancel h), ?_⟩
            rw [rel]; exact ((cay_adj hφ).1 e.1).2
        · refine .inl ⟨hZ', ?_⟩
          have hT' : p' ∈ T' τ := .inl ⟨hp', hZ'⟩
          rcases hinv with ⟨hZ, h1⟩ | ⟨hZ, e', h1, h2, h3, h4⟩
          · exact h1.trans (.cons e h1.right (.refl hT'))
          · have hB' := leave hp' hZ' hZ e1
            have h5 := (recL τ ⟨(X.y v)⁻¹ * e'.g, by rw [rel1]; exact h2⟩
              ⟨(X.y v)⁻¹ * p.g, by rw [rel1]; exact hB'⟩).2 h3
            have h6 := h4.trans (liftF h1 hZ.1 h5)
            exact h6.trans (.cons e h6.right (.refl hT'))
    have hcZ : ¬ X.Zo (R v) v c := fun h => hc h.1
    exact main w hw rfl (.inl ⟨hcZ, .refl (.inl ⟨hw c w.start_mem_support, hcZ⟩)⟩)
  refine ⟨T', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro τ
    refine ((hT.finite τ).subset fun x hx => hx.1).union ?_
    refine Set.Finite.of_finite_image (f := fun x : X.V => (X.y v)⁻¹ * x.g)
      ((hF'.fin τ).subset ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩; exact hx.2
    · exact fun x hx y hy h => hx.1.unique hy.1 (mul_left_cancel h)
  · intro τ
    obtain ⟨a, ha, c, hc, hl⟩ := hT.link τ
    have bT : ∀ {v' b} {d : X.V}, d ∈ X.TT v' b → d.b = v' := fun hd =>
      b_of_In (X.Tm_sub _ _ hd.2) hd.1 (by rw [dst_self]; omega)
    cases v
    · obtain ⟨a', h1, h2⟩ := reach τ c a (by rw [bT hc]; simp) ha hl.symm
      exact ⟨a', h1, c, hc, h2.symm⟩
    · obtain ⟨c', h1, h2⟩ := reach τ a c (by rw [bT ha]; simp) hc hl
      exact ⟨a, ha, c', h1, h2⟩
  · rintro τ x (hx | hx)
    · exact hT.tube τ x hx.1
    · obtain ⟨a, ha, h⟩ := zoA (newZ hx).2
      exact ⟨v, hx.1, a, .inl ha, by omega⟩
  · rintro τ x (hx | hx) v' hv'
    · exact hT.tube_near τ x hx.1 v' hv'
    · have hZ := newZ hx
      obtain rfl : v = v' := hZ.1.symm.trans hv'.1
      by_cases h : dst φ (X.y v) x.g ≤ B
      · exact hT.tube_near τ x (newOld hx h) v hv'
      · exact Nb.mono le_rfl Set.subset_union_left (hZ.2.resolve_left h)
  · rintro x hx y hy h
    rcases hx with hx' | hx'
    · rcases hy with hy' | hy'
      · exact hT.apart x hx'.1 y hy'.1 h
      · exact sep true y x hy' (.inl hx') (h.symm.mono hs0)
    · exact sep false x y hx' hy (h.mono hs0)
  · rintro x hx y hy v' hv' h
    by_cases e : v' = v
    · subst e
      rcases hx with hx' | hx'
      · rcases hy with hy' | hy'
        · exact hT.apart_near x hx'.1 y hy'.1 v' hv' h
        · exact sep true y x hy' (.inl hx') h.symm
      · exact sep false x y hx' hy h
    · obtain ⟨h1, a, ha, h2⟩ := hv'
      have h3 := (h.stay ha h1 (by have := X.s_le v'; omega)).1
      have hx' := (hx.resolve_right (newF e h1)).1
      have hy' := (hy.resolve_right (newF e h3)).1
      exact hT.apart_near x hx' y hy' v' ⟨h1, a, ha, h2⟩ h
  · rintro τ x hx v' hv' d hd h
    rcases hx with hx | hx
    · exact hT.apart_term τ x hx.1 v' hv' d hd h
    · have hZ := newZ hx
      obtain rfl : v = v' := hZ.1.symm.trans hv'.1
      have h1 := h.dst
      rw [← rel] at h1
      have := hF'.term τ _ hx.2 _ hd.2
      omega
  · rintro τ x (hx | hx) hC hR
    · exact (hx.2 ⟨hC.1, .inr hR⟩).elim
    · rw [← rel1]; exact hW τ _ hx.2
  · intro v' hv' W' hS τ x hx hC hR
    exact hS τ x (hx.resolve_right (newF hv' hC.1)).1 hC hR

end Dat
end Et0l.Edge

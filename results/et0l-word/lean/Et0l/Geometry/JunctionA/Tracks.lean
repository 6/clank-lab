import Et0l.Geometry.JunctionA.Config

/-!
# Junctions in Case A: the shortened tracks

Each track is followed from its far end to the first point near the inner path of its port. The
outer path of the port meets both tracks.
-/

namespace Et0l.JunctionA

open Et0l.Families Et0l.Edge

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G} {e : ℕ} {ω : Fin (e + 2) → ℕ → G}

/-- The connecting paths, the tracks that arrive, and the relations between the constants. -/
structure Setup (φ : Fin k → G) {e : ℕ} (ω : Fin (e + 2) → ℕ → G) (T R J F t : ℕ)
    (c : Cfg φ ω (R + J) F F) (S : Fin (e + 1) → Bool → Set G) (b : Fin (e + 1) → Bool → G) :
    Prop where
  sym : IsSymmGen φ
  rays : Rays φ ω
  self : ∀ j i i', dst φ (ω j i) (ω j i') ≤ 2 * R + 1 → i' ≤ i + J
  disj : ∀ m m', m ≠ m' → ∀ y ∈ Tu φ ω F m, y ∈ Tu φ ω F m' → dst φ 1 y ≤ c.r 0
  one_le : 1 ≤ T
  R_le : R ≤ c.r 0
  F_ge : 2 * R + J + 1000 * T ≤ F
  ta : ∀ p, c.a p + F + 1 ≤ t
  tb : ∀ q, c.b q + F + 1 ≤ t
  tr : c.r (e + 2) + F ≤ t
  link : ∀ p τ, ∃ a, dst φ 1 a ≤ R ∧ Link (cay φ) (S p τ) a (b p τ)
  far : ∀ p τ, t < dst φ 1 (b p τ)
  tube : ∀ p τ, ∀ g ∈ S p τ, dst φ 1 g ≤ t → ∃ i, dst φ (ω p.castSucc i) g ≤ R
  apart : ∀ p, ∀ g ∈ S p false, ∀ h ∈ S p true, dst φ 1 g ≤ t → 1000 * T < dst φ g h

variable {T R J F t : ℕ} {c : Cfg φ ω (R + J) F F} {S : Fin (e + 1) → Bool → Set G}
  {b : Fin (e + 1) → Bool → G}

/-- A walk along a ray to a far point passes near each point of the ray that comes later than its
start. -/
theorem Setup.pass (h : Setup φ ω T R J F t c S b) {S' : Set G} {x y : G} {ρ α : ℕ}
    (m : Fin (e + 2)) (L : Link (cay φ) S' x y) (hx : dst φ 1 x ≤ ρ) (hρ : ρ ≤ t)
    (hα : Late φ ω (ρ + F) α) (hy : t < dst φ 1 y) (ht : α + F + 1 ≤ t)
    (tube : ∀ g ∈ S', dst φ 1 g ≤ t → ∃ i, dst φ (ω m i) g ≤ R) :
    ∃ z ∈ S', dst φ (ω m α) z ≤ R + J := by
  have hF := h.F_ge
  have norm : ∀ i g, dst φ (ω m i) g ≤ R → dst φ 1 g ≤ i + R := fun i g hg => by
    have := dst_tri h.sym 1 (ω m i) g
    have := h.rays.norm_le h.sym m i
    omega
  obtain ⟨v, v', h0, a1, h1, h2⟩ := split (P := fun g => ∃ i ≤ α, dst φ (ω m i) g ≤ R) L (by
      obtain ⟨i, hi⟩ := tube x L.left (hx.trans hρ)
      refine ⟨i, (hα m i ?_).le, hi⟩
      have := dst_tri h.sym 1 x (ω m i)
      rw [dst_comm h.sym x] at this
      omega) (by
      rintro ⟨i, hi, h1⟩
      have := norm i y h1
      omega)
  obtain ⟨i, hi, h3⟩ := h0.right.2
  have h4 := adj_dst h.sym a1
  have h5 := norm i v h3
  have h6 := dst_tri h.sym 1 v v'
  obtain ⟨i', h7⟩ := tube v' h1 (by omega)
  have h8 : α < i' := by by_contra hn; exact h2 ⟨i', by omega, h7⟩
  have h9 := h.self m i i' (by
    have := dst_tri h.sym (ω m i) v (ω m i')
    have := dst_tri h.sym v v' (ω m i')
    rw [dst_comm h.sym v'] at this
    omega)
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le h8.le
  have := h.rays.dst_le h.sym m α l
  have := dst_tri h.sym (ω m α) (ω m (α + l)) v'
  exact ⟨v', h1, by omega⟩

/-- The path of the level `m`, without the ball at its end. -/
def Cfg.lay {E F D : ℕ} (c : Cfg φ ω E F D) (m : Fin (e + 2)) : Set G :=
  Fin.cases (motive := fun _ => Set G) c.K (fun q => c.Z₁ q ∪ c.Z₂ q) m

/-- The path of the level `m`. -/
def Cfg.core {E F D : ℕ} (c : Cfg φ ω E F D) (m : Fin (e + 2)) : Set G :=
  c.lay m ∪ {y | dst φ (ω m (c.a m)) y ≤ E}

theorem Cfg.core_lvl {E F D : ℕ} (c : Cfg φ ω E F D) (m : Fin (e + 2)) :
    ∀ y ∈ c.core m, c.r m < dst φ 1 y ∧ dst φ 1 y + D ≤ c.r (m + 1) := by
  rintro y (hy | hy)
  · revert hy
    refine Fin.cases (fun hy => c.K_lvl y hy) (fun q hy => ?_) m
    have := c.Z_lvl q y hy
    simpa using this
  · exact c.ball_lvl m y hy

theorem Cfg.r_le {E F D : ℕ} (c : Cfg φ ω E F D) {m : ℕ} (hm : m ≤ e + 2) : c.r m ≤ c.r (e + 2) :=
  c.r_mono hm

/-- The points where the tracks of the port `p` end. -/
def Cfg.stop {E F D : ℕ} (c : Cfg φ ω E F D) (T : ℕ) (p : Fin (e + 1)) : Set G :=
  {y | dst φ 1 y ≤ c.r p ∨ ∃ z ∈ c.core p.castSucc, dst φ y z ≤ 10 * T}

/-- The shortened tracks. -/
def Cfg.tr {E F D : ℕ} (c : Cfg φ ω E F D) (T : ℕ) (S : Fin (e + 1) → Bool → Set G)
    (b : Fin (e + 1) → Bool → G) (p : Fin (e + 1)) (τ : Bool) : Set G :=
  comp (cay φ) {y | y ∈ S p τ ∧ y ∉ c.stop T p} (b p τ)

theorem Setup.exists_inner (h : Setup φ ω T R J F t c S b) (p : Fin (e + 1)) (τ : Bool) :
    ∃ u ∈ c.tr T S b p τ, ∃ x ∈ S p τ, (cay φ).Adj x u ∧ ∃ z ∈ c.core p.castSucc,
      dst φ x z ≤ 10 * T := by
  have hF := h.F_ge
  obtain ⟨a, ha, L⟩ := h.link p τ
  have hr := c.r_le (m := p + 1) (by omega)
  have hr1 := c.r_mono (Nat.le_add_right (p : ℕ) 1)
  have ht := h.tr
  have hb := h.far p τ
  obtain ⟨u, x, L1, a1, hx, hx2⟩ := split (P := fun y => y ∉ c.stop T p) L.symm (by
      rintro (h1 | ⟨z, hz, h1⟩)
      · omega
      · have h2 := (c.core_lvl _ z hz).2
        rw [Fin.val_castSucc] at h2
        have := dst_tri h.sym 1 z (b p τ)
        rw [dst_comm h.sym z] at this
        omega) (fun hn => hn (Or.inl (ha.trans (h.R_le.trans (c.r_mono (Nat.zero_le _))))))
  refine ⟨u, L1, x, hx, a1.symm, ?_⟩
  rcases not_not.1 hx2 with h1 | h1
  · -- inside the ball: the track passes the end of the inner path
    have h2 : Link (cay φ) (insert x (c.tr T S b p τ)) x (b p τ) :=
      Link.cons a1.symm (Set.mem_insert _ _)
        ((link_comp L1).symm.mono (Set.subset_insert _ _))
    obtain ⟨z, hz, h3⟩ := h.pass p.castSucc h2 h1 (by omega) (c.late_a p.castSucc) hb
      (h.ta _) (by
        rintro g (rfl | hg)
        · exact h.tube p τ _ hx
        · exact h.tube p τ _ (comp_sub hg).1)
    have h4 : z ∈ c.core p.castSucc := Or.inr h3
    rcases hz with rfl | hz
    · exact ⟨z, h4, by simp [dst_self]⟩
    · exact absurd (Or.inr ⟨z, h4, by simp [dst_self]⟩) (comp_sub hz).2
  · exact h1

/-- The outer path of a port meets both tracks. -/
theorem Setup.exists_outer (h : Setup φ ω T R J F t c S b) (q : Fin (e + 1)) (τ : Bool) :
    ∃ y ∈ c.tr T S b q τ, dst φ (ω q.castSucc (c.b q)) y ≤ R + J := by
  have hF := h.F_ge
  obtain ⟨u, hu, x, hx, a1, z, hz, h1⟩ := h.exists_inner q τ
  have h2 : Link (cay φ) (insert x (c.tr T S b q τ)) x (b q τ) :=
    Link.cons a1 (Set.mem_insert _ _) ((link_comp hu).symm.mono (Set.subset_insert _ _))
  have h3 := (c.core_lvl _ z hz).2
  rw [Fin.val_castSucc] at h3
  have h4 := dst_tri h.sym 1 z x
  rw [dst_comm h.sym z] at h4
  have hr := c.r_le (m := q + 1) (by omega)
  have ht := h.tr
  obtain ⟨y, hy, h5⟩ := h.pass q.castSucc h2 (ρ := c.r (q + 1)) (by omega) (by omega) (c.late_b q)
    (h.far q τ) (h.tb _) (by
      rintro g (rfl | hg)
      · exact h.tube q τ _ hx
      · exact h.tube q τ _ (comp_sub hg).1)
  rcases hy with rfl | hy
  · have := (c.Z_lvl q y (c.Z_link q y h5).right).1
    omega
  · exact ⟨y, hy, h5⟩

/-- Points near a shortened track lie near its ray. -/
theorem Setup.near (h : Setup φ ω T R J F t c S b) {p : Fin (e + 1)} {τ : Bool} {g y : G}
    (hg : g ∈ c.tr T S b p τ) (hg' : dst φ 1 g ≤ t) (hy : dst φ y g ≤ 100 * T) :
    y ∈ Tu φ ω F p.castSucc := by
  obtain ⟨i, hi⟩ := h.tube p τ g (comp_sub hg).1 hg'
  have := dst_tri h.sym (ω p.castSucc i) g y
  rw [dst_comm h.sym g] at this
  have := h.F_ge
  exact ⟨i, by omega⟩

theorem Setup.out (_ : Setup φ ω T R J F t c S b) {p : Fin (e + 1)} {τ : Bool} {g : G}
    (hg : g ∈ c.tr T S b p τ) : c.r p < dst φ 1 g ∧ ∀ z ∈ c.core p.castSucc, 10 * T < dst φ g z := by
  have h1 := (comp_sub hg).2
  exact ⟨not_le.1 fun h2 => h1 (Or.inl h2), fun z hz => not_le.1 fun h2 => h1 (Or.inr ⟨z, hz, h2⟩)⟩

/-- Two different shortened tracks are far apart. -/
theorem Setup.tr_tr (h : Setup φ ω T R J F t c S b) {p p' : Fin (e + 1)} {τ τ' : Bool}
    (hne : p = p' → τ ≠ τ') {g g' : G} (hg : g ∈ c.tr T S b p τ) (hg' : g' ∈ c.tr T S b p' τ')
    (h1 : dst φ 1 g ≤ t) (h2 : dst φ 1 g' ≤ t) : 100 * T < dst φ g g' := by
  by_contra hn
  have hT := h.one_le
  by_cases hp : p = p'
  · subst hp
    have a1 := (comp_sub hg).1
    have a2 := (comp_sub hg').1
    have h3 := dst_comm h.sym g g'
    cases τ <;> cases τ'
    · exact hne rfl rfl
    · have := h.apart p g a1 g' a2 h1; omega
    · have := h.apart p g' a2 g a1 h2; omega
    · exact hne rfl rfl
  · have h3 := h.disj p.castSucc p'.castSucc (fun h4 => hp (Fin.castSucc_injective _ h4)) g
      (h.near hg h1 (by simp [dst_self])) (h.near hg' h2 (not_lt.1 hn))
    have := (h.out hg).1
    have := c.r_mono (Nat.zero_le (p : ℕ))
    omega

end Et0l.JunctionA

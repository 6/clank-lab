import Et0l.Geometry.Edge.Ambient

/-!
# One edge at one large scale

`Dat` contains the two ends, the two halves and the numbers `ρ`, `ρ₁`, `Dc`, `K`. All later
files work with one `X : Dat φ`. Its edge lengths are `1 / s true` near the piece `A true` and
`1 / s false` elsewhere.
-/

namespace Et0l.Edge

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G}

theorem link_tr {S T : Set G} (x : G) (hST : ∀ y ∈ S, x * y ∈ T) {u u' : G}
    (H : Link (cay φ) S u u') : Link (cay φ) T (x * u) (x * u') := by
  obtain ⟨w, hw⟩ := H
  let f : cay φ →g cay φ := ⟨fun g => x * g, fun {a b} h =>
    ⟨fun e => h.1 (mul_left_cancel e), by simpa [dst_mul] using h.2⟩⟩
  refine ⟨w.map f, fun y hy => ?_⟩
  rw [SimpleGraph.Walk.support_map] at hy
  obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
  exact hST _ (hw y' hy')

/-- The bound for detours. -/
noncomputable def det (hφ : IsSymmGen φ) : ℕ → ℕ := Classical.choose (exists_detour hφ)

theorem det_mono (hφ : IsSymmGen φ) : Monotone (det hφ) :=
  (Classical.choose_spec (exists_detour hφ)).1

theorem det_spec (hφ : IsSymmGen φ) : ∀ r x u u',
    dst φ x u ≤ r + 1 → dst φ x u' ≤ r + 1 → Link (cay φ) {y | r < dst φ x y} u u' →
    Link (cay φ) {y | r < dst φ x y ∧ dst φ x y ≤ det hφ r} u u' :=
  (Classical.choose_spec (exists_detour hφ)).2

/-- a translate -/
def tr (x : G) (S : Set G) : Set G := {g | x⁻¹ * g ∈ S}

theorem mem_tr {x g : G} {S : Set G} : g ∈ tr x S ↔ x⁻¹ * g ∈ S := Iff.rfl

theorem mul_mem_tr {x g : G} {S : Set G} : x * g ∈ tr x S ↔ g ∈ S := by simp [tr]

theorem dst_tr (x g h : G) : dst φ (x⁻¹ * g) (x⁻¹ * h) = dst φ g h := dst_mul _ _ _

/-- the points of a half -/
def hs (y : G) (n : ℕ) (u : ℕ → G) : Set G := {g | ∃ i ≤ n, g = y * u i}

structure Dat (φ : Fin k → G) where
  hφ : IsSymmGen φ
  β : Bool → Bd
  H : Bool → Subgroup G
  L : Bool → Set G
  D : Bool → Bool → Set G
  y : Bool → G
  u : Bool → ℕ → G
  n : ℕ
  ρ : ℕ
  ρ₁ : ℕ
  Dc : ℕ
  K : ℕ
  hL : ∀ v, IsEnd φ (H v) (β v) (L v) (D v)
  hu : ∀ v, IsHalf φ (H v) (β v) (L v) (D v) n (u v)
  hz : y false * u false n = y true * u true n
  s_pos : 0 < (β false).s
  s_lt : (β false).s < (β true).s
  Δ_le : (β false).Δ ≤ (β true).Δ
  H_le : H true ≤ H false
  le : ∀ v, 4000 * (β v).s ≤ (β v).Δ
  sees : ∀ v, SeesOne φ (H v) (4000 * (β v).s) (β v).Δ
  hK : ∀ v, 10 * ((β v).q + (β v).l + det hφ (4000 * (β true).s) + (β v).Δ
    + 10000 * (β true).s + 1) ≤ K
  hρ : 10 * K + 2 * ρ₁ ≤ ρ
  hD : ρ + 10 * K + 2 * ρ₁ ≤ Dc
  far : ∀ v, ∀ a ∈ tr (y v) (L v), ∀ g ∈ glue φ (fun v => hs (y v) n (u v)) ρ, Dc < dst φ a g

namespace Dat

variable (X : Dat φ)

def A (v : Bool) : Set G := tr (X.y v) (X.L v)
def h (v : Bool) : Set G := hs (X.y v) X.n (X.u v)
def Tm (v b : Bool) : Set G := tr (X.y v) (X.D v b)
def z : G := X.y false * X.u false X.n
def s (v : Bool) : ℕ := (X.β v).s
/-- the vertices of the ambient graph -/
abbrev V : Type := Vt φ X.A X.h X.ρ
abbrev Y : SimpleGraph X.V := amb φ X.A X.h X.ρ
/-- joined by at most `d` edges -/
def Nr (d : ℕ) (p q : X.V) : Prop := ∃ w : X.Y.Walk p q, w.length ≤ d

theorem s_le (v : Bool) : X.s v ≤ X.s true := by
  cases v
  · exact X.s_lt.le
  · exact le_rfl

theorem s_ge (v : Bool) : X.s false ≤ X.s v := by
  cases v
  · exact le_rfl
  · exact X.s_lt.le

theorem s_pos' (v : Bool) : 0 < X.s v := X.s_pos.trans_le (X.s_ge v)

theorem z_eq (v : Bool) : X.z = X.y v * X.u v X.n := by
  cases v
  · rfl
  · exact X.hz

theorem y_h (v : Bool) : X.y v ∈ X.h v := ⟨0, Nat.zero_le _, by simp [(X.hu v).zero]⟩

theorem z_h (v : Bool) : X.z ∈ X.h v := ⟨X.n, le_rfl, X.z_eq v⟩

theorem y_A (v : Bool) : X.y v ∈ X.A v := by simpa [A, tr] using (X.hL v).one_mem

/-- a part of a half -/
theorem h_link (v : Bool) : ∀ i ≤ X.n,
    Link (cay φ) (Nb φ (X.β v).l (X.h v)) (X.y v) (X.y v * X.u v i) := by
  intro i
  induction i with
  | zero =>
    intro _
    simpa [(X.hu v).zero] using Link.refl (sub_Nb (φ := φ) (X.β v).l _ (X.y_h v))
  | succ i ih =>
    intro hi
    refine (ih (by omega)).trans ((link_dst X.hφ _ _).mono ?_)
    rintro x ⟨hx, _⟩
    refine ⟨_, ⟨i, by omega, rfl⟩, hx.trans ?_⟩
    rw [dst_mul]
    exact (X.hu v).step i (by omega)

theorem K_le (v : Bool) : 10 * ((X.β v).q + (X.β v).l + det X.hφ (4000 * X.s true) + (X.β v).Δ
    + 10000 * X.s true + 1) ≤ X.K := X.hK v

theorem core : Core φ (fun v => (X.β v).l) X.A X.h X.y X.z X.ρ X.Dc where
  y_A := X.y_A
  y_h := X.y_h
  z_h := X.z_h
  A_conn v g hg := by
    have := link_tr (φ := φ) (T := X.A v) (X.y v) (fun x hx => mul_mem_tr.2 hx)
      ((X.hL v).conn _ hg)
    simpa using this
  h_conn v g hg := by
    obtain ⟨i, hi, rfl⟩ := hg
    exact X.h_link v i hi
  l_le v := by
    have := X.K_le v
    have := X.hρ
    show (X.β v).l ≤ X.ρ
    omega
  far := X.far

theorem conn : X.Y.Connected := X.core.connected X.hφ

variable {X}

theorem Nr.refl (p : X.V) : X.Nr 0 p p := ⟨.nil, le_rfl⟩

theorem Nr.symm {d : ℕ} {p q : X.V} (h : X.Nr d p q) : X.Nr d q p := by
  obtain ⟨w, hw⟩ := h; exact ⟨w.reverse, by simpa using hw⟩

theorem Nr.trans {d d' : ℕ} {p q r : X.V} (h : X.Nr d p q) (h' : X.Nr d' q r) :
    X.Nr (d + d') p r := by
  obtain ⟨w, hw⟩ := h; obtain ⟨w', hw'⟩ := h'
  exact ⟨w.append w', by simpa using add_le_add hw hw'⟩

theorem Nr.mono {d d' : ℕ} (hd : d ≤ d') {p q : X.V} (h : X.Nr d p q) : X.Nr d' p q := by
  obtain ⟨w, hw⟩ := h; exact ⟨w, hw.trans hd⟩

theorem Nr.dst {d : ℕ} {p q : X.V} (h : X.Nr d p q) : dst φ p.g q.g ≤ d := by
  obtain ⟨w, hw⟩ := h; exact (dst_le_amb X.hφ w).trans hw

theorem Nr.of_mem {d : ℕ} {p q x : X.V} {w : X.Y.Walk p q} (hw : w.length ≤ d)
    (hx : x ∈ w.support) : X.Nr d p x := by
  classical
  exact ⟨w.takeUntil x hx, (w.length_takeUntil_le_length hx).trans hw⟩

/-- Near `A v` nothing leaves the side `v`. -/
theorem Nr.stay {v : Bool} {a : G} (ha : a ∈ X.A v) {p q : X.V} {d : ℕ} (h : X.Nr d p q)
    (hp : p.b = v) (hd : Et0l.Edge.dst φ a p.g + d ≤ X.Dc) :
    q.b = v ∧ q.g ∉ glue φ X.h X.ρ := by
  obtain ⟨w, hw⟩ := h
  have := X.core.stay X.hφ ha w hp (by omega) q w.end_mem_support
  exact ⟨this.1, this.2.1⟩

theorem b_of_In {v : Bool} {a : G} (ha : a ∈ X.A v) {p : X.V} (hp : p.In v)
    (hd : Et0l.Edge.dst φ a p.g ≤ X.Dc) : p.b = v := by
  rcases hp with hp | hp
  · exact hp
  · exact absurd (X.core.far v a ha _ hp) (by omega)

/-! ## Edge lengths -/

variable (X)

/-- the points of the high region -/
def Hi (p : X.V) : Prop := p.b = true ∧ p.g ∈ Nb φ X.ρ₁ (X.A true)

open Classical in
noncomputable def len (e : Sym2 X.V) : ℚ :=
  if ∃ x ∈ e, X.Hi x then 1 / X.s true else 1 / X.s false

theorem sq_pos (v : Bool) : (0 : ℚ) < X.s v := by exact_mod_cast X.s_pos' v

theorem len_ge (e : Sym2 X.V) : 1 / (X.s true : ℚ) ≤ X.len e := by
  rw [len]; split_ifs
  · exact le_rfl
  · exact one_div_le_one_div_of_le (X.sq_pos false) (by exact_mod_cast X.s_ge true)

theorem len_le (e : Sym2 X.V) : X.len e ≤ 1 / (X.s false : ℚ) := by
  rw [len]; split_ifs
  · exact one_div_le_one_div_of_le (X.sq_pos false) (by exact_mod_cast X.s_ge true)
  · exact le_rfl

variable {X}

theorem walkLen_cons {p q r : X.V} (e : X.Y.Adj p q) (w : X.Y.Walk q r) :
    Routing.walkLen X.len (.cons e w) = X.len s(p, q) + Routing.walkLen X.len w := by
  simp [Routing.walkLen]

theorem walkLen_ge {p q : X.V} (w : X.Y.Walk p q) :
    (w.length : ℚ) / X.s true ≤ Routing.walkLen X.len w := by
  induction w with
  | nil => simp [Routing.walkLen]
  | @cons a b c e w ih =>
    rw [walkLen_cons, SimpleGraph.Walk.length_cons]
    push_cast
    have := X.len_ge s(a, b)
    rw [add_div, add_comm]
    exact add_le_add this ih

theorem walkLen_le {p q : X.V} (w : X.Y.Walk p q) :
    Routing.walkLen X.len w ≤ (w.length : ℚ) / X.s false := by
  induction w with
  | nil => simp [Routing.walkLen]
  | @cons a b c e w ih =>
    rw [walkLen_cons, SimpleGraph.Walk.length_cons]
    push_cast
    have := X.len_le s(a, b)
    rw [add_div, add_comm]
    exact add_le_add ih this

theorem walkLen_low {p q : X.V} (w : X.Y.Walk p q) (hw : ∀ x ∈ w.support, ¬ X.Hi x) :
    Routing.walkLen X.len w = (w.length : ℚ) / X.s false := by
  induction w with
  | nil => simp [Routing.walkLen]
  | @cons a b c e w ih =>
    rw [walkLen_cons, SimpleGraph.Walk.length_cons, ih fun x hx => hw x (by simp [hx])]
    have : X.len s(a, b) = 1 / X.s false := by
      rw [len, ite_eq_right]
      rintro ⟨x, hx, hx'⟩
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact hw _ (by simp) hx'
      · exact hw _ (by simp) hx'
    rw [this]; push_cast; ring

theorem walkLen_high {p q : X.V} (w : X.Y.Walk p q) (hw : ∀ x ∈ w.support, X.Hi x) :
    Routing.walkLen X.len w = (w.length : ℚ) / X.s true := by
  induction w with
  | nil => simp [Routing.walkLen]
  | @cons a b c e w ih =>
    rw [walkLen_cons, SimpleGraph.Walk.length_cons, ih fun x hx => hw x (by simp [hx])]
    have : X.len s(a, b) = 1 / X.s true := by
      rw [len, ite_eq_left ⟨a, by simp, hw _ (by simp)⟩]
    rw [this]; push_cast; ring

theorem length_le {p q : X.V} {w : X.Y.Walk p q} {t : ℕ} {v : Bool}
    (h : (w.length : ℚ) / X.s v ≤ t) : w.length ≤ X.s v * t := by
  rw [div_le_iff₀ (X.sq_pos v)] at h
  have : (w.length : ℚ) ≤ (X.s v * t : ℕ) := by push_cast; linarith
  exact_mod_cast this

/-- Distance at most `t` means at most `s true * t` edges. -/
theorem Nr_of_Near {t : ℕ} {p q : X.V} (h : Routing.Near X.Y X.len t p q) :
    X.Nr (X.s true * t) p q := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w, length_le ((walkLen_ge w).trans hw)⟩

/-- Near the piece `A v` distance at most `t` means at most `s v * t` edges. -/
theorem Nr_of_Near' {t : ℕ} {v : Bool} {a : G} (ha : a ∈ X.A v) {p q : X.V} (hp : p.b = v)
    (hd : dst φ a p.g + X.s true * t ≤ X.Dc) (h : Routing.Near X.Y X.len t p q) :
    X.Nr (X.s v * t) p q := by
  obtain ⟨w, hw⟩ := h
  have h1 := length_le ((walkLen_ge w).trans hw)
  cases v with
  | true => exact ⟨w, h1⟩
  | false =>
    refine ⟨w, length_le (v := false) ?_⟩
    rw [← walkLen_low w]
    · exact hw
    · intro x hx hx'
      have := (X.core.stay X.hφ ha w hp (by omega) x hx).1
      rw [hx'.1] at this
      exact absurd this (by simp)

/-- At most `s false` edges give distance at most one. -/
theorem Near_of_Nr {p q : X.V} (h : X.Nr (X.s false) p q) : Routing.Near X.Y X.len 1 p q := by
  obtain ⟨w, hw⟩ := h
  refine ⟨w, (walkLen_le w).trans ?_⟩
  rw [div_le_one (X.sq_pos false)]
  exact_mod_cast hw

/-- Near `A v` at most `s v` edges give distance at most one. -/
theorem Near_of_Nr' {v : Bool} {a : G} (ha : a ∈ X.A v) {p q : X.V} (hp : p.b = v)
    (hd : dst φ a p.g + X.s true ≤ X.ρ₁) (h : X.Nr (X.s v) p q) :
    Routing.Near X.Y X.len 1 p q := by
  cases v with
  | false => exact Near_of_Nr h
  | true =>
    obtain ⟨w, hw⟩ := h
    refine ⟨w, ?_⟩
    rw [walkLen_high w, div_le_one (X.sq_pos true)]
    · exact_mod_cast hw
    · intro x hx
      have := X.hD
      obtain ⟨h1, _, h2⟩ := X.core.stay X.hφ ha w hp (by omega) x hx
      exact ⟨h1, a, ha, by omega⟩

end Dat

end Et0l.Edge

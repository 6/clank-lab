import Et0l.Geometry.Edge.Config

/-!
# The ball tests

The neighborhood `CC` of the core satisfies the hypotheses (R1) and (R2) of Proposition E.2.
-/

namespace Et0l.Edge.Dat

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G} (X : Dat φ)

noncomputable def η (v : Bool) : ℕ := det X.hφ (4000 * X.s v) + 4000 * X.s v + (X.β v).l

/-- the core at `v` -/
def S (v : Bool) : Set G := X.A v ∪ X.h v

/-- the set in which the routing takes place -/
def CC : Set X.V := {x | ∃ v, x.In v ∧ x.g ∈ Nb φ (X.η v) (X.S v)}

/-- the terminals -/
def TT (v b : Bool) : Set X.V := {x | x.In v ∧ x.g ∈ X.Tm v b}

theorem Tm_sub (v b : Bool) : X.Tm v b ⊆ X.A v := fun _ hg => (X.hL v).sub b hg

theorem η_le (v : Bool) : 10 * X.η v ≤ X.K := by
  have := X.K_le v
  have h1 := det_mono X.hφ (Nat.mul_le_mul_left 4000 (X.s_le v))
  have h2 := X.s_le v
  rw [η]; omega

theorem Nb_sub {r : ℕ} (hr : r ≤ X.ρ) (v : Bool) : Nb φ r (X.S v) ⊆ side φ X.A X.h X.ρ v :=
  Nb.mono hr le_rfl

theorem A_sub (v : Bool) : X.A v ⊆ side φ X.A X.h X.ρ v :=
  fun _ hg => sub_Nb _ _ (.inl hg)

theorem A_CC {v : Bool} {x : X.V} (hx : x.In v) (h : x.g ∈ X.A v) : x ∈ X.CC :=
  ⟨v, hx, sub_Nb _ _ (.inl h)⟩

theorem h_CC {v : Bool} {x : X.V} (hx : x.In v) (h : x.g ∈ Nb φ (X.β v).l (X.h v)) :
    x ∈ X.CC :=
  ⟨v, hx, Nb.mono (by rw [η]; omega) Set.subset_union_right h⟩

variable {X}

theorem proj_link {S : Set X.V} {T : Set G} {p q : X.V} (H : Link X.Y S p q)
    (h : ∀ x ∈ S, x.g ∈ T) : Link (cay φ) T p.g q.g := by
  obtain ⟨w, hw⟩ := H
  let f : X.Y →g cay φ := ⟨fun x => x.g, fun {a b} e => e.1⟩
  refine ⟨w.map f, fun y hy => ?_⟩
  rw [SimpleGraph.Walk.support_map] at hy
  obtain ⟨y', hy', rfl⟩ := List.mem_map.1 hy
  exact h _ (hw y' hy')

/-- the part of the core used for detours around balls of radius `r` -/
def BC (X : Dat φ) (r : ℕ) : Set X.V := {x | ∃ v, r ≤ 4000 * X.s v ∧ x.In v ∧
  x.g ∈ Nb φ (X.β v).l (X.S v) ∧ x.g ∈ Nb φ ((X.β v).q + (X.β v).l) (X.h v)}

/-- A detour in the Cayley graph gives a detour near the core. -/
theorem detour {x : X.V} {r : ℕ} {a a' : X.V} (H : Link X.Y (X.BC r) a a')
    (J : Link (cay φ) {g | r < dst φ x.g g} a.g a'.g) :
    Link X.Y {p | p ∈ X.CC ∧ ¬ X.Nr r x p} a a' := by
  have hφ := X.hφ
  obtain ⟨w, hw⟩ := H
  by_cases ex : ∃ p ∈ w.support, X.Nr r x p
  swap
  · push Not at ex
    refine ⟨w, fun p hp => ⟨?_, ex p hp⟩⟩
    obtain ⟨v, _, h1, h2, _⟩ := hw p hp
    exact ⟨v, h1, Nb.mono (by rw [η]; omega) le_rfl h2⟩
  obtain ⟨p, hp, hxp⟩ := ex
  let B : Set X.V := {p | dst φ x.g p.g ≤ r}
  have haB : a ∉ B := by have := J.left; simpa [B] using this
  have haB' : a' ∉ B := by have := J.right; simpa [B] using this
  obtain ⟨u, c, hc, hcB, hu⟩ := exists_before w haB ⟨p, hp, hxp.dst⟩
  obtain ⟨u', c', hc', hcB', hu'⟩ := exists_before w.reverse haB' ⟨p, by simpa using hp, hxp.dst⟩
  have near : ∀ {u c : X.V}, X.Y.Adj u c → c ∈ B → dst φ x.g u.g ≤ r + 1 := by
    intro u c h1 h2
    have := dst_tri hφ x.g c.g u.g
    have h3 := ((cay_adj hφ).1 h1.symm.1).2
    have : dst φ x.g c.g ≤ r := h2
    omega
  have hxu := near hc hcB
  have hxu' := near hc' hcB'
  have hu2 : u ∈ w.support := hu.right.1
  have hu2' : u' ∈ w.support := by simpa using hu'.right.1
  have out : ∀ p : X.V, p ∉ B → p.g ∈ {g | r < dst φ x.g g} := fun p hp => by
    simpa [B] using hp
  have J' : Link (cay φ) {g | r < dst φ x.g g} u.g u'.g :=
    (proj_link hu fun p hp => out p hp.2).symm.trans
      (J.trans (proj_link hu' fun p hp => out p hp.2))
  have J2 := det_spec hφ r x.g u.g u'.g hxu hxu' J'
  obtain ⟨v, hr, h1, h2, h3⟩ := hw p hp
  have hK := X.K_le v
  have hs := X.s_le v
  have hm := det_mono hφ (Nat.mul_le_mul_left 4000 hs)
  have hdr := det_mono hφ hr
  have hρ := X.hρ
  have inv : ∀ u ∈ w.support, dst φ x.g u.g ≤ r + 1 → u.In v := by
    intro u hu hxu
    obtain ⟨v', _, g1, _, g3⟩ := hw u hu
    have hK' := X.K_le v'
    refine In_of_near hφ (m := X.K) (Nb.mono (by omega) le_rfl h3) g1
      (Nb.mono (by omega) le_rfl g3) ?_
    have := dst_tri hφ p.g x.g u.g
    have := hxp.dst
    rw [dst_comm hφ] at this
    omega
  have hin : ∀ g ∈ {g | r < dst φ x.g g ∧ dst φ x.g g ≤ det hφ r}, g ∈ Nb φ (X.η v) (X.S v) := by
    intro g hg
    have h4 : dst φ p.g g ≤ r + det hφ r := by
      have := dst_tri hφ p.g x.g g
      have h5 := hxp.dst
      rw [dst_comm hφ] at h5
      have := hg.2
      omega
    exact Nb.mono (by rw [η]; omega) le_rfl (Nb.step hφ h2 h4)
  have hη := X.η_le v
  have J3 := lift_link (v := v) J2 (fun g hg => X.Nb_sub (by omega) v (hin g hg))
    (inv u hu2 hxu) (inv u' hu2' hxu')
  have old : ∀ p, p ∈ w.support → p ∉ B → p ∈ X.CC ∧ ¬ X.Nr r x p := by
    intro q hq hqB
    obtain ⟨v, _, h1, h2, _⟩ := hw q hq
    exact ⟨⟨v, h1, Nb.mono (by rw [η]; omega) le_rfl h2⟩, fun h => hqB h.dst⟩
  refine (hu.mono fun q hq => old q hq.1 hq.2).trans ((J3.mono ?_).trans
    (hu'.symm.mono fun q hq => old q (by simpa using hq.1) hq.2))
  rintro q ⟨q1, q2⟩
  exact ⟨⟨v, q1, hin _ q2⟩, fun h => absurd h.dst (not_le.2 q2.1)⟩

/-! ## Pieces of the core -/

theorem ex_A {v : Bool} {g : G} (hg : g ∈ X.A v) : ∃ p : X.V, p.g = g ∧ p.In v :=
  exists_pt (X.A_sub v hg)

theorem A_lift {v : Bool} {T : Set G} {p q : X.V} (H : Link (cay φ) {g | g ∈ X.A v ∧ g ∈ T} p.g q.g)
    (hp : p.In v) (hq : q.In v) : Link X.Y {x | x.In v ∧ x.g ∈ X.A v ∧ x.g ∈ T} p q :=
  lift_link H (fun _ hg => X.A_sub v hg.1) hp hq

theorem exists_zz (X : Dat φ) : ∃ zz : X.V, zz.g = X.z ∧ ∀ v, zz.In v := by
  obtain ⟨zz, h, _⟩ := exists_pt (φ := φ) (A := X.A) (h := X.h) (ρ := X.ρ) (v := false)
    (glue_sub _ X.core.z_glue)
  exact ⟨zz, h, fun v => .inr (h ▸ X.core.z_glue)⟩

theorem h_lift {v : Bool} {p q : X.V} (hp : p.In v) (hp' : p.g = X.y v) (hq : q.In v)
    (hq' : q.g = X.z) : Link X.Y {x | x.In v ∧ x.g ∈ Nb φ (X.β v).l (X.h v)} p q := by
  refine lift_link ?_ (Nb.mono (X.core.l_le v) Set.subset_union_right) hp hq
  rw [hp', hq']
  exact X.core.h_conn v _ (X.z_h v)

/-- The hypothesis `clear`, at the base point. -/
theorem clear (X : Dat φ) (v : Bool) (x : G) : ∃ q, (X.y v)⁻¹ * q ∈ X.H v ∧
    Link (cay φ) {g | g ∈ X.A v ∧ g ∈ {g | dst φ (X.y v) g ≤ (X.β v).q}} (X.y v) q ∧
    (X.β v).Δ < dst φ x q ∧ ∃ b, ∃ g ∈ X.Tm v b,
      Link (cay φ) {g | g ∈ X.A v ∧ g ∈ {g | 4000 * X.s v < dst φ x g}} q g := by
  obtain ⟨q, h1, h2, h3, b, g, h4, h5⟩ := (X.hL v).clear ((X.y v)⁻¹ * x)
  have e : ∀ g, dst φ ((X.y v)⁻¹ * x) g = dst φ x (X.y v * g) := fun g => by
    rw [← dst_mul (X.y v)]; simp
  have e1 : ∀ g, dst φ (X.y v) (X.y v * g) = dst φ 1 g := fun g => by
    rw [← dst_mul (X.y v) 1]; simp
  refine ⟨X.y v * q, by simpa using h1, ?_, by rw [← e]; exact h3, b, X.y v * g, mul_mem_tr.2 h4, ?_⟩
  · simpa using link_tr (T := {g | g ∈ X.A v ∧ g ∈ {g | dst φ (X.y v) g ≤ (X.β v).q}}) (X.y v)
      (fun g hg => ⟨mul_mem_tr.2 hg.1, by simpa [e1] using hg.2⟩) h2
  · exact link_tr (T := {g | g ∈ X.A v ∧ g ∈ {g | 4000 * X.s v < dst φ x g}}) (X.y v)
      (fun g hg => ⟨mul_mem_tr.2 hg.1, by simpa [← e, s] using hg.2⟩) h5

/-- From a point `q` as in `clear` to a terminal and to `z`. -/
theorem legs (v : Bool) (x : X.V) {r : ℕ} (hr : r ≤ 4000 * X.s v) {zz : X.V} (hz : zz.g = X.z)
    (hz' : ∀ v, zz.In v) : ∃ q : X.V, (X.y v)⁻¹ * q.g ∈ X.H v ∧ (X.β v).Δ < dst φ x.g q.g ∧
      Link X.Y (X.BC r) q zz ∧ ∃ b, ∃ p ∈ X.TT v b,
        Link X.Y {p | p ∈ X.CC ∧ ¬ X.Nr r x p} q p := by
  obtain ⟨q, h1, h2, h3, b, g, h4, h5⟩ := X.clear v x.g
  obtain ⟨q', rfl, hq'⟩ := ex_A (X := X) h2.right.1
  obtain ⟨g', rfl, hg'⟩ := ex_A (X := X) (X.Tm_sub v b h4)
  obtain ⟨y', hy, hy'⟩ := ex_A (X := X) (X.y_A v)
  refine ⟨q', h1, h3, ?_, b, g', ⟨hg', h4⟩, ?_⟩
  · rw [← hy] at h2
    refine ((A_lift h2 hy' hq').symm.mono ?_).trans ((h_lift hy' hy (hz' v) hz).mono ?_)
    · rintro p ⟨p1, p2, p3⟩
      refine ⟨v, hr, p1, Nb.mono (Nat.zero_le _) le_rfl (sub_Nb _ _ (.inl p2)), X.y v, X.y_h v, ?_⟩
      have : dst φ y'.g p.g ≤ (X.β v).q := p3
      rw [← hy]; omega
    · rintro p ⟨p1, p2⟩
      exact ⟨v, hr, p1, Nb.mono le_rfl Set.subset_union_right p2, Nb.mono (by omega) le_rfl p2⟩
  · refine (A_lift h5 hq' hg').mono ?_
    rintro p ⟨p1, p2, p3⟩
    refine ⟨X.A_CC p1 p2, fun h => ?_⟩
    have := h.dst
    have : 4000 * X.s v < dst φ x.g p.g := p3
    omega

/-- From `z` to a terminal, avoiding what is not near the side `v`. -/
theorem leg' (v : Bool) {zz : X.V} (hz : zz.g = X.z) (hz' : ∀ v, zz.In v) :
    ∃ p ∈ X.TT v true, Link X.Y {p | p ∈ X.CC ∧ p.In v} zz p := by
  obtain ⟨d, hd⟩ := (X.hL v).ne true
  have hd' : X.y v * d ∈ X.Tm v true := mul_mem_tr.2 hd
  obtain ⟨g', hg, hg'⟩ := ex_A (X := X) (X.Tm_sub v _ hd')
  obtain ⟨y', hy, hy'⟩ := ex_A (X := X) (X.y_A v)
  refine ⟨g', ⟨hg', hg ▸ hd'⟩, ?_⟩
  have h1 : Link (cay φ) {g | g ∈ X.A v ∧ g ∈ Set.univ} y'.g g'.g := by
    rw [hy]; exact (X.core.A_conn v _ (hg ▸ X.Tm_sub v _ hd')).mono
      (fun x hx => And.intro hx trivial)
  refine Link.trans (b := y') ((h_lift hy' hy (hz' v) hz).symm.mono ?_)
    ((A_lift h1 hy' hg').mono ?_)
  · exact fun p hp => ⟨X.h_CC hp.1 hp.2, hp.1⟩
  · exact fun p hp => ⟨X.A_CC hp.1 hp.2.1, hp.1⟩

theorem z_mem (X : Dat φ) (v : Bool) : (X.y v)⁻¹ * X.z ∈ X.H v := by
  rw [X.z_eq v]; simpa using (X.hu v).mem

theorem y_mem (X : Dat φ) : (X.y false)⁻¹ * X.y true ∈ X.H false := by
  have h1 := X.z_mem false
  have h2 := X.H_le (X.z_mem true)
  simpa [mul_assoc] using mul_mem h1 (inv_mem h2)

theorem sees_link (v : Bool) (x : G) {p q : G} (hp : (X.y v)⁻¹ * p ∈ X.H v)
    (hq : (X.y v)⁻¹ * q ∈ X.H v) (hp' : (X.β v).Δ < dst φ x p) (hq' : (X.β v).Δ < dst φ x q) :
    Link (cay φ) {g | 4000 * X.s v < dst φ x g} p q := by
  have h := X.sees v x (X.y v) _ hp _ hq (by simpa [dst] using hp') (by simpa [dst] using hq')
  simp only [mul_inv_cancel_left] at h
  exact link_of_joined X.hφ h (lt_of_le_of_lt (X.le v) hp')

/-- (R1). -/
theorem test1 (x : X.V) : ∃ p : Bool → X.V, (∀ v, ∃ b, p v ∈ X.TT v b) ∧
    Link X.Y {p | p ∈ X.CC ∧ ¬ Routing.Near X.Y X.len 3000 x p} (p false) (p true) := by
  have hφ := X.hφ
  obtain ⟨zz, hz, hz'⟩ := X.exists_zz
  have hs0 := X.s_ge true
  have hK := X.K_le true
  by_cases hc : ∃ (p : X.V) (w : X.Y.Walk x p), Routing.walkLen X.len w ≤ 3000 ∧
      ∃ q ∈ w.support, X.Hi q
  · -- the ball meets the high region
    obtain ⟨p, w, hw, q, hq, hqb, a, ha, haq⟩ := hc
    have h1 : w.length ≤ X.s true * 3000 :=
      length_le (t := 3000) ((walkLen_ge w).trans (by exact_mod_cast hw))
    have h2 : X.Nr (X.s true * 3000) q x := (Nr.of_mem h1 hq).symm
    have hD := X.hD
    obtain ⟨hxb, hxg⟩ := h2.stay ha hqb (by omega)
    have hax : dst φ a x.g ≤ X.ρ₁ + X.s true * 3000 :=
      (dst_tri hφ a q.g x.g).trans (add_le_add haq h2.dst)
    obtain ⟨q1, g1, g2, g3, b, p1, hp1, g4⟩ := legs true x le_rfl hz hz'
    obtain ⟨p0, hp0, g5⟩ := leg' false hz hz'
    have hzx : (X.β true).Δ < dst φ x.g X.z := by
      have := X.core.far true a ha _ X.core.z_glue
      have := dst_tri hφ a x.g X.z
      omega
    have J : Link (cay φ) {g | 4000 * X.s true < dst φ x.g g} q1.g zz.g := by
      rw [hz]; exact sees_link true x.g g1 (X.z_mem true) g2 hzx
    have imp : ∀ p, ¬ X.Nr (4000 * X.s true) x p → ¬ Routing.Near X.Y X.len 3000 x p := by
      intro p hp h
      exact hp ((Nr_of_Near (t := 3000) (by exact_mod_cast h)).mono (by omega))
    refine ⟨fun v => cond v p1 p0, fun v => ?_, ?_⟩
    · cases v
      · exact ⟨_, hp0⟩
      · exact ⟨_, hp1⟩
    · refine (g5.symm.mono ?_).trans (((detour g3 J).symm.trans g4).mono
        fun p hp => ⟨hp.1, imp p hp.2⟩)
      rintro p ⟨h3, h4⟩
      refine ⟨h3, imp p fun h => ?_⟩
      obtain ⟨h5, h6⟩ := h.stay ha hxb (by omega)
      rcases h4 with h4 | h4
      · rw [h5] at h4; exact absurd h4 (by simp)
      · exact h6 h4
  · -- the ball lies in the low region
    push Not at hc
    obtain ⟨q0, a1, a2, a3, b0, p0, hp0, a4⟩ := legs (r := 4000 * X.s false) false x le_rfl hz hz'
    obtain ⟨q1, g1, g2, g3, b, p1, hp1, g4⟩ :=
      legs (r := 4000 * X.s false) true x (by omega) hz hz'
    have J : Link (cay φ) {g | 4000 * X.s false < dst φ x.g g} q0.g q1.g := by
      refine sees_link false x.g a1 ?_ a2 (lt_of_le_of_lt X.Δ_le g2)
      simpa [mul_assoc] using mul_mem X.y_mem (X.H_le g1)
    refine ⟨fun v => cond v p1 p0, fun v => ?_, ?_⟩
    · cases v
      · exact ⟨_, hp0⟩
      · exact ⟨_, hp1⟩
    · refine (a4.symm.trans ((detour (a3.trans g3.symm) J).trans g4)).mono
        fun p hp => ⟨hp.1, ?_⟩
      rintro ⟨w, hw⟩
      refine hp.2 ⟨w, ?_⟩
      have h1 := walkLen_low w (hc p w hw)
      rw [h1] at hw
      have := length_le (v := false) (t := 3000) (by exact_mod_cast hw)
      omega

/-- Points near a terminal. -/
theorem near_TT {v b : Bool} {d x : X.V} (hd : d ∈ X.TT v b) {t : ℕ} (ht : t ≤ 10000)
    (h : Routing.Near X.Y X.len t d x) :
    x.b = v ∧ x.g ∉ glue φ X.h X.ρ ∧ dst φ d.g x.g ≤ X.s v * t := by
  have hA := X.Tm_sub v b hd.2
  have hK := X.K_le v
  have hD := X.hD
  have hs := X.s_le v
  have h0 : dst φ d.g d.g = 0 := dst_self _
  have hb := b_of_In hA hd.1 (by omega)
  have h1 : X.s true * t ≤ 10000 * X.s true := by nlinarith
  have h2 := Nr_of_Near' hA hb (by omega) h
  have h3 : X.s v * t ≤ X.s true * t := Nat.mul_le_mul_right _ hs
  obtain ⟨h4, h5⟩ := h2.stay hA hb (by omega)
  exact ⟨h4, h5, h2.dst⟩

theorem not_In {v v' : Bool} (hv : v ≠ v') {x : X.V} (h : x.b = v) (h' : x.g ∉ glue φ X.h X.ρ)
    (hx : x.In v') : False := by
  rcases hx with hx | hx
  · exact hv (h ▸ hx)
  · exact h' hx

/-- (R2). -/
theorem test2 (v b : Bool) : ∃ p : Bool → X.V, (∀ v, ∃ b, p v ∈ X.TT v b) ∧
    Link X.Y {p | p ∈ X.CC ∧ ∀ d ∈ X.TT v b, ¬ Routing.Near X.Y X.len 3000 d p}
      (p false) (p true) := by
  have hφ := X.hφ
  by_cases hsing : ∃ x, X.D v b = {x}
  · obtain ⟨x, hx⟩ := hsing
    have hx' : X.y v * x ∈ X.Tm v b := mul_mem_tr.2 (by rw [hx]; rfl)
    obtain ⟨p, hp, hp'⟩ := ex_A (X := X) (X.Tm_sub v _ hx')
    obtain ⟨q, h1, h2⟩ := test1 p
    refine ⟨q, h1, h2.mono fun a ha => ⟨ha.1, fun d hd => ?_⟩⟩
    have : d = p := by
      refine hd.1.unique hp' ?_
      have h3 : (X.y v)⁻¹ * d.g ∈ X.D v b := hd.2
      rw [hx, Set.mem_singleton_iff] at h3
      rw [hp, ← h3]; simp
    rw [this]; exact ha.2
  obtain ⟨g, hg, h1⟩ := ((X.hL v).nbhd b).resolve_left hsing
  have h2 := ((X.hu v).nbhd b).resolve_left hsing
  obtain ⟨zz, hz, hz'⟩ := X.exists_zz
  have hg' : X.y v * g ∈ X.Tm v (!b) := mul_mem_tr.2 hg
  obtain ⟨p, hp, hp'⟩ := ex_A (X := X) (X.Tm_sub v _ hg')
  obtain ⟨y', hy, hy'⟩ := ex_A (X := X) (X.y_A v)
  obtain ⟨p2, hp2, l3⟩ := leg' (!v) hz hz'
  have l1 : Link X.Y {p | p ∈ X.CC ∧ ∀ d ∈ X.TT v b, ¬ Routing.Near X.Y X.len 3000 d p} p y' := by
    have : Link (cay φ) {g | g ∈ X.A v ∧ g ∈ {g | ∀ d ∈ X.Tm v b, 4000 * X.s v < dst φ d g}}
        p.g y'.g := by
      rw [hp, hy]
      have := link_tr (T := {g | g ∈ X.A v ∧ g ∈ {g | ∀ d ∈ X.Tm v b, 4000 * X.s v < dst φ d g}})
        (X.y v) (fun g hg => ⟨mul_mem_tr.2 hg.1, fun d hd => ?_⟩) h1
      · simpa using this
      · have := hg.2 _ hd
        rw [← dst_mul (X.y v)] at this
        simpa [s] using this
    refine (A_lift this hp' hy').mono ?_
    rintro x ⟨x1, x2, x3⟩
    refine ⟨X.A_CC x1 x2, fun d hd h => ?_⟩
    have := (near_TT hd (t := 3000) (by norm_num) (by exact_mod_cast h)).2.2
    have := x3 d.g hd.2
    omega
  have l2 : Link X.Y {p | p ∈ X.CC ∧ ∀ d ∈ X.TT v b, ¬ Routing.Near X.Y X.len 3000 d p} y' zz := by
    refine (h_lift hy' hy (hz' v) hz).mono ?_
    rintro x ⟨x1, x2⟩
    refine ⟨X.h_CC x1 x2, fun d hd h => ?_⟩
    have h3 := (near_TT hd (t := 3000) (by norm_num) (by exact_mod_cast h)).2.2
    obtain ⟨_, ⟨i, hi, rfl⟩, h4⟩ := x2
    have h5 := h2 i hi _ hd.2
    rw [← dst_mul (X.y v)] at h5
    simp only [mul_inv_cancel_left] at h5
    have h6 := dst_tri hφ d.g x.g (X.y v * X.u v i)
    rw [dst_comm hφ] at h4
    have : (X.β v).s = X.s v := rfl
    omega
  have l3' : Link X.Y {p | p ∈ X.CC ∧ ∀ d ∈ X.TT v b, ¬ Routing.Near X.Y X.len 3000 d p} zz p2 := by
    refine l3.mono ?_
    rintro x ⟨x1, x2⟩
    refine ⟨x1, fun d hd h => ?_⟩
    obtain ⟨h3, h4, _⟩ := near_TT hd (t := 3000) (by norm_num) (by exact_mod_cast h)
    exact not_In (by simp) h3 h4 x2
  have l := (l1.trans l2).trans l3'
  have hpT : p ∈ X.TT v (!b) := ⟨hp', by rw [hp]; exact hg'⟩
  cases v
  · refine ⟨fun v => cond v p2 p, fun v => ?_, l⟩
    cases v
    · exact ⟨_, hpT⟩
    · exact ⟨_, hp2⟩
  · refine ⟨fun v => cond v p p2, fun v => ?_, l.symm⟩
    cases v
    · exact ⟨_, hp2⟩
    · exact ⟨_, hpT⟩

theorem TT_far {v b v' b' : Bool} (hne : (v, b) ≠ (v', b')) :
    Routing.Far X.Y X.len 10000 (X.TT v b) (X.TT v' b') := by
  intro d hd x hx h
  obtain ⟨h1, h2, h3⟩ := near_TT hd (t := 10000) le_rfl (by exact_mod_cast h)
  by_cases e : v = v'
  · subst e
    have hb : b' = !b := by cases b <;> cases b' <;> simp_all
    subst hb
    have key : ∀ {d x : X.V}, d ∈ X.TT v true → x ∈ X.TT v false →
        10000 * X.s v < dst φ d.g x.g := fun {d x} hd hx => by
      have := (X.hL v).term_far _ hd.2 _ hx.2
      rwa [dst_tr] at this
    cases b
    · have := key hx hd
      rw [dst_comm X.hφ] at this; omega
    · have := key hd hx; omega
  · exact not_In e h1 h2 hx.1

end Et0l.Edge.Dat

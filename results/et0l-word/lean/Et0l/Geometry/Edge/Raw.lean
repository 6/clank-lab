import Et0l.Geometry.Edge.Tests

/-!
# Two tracks in the ambient graph

The hypotheses of Proposition E.2 hold, with constants that do not depend on the scale, and near
the piece `A v` with constants that depend on the end `v` only. This gives two tracks.
-/

namespace Et0l.Edge

open Et0l.Families

variable {G : Type} [Group G] {k : ℕ} {φ : Fin k → G}

theorem encard_ball (hφ : IsSymmGen φ) (x : G) (r : ℕ) :
    {g | dst φ x g ≤ r}.encard ≤ ((ball φ r).card : ℕ) := by
  have : {g | dst φ x g ≤ r} ⊆ (fun g => x * g) '' (ball φ r : Set G) := fun g hg =>
    ⟨x⁻¹ * g, (mem_ball hφ).2 hg, by simp⟩
  refine (Set.encard_le_encard this).trans ((Set.encard_image_le _ _).trans ?_)
  rw [Set.encard_coe_eq_coe_finsetCard]

/-- the radius of the core at an end -/
noncomputable def etaB (hφ : IsSymmGen φ) (β : Bd) : ℕ :=
  det hφ (4000 * β.s) + 4000 * β.s + β.l

/-- the constant of the polynomial bound at an end, for balls of radius `T t` -/
noncomputable def cstB (hφ : IsSymmGen φ) (β : Bd) (T : ℕ) : ℕ :=
  (ball φ (etaB hφ β)).card * (2 * β.c * (T + etaB hφ β + 1) ^ β.e)

namespace Dat

variable (X : Dat φ)

theorem S_count (v : Bool) (x : G) (r : ℕ) :
    {g | g ∈ X.S v ∧ dst φ x g ≤ r}.encard ≤ (2 * (X.β v).c * (r + 1) ^ (X.β v).e : ℕ) := by
  have e : ∀ g, dst φ ((X.y v)⁻¹ * x) g = dst φ x (X.y v * g) := fun g => by
    rw [← dst_mul (X.y v)]; simp
  have hA := (X.hL v).poly ((X.y v)⁻¹ * x) r
  have hh := (X.hu v).poly ((X.y v)⁻¹ * x) r
  have : {g | g ∈ X.S v ∧ dst φ x g ≤ r} ⊆
      (fun g => X.y v * g) '' {g | g ∈ X.L v ∧ dst φ ((X.y v)⁻¹ * x) g ≤ r} ∪
      (fun i => X.y v * X.u v i) '' {i | i ≤ X.n ∧ dst φ ((X.y v)⁻¹ * x) (X.u v i) ≤ r} := by
    rintro g ⟨hg | hg, hr⟩
    · exact .inl ⟨(X.y v)⁻¹ * g, ⟨hg, by rw [e]; simpa using hr⟩, by simp⟩
    · obtain ⟨i, hi, rfl⟩ := hg
      exact .inr ⟨i, ⟨hi, by rw [e]; exact hr⟩, rfl⟩
  refine (Set.encard_le_encard this).trans ((Set.encard_union_le _ _).trans ?_)
  refine (add_le_add ((Set.encard_image_le _ _).trans hA)
    ((Set.encard_image_le _ _).trans hh)).trans ?_
  norm_cast
  exact le_of_eq (by ring)

theorem Nb_count (v : Bool) (x : G) (T t : ℕ) :
    {g | g ∈ Nb φ (X.η v) (X.S v) ∧ dst φ x g ≤ T * t}.encard ≤
      (cstB X.hφ (X.β v) T * (t + 1) ^ (X.β v).e : ℕ) := by
  have hφ := X.hφ
  have e : X.η v = etaB X.hφ (X.β v) := rfl
  rw [cstB, ← e]
  have : {g | g ∈ Nb φ (X.η v) (X.S v) ∧ dst φ x g ≤ T * t} ⊆
      (fun p : G × G => p.1 * p.2) '' ({g | g ∈ X.S v ∧ dst φ x g ≤ T * t + X.η v} ×ˢ
        (ball φ (X.η v) : Set G)) := by
    rintro g ⟨⟨a, ha, h1⟩, h2⟩
    refine ⟨(a, a⁻¹ * g), ⟨⟨ha, ?_⟩, (mem_ball hφ).2 h1⟩, by simp⟩
    have := dst_tri hφ x g a
    rw [dst_comm hφ g a] at this
    show dst φ x a ≤ _
    omega
  refine (Set.encard_le_encard this).trans ((Set.encard_image_le _ _).trans ?_)
  rw [Set.encard_prod, Set.encard_coe_eq_coe_finsetCard]
  refine (mul_le_mul_left (X.S_count v x _) _).trans ?_
  norm_cast
  have h3 : T * t + X.η v + 1 ≤ (T + X.η v + 1) * (t + 1) := by nlinarith
  calc _ ≤ 2 * (X.β v).c * ((T + X.η v + 1) * (t + 1)) ^ (X.β v).e * (ball φ (X.η v)).card :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _))
    _ = _ := by rw [mul_pow]; ring

/-- the four terminals in the order of Proposition E.2 -/
def DD : Fin 4 → Set X.V := ![X.TT false true, X.TT false false, X.TT true true, X.TT true false]

theorem DD_ne : ∀ i j, i ≠ j → Routing.Far X.Y X.len 10000 (X.DD i) (X.DD j) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | exact TT_far (by simp)

theorem DD_all (P : Set X.V → Prop) (h : ∀ v b, P (X.TT v b)) : ∀ i, P (X.DD i) := by
  intro i
  fin_cases i <;> exact h _ _

noncomputable def delta (φ : Fin k → G) : ℕ := (ball φ 1).card * 2

theorem inj_gb {S : Set X.V} {T : Set (G × Bool)} (h : ∀ x ∈ S, (x.g, x.b) ∈ T) :
    S.encard ≤ T.encard := by
  have hi : Function.Injective fun x : X.V => (x.g, x.b) := fun x y h =>
    Vt.ext' (congrArg Prod.fst h) (congrArg Prod.snd h)
  rw [← hi.encard_image]
  exact Set.encard_le_encard (by rintro _ ⟨x, hx, rfl⟩; exact h x hx)

omit [Group G] in
theorem encard_bool (T : Set G) : (T ×ˢ (Set.univ : Set Bool)).encard ≤ T.encard * 2 := by
  rw [Set.encard_prod, Set.encard_univ]; simp

theorem CC_link {zz : X.V} (hz : zz.g = X.z) (hz' : ∀ v, zz.In v) {x : X.V} (hx : x ∈ X.CC) :
    Link X.Y X.CC x zz := by
  obtain ⟨v, h1, c, hc, h2⟩ := hx
  have hη := X.η_le v
  have hρ := X.hρ
  obtain ⟨c', rfl, hc'⟩ := exists_pt (h := X.h) (sub_Nb (φ := φ) X.ρ _ hc)
  have l1 : Link X.Y X.CC c' x := by
    have : Link (cay φ) {g | dst φ c'.g g ≤ X.η v} c'.g x.g :=
      (link_dst X.hφ _ _).mono fun g hg => hg.1.trans h2
    refine (lift_link this (fun g hg => Nb.mono (by omega) le_rfl ⟨_, hc, hg⟩) hc' h1).mono ?_
    exact fun p hp => ⟨v, hp.1, _, hc, hp.2⟩
  refine l1.symm.trans ?_
  obtain ⟨y', hy, hy'⟩ := ex_A (X := X) (X.y_A v)
  have l3 : Link X.Y X.CC y' zz := (h_lift hy' hy (hz' v) hz).mono fun p hp => X.h_CC hp.1 hp.2
  refine Link.trans ?_ l3
  rcases hc with hc | hc
  · have : Link (cay φ) (X.A v) y'.g c'.g := by rw [hy]; exact X.core.A_conn v _ hc
    exact ((lift_link this (X.A_sub v) hy' hc').mono fun p hp => X.A_CC hp.1 hp.2).symm
  · have : Link (cay φ) (Nb φ (X.β v).l (X.h v)) y'.g c'.g := by
      rw [hy]; exact X.core.h_conn v _ hc
    exact ((lift_link this (Nb.mono (X.core.l_le v) Set.subset_union_right) hy' hc').mono
      fun p hp => X.h_CC hp.1 hp.2).symm

theorem TT_conn (v b : Bool) : (X.Y.induce (X.TT v b)).Connected := by
  refine connected_induce (fun x hx y hy => ?_) ?_
  · refine lift_link ?_ ((X.Tm_sub v b).trans (X.A_sub v)) hx.1 hy.1
    have := link_tr (T := X.Tm v b) (X.y v) (fun g hg => mul_mem_tr.2 hg)
      ((X.hL v).D_conn b _ hx.2 _ hy.2)
    simpa using this
  · obtain ⟨d, hd⟩ := (X.hL v).ne b
    have hd' : X.y v * d ∈ X.Tm v b := mul_mem_tr.2 hd
    obtain ⟨p, hp, hp'⟩ := ex_A (X := X) (X.Tm_sub v b hd')
    exact ⟨p, hp', by rw [hp]; exact hd'⟩

/-- The constants of the edge. -/
noncomputable def cG (hφ : IsSymmGen φ) (β : Bool → Bd) : ℕ :=
  2 * (cstB hφ (β false) (β true).s + cstB hφ (β true) (β true).s)

theorem poly_all (y : X.V) (t : ℕ) : {x | x ∈ X.CC ∧ Routing.Near X.Y X.len t y x}.encard ≤
    (cG X.hφ X.β * (t + 1) ^ ((X.β false).e + (X.β true).e) : ℕ) := by
  let F := fun v => {g | g ∈ Nb φ (X.η v) (X.S v) ∧ dst φ y.g g ≤ X.s true * t}
  refine (X.inj_gb (T := (F false ∪ F true) ×ˢ Set.univ) ?_).trans ((encard_bool _).trans ?_)
  · rintro x ⟨⟨v, _, h1⟩, h2⟩
    refine ⟨?_, trivial⟩
    have := (Nr_of_Near h2).dst
    cases v
    · exact .inl ⟨h1, this⟩
    · exact .inr ⟨h1, this⟩
  · have h1 := X.Nb_count false y.g (X.s true) t
    have h2 := X.Nb_count true y.g (X.s true) t
    refine (mul_le_mul_left ((Set.encard_union_le _ _).trans (add_le_add h1 h2)) _).trans ?_
    norm_cast
    have e1 : (t + 1) ^ (X.β false).e ≤ (t + 1) ^ ((X.β false).e + (X.β true).e) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have e2 : (t + 1) ^ (X.β true).e ≤ (t + 1) ^ ((X.β false).e + (X.β true).e) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have e3 := Nat.mul_le_mul_left (cstB X.hφ (X.β false) (X.s true)) e1
    have e4 := Nat.mul_le_mul_left (cstB X.hφ (X.β true) (X.s true)) e2
    have : (X.β true).s = X.s true := rfl
    rw [cG, this]
    nlinarith

theorem setup : Routing.Setup X.Y X.len X.CC X.DD (delta φ) (1 / (X.s true : ℚ))
    (cG X.hφ X.β) ((X.β false).e + (X.β true).e) where
  conn := X.conn
  degree x := by
    refine (X.inj_gb (T := {g | dst φ x.g g ≤ 1} ×ˢ Set.univ) ?_).trans ((encard_bool _).trans ?_)
    · exact fun p hp => ⟨((cay_adj X.hφ).1 hp.1).2, trivial⟩
    · refine (mul_le_mul_left (encard_ball X.hφ x.g 1) _).trans ?_
      rw [delta]; push_cast; exact le_rfl
  lam_pos := one_div_pos.2 (X.sq_pos true)
  lam_le e _ := X.len_ge e
  le_one e _ := (X.len_le e).trans (by
    rw [div_le_one (X.sq_pos false)]; exact_mod_cast X.s_pos)
  finite_len := by
    refine ((Set.finite_singleton (1 / (X.s false : ℚ))).insert (1 / (X.s true : ℚ))).subset ?_
    rintro _ ⟨e, _, rfl⟩
    rw [len]; split_ifs <;> simp
  core_conn := by
    obtain ⟨zz, hz, hz'⟩ := X.exists_zz
    refine connected_induce (fun x hx y hy => (X.CC_link hz hz' hx).trans
      (X.CC_link hz hz' hy).symm) ⟨zz, ?_⟩
    exact ⟨false, hz' _, by rw [hz]; exact sub_Nb _ _ (.inr (X.z_h false))⟩
  poly := X.poly_all
  sub := X.DD_all (fun D => D ⊆ X.CC) fun v b x hx => X.A_CC hx.1 (X.Tm_sub v b hx.2)
  term_conn := X.DD_all (fun D => (X.Y.induce D).Connected) X.TT_conn
  term_far := X.DD_ne
  ball x := by
    obtain ⟨p, h1, w, hw⟩ := test1 x
    refine ⟨p false, ?_, p true, ?_, w, hw⟩
    · obtain ⟨b, hb⟩ := h1 false
      cases b
      · exact .inr hb
      · exact .inl hb
    · obtain ⟨b, hb⟩ := h1 true
      cases b
      · exact .inr hb
      · exact .inl hb
  nbhd := X.DD_all (fun D => ∃ a ∈ X.DD 0 ∪ X.DD 1, ∃ z ∈ X.DD 2 ∪ X.DD 3, ∃ w : X.Y.Walk a z,
      ∀ x ∈ w.support, x ∈ X.CC ∧ ∀ y ∈ D, ¬ Routing.Near X.Y X.len 3000 y x) (by
    intro v b
    obtain ⟨p, h1, w, hw⟩ := test2 (X := X) v b
    refine ⟨p false, ?_, p true, ?_, w, hw⟩
    · obtain ⟨b, hb⟩ := h1 false
      cases b
      · exact .inr hb
      · exact .inl hb
    · obtain ⟨b, hb⟩ := h1 true
      cases b
      · exact .inr hb
      · exact .inl hb)

/-- the piece `A v` in the ambient graph -/
def Om (v : Bool) : Set X.V := {x | x.In v ∧ x.g ∈ X.A v}

theorem local' (v : Bool) {σ : ℕ} (hσ : X.s true * (2 * σ) + X.s true + 1 ≤ X.Dc) :
    Routing.Local X.Y X.len X.CC (X.Om v) σ (1 / (X.s v : ℚ)) (cstB X.hφ (X.β v) (X.s v))
      (X.β v).e where
  lam_pos := one_div_pos.2 (X.sq_pos v)
  lam_le y hy x hx := by
    obtain ⟨o, ho, h⟩ := hy
    cases v with
    | true => exact X.len_ge _
    | false =>
      have h1 := Nr_of_Near h
      have ho' : o.b = false := b_of_In ho.2 ho.1 (by rw [dst_self]; omega)
      have h2 : dst φ o.g o.g = 0 := dst_self _
      have h3 := h1.stay ho.2 ho' (by rw [h2]; nlinarith)
      have h4 := (h1.trans (d' := 1) ⟨.cons hx .nil, by simp⟩).stay ho.2 ho' (by rw [h2]; nlinarith)
      rw [len, ite_eq_right]
      rintro ⟨p, hp, hp', _⟩
      rcases Sym2.mem_iff.1 hp with rfl | rfl
      · rw [h3.1] at hp'; exact absurd hp' (by simp)
      · rw [h4.1] at hp'; exact absurd hp' (by simp)
  poly y hy t ht := by
    obtain ⟨o, ho, h⟩ := hy
    have h1 := Nr_of_Near h
    have h2 : dst φ o.g o.g = 0 := dst_self _
    have ho' : o.b = v := b_of_In ho.2 ho.1 (by omega)
    have h3 := h1.stay ho.2 ho' (by rw [h2]; nlinarith)
    have h4 := h1.dst
    have h5 : X.s true * t ≤ X.s true * σ := Nat.mul_le_mul_left _ ht
    have key : ∀ x, x ∈ X.CC → Routing.Near X.Y X.len t y x →
        x.b = v ∧ x.g ∈ Nb φ (X.η v) (X.S v) ∧ dst φ y.g x.g ≤ X.s v * t := by
      intro x hx hyx
      have h6 := Nr_of_Near' ho.2 h3.1 (by nlinarith) hyx
      have h6' := h6.mono (Nat.mul_le_mul_right t (X.s_le v))
      obtain ⟨h7, h8⟩ := h6'.stay ho.2 h3.1 (by nlinarith)
      obtain ⟨v', h9, h10⟩ := hx
      by_cases e : v = v'
      · subst e; exact ⟨h7, h10, h6.dst⟩
      · exact (not_In e h7 h8 h9).elim
    refine le_trans ?_ (X.Nb_count v y.g (X.s v) t)
    have hi : Set.InjOn (fun x : X.V => x.g) {x | x ∈ X.CC ∧ Routing.Near X.Y X.len t y x} :=
      fun a ha b hb e => Vt.ext' e ((key a ha.1 ha.2).1.trans (key b hb.1 hb.2).1.symm)
    rw [← hi.encard_image]
    refine Set.encard_le_encard ?_
    rintro _ ⟨x, hx, rfl⟩
    exact (key x hx.1 hx.2).2

end Dat

end Et0l.Edge

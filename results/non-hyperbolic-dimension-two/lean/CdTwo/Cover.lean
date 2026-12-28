import CdTwo.Deck

/-!
Deck transformations of the universal cover, the cubes that cross a level, and the finite free
resolution, for the groups of `Deck.lean`.
-/

open Finset

namespace CdTwo

variable {ι : Type} [LinearOrder ι]

/-! ### Deck transformations -/

/-- The composite of two coverings. -/
def Cx.Cover.comp {Z Y X : Cx ι} (q : Z.Cover Y) (p : Y.Cover X) : Z.Cover X where
  f c := p.f (q.f c)
  col c := (p.col _).trans (q.col c)
  d ε i c h := by rw [q.d ε i c h]; exact p.d ε i _ (by rw [q.col]; exact h)
  lift ε i c c' h h' := by
    obtain ⟨u, h1, h2⟩ := p.lift ε i c _ h h'
    obtain ⟨u', h3, h4⟩ := q.lift ε i u c' (by rw [← p.col, h1]; exact h) h2.symm
    exact ⟨u', by rw [h3, h1], h4⟩
  uniq ε i c c' h h1 h2 := by
    refine q.uniq ε i c c' h ?_ h2
    refine p.uniq ε i _ _ (by rw [q.col]; exact h) h1 ?_
    rw [← q.d ε i c h, ← q.d ε i c' (by
      rw [← q.col, ← p.col, ← h1, p.col, q.col]; exact h), h2]

/-- The deck transformations: permutations of the cubes that keep faces and lie over the identity. -/
def Deck {Y X : Cx ι} (p : Y.Cover X) : Subgroup (Equiv.Perm Y.Cube) where
  carrier := {f | (∀ y, p.f (f y) = p.f y) ∧
    ∀ ε i y, i ∈ Y.col y → f (Y.d ε i y) = Y.d ε i (f y)}
  one_mem' := ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩
  mul_mem' := by
    rintro f g ⟨f1, f2⟩ ⟨g1, g2⟩
    refine ⟨fun y => (f1 _).trans (g1 y), fun ε i y h => ?_⟩
    show f (g _) = _
    rw [g2 ε i y h, f2 ε i _ (by rw [← p.col, g1, p.col]; exact h)]; rfl
  inv_mem' := by
    rintro f ⟨f1, f2⟩
    have g0 : ∀ y, f (f⁻¹ y) = y := f.apply_symm_apply
    have g1 : ∀ y, p.f (f⁻¹ y) = p.f y := fun y => by rw [← f1, g0]
    refine ⟨g1, fun ε i y h => f.injective ?_⟩
    rw [f2 ε i _ (by rw [← p.col, g1, p.col]; exact h), g0, g0]

section deck

variable {Y : CubeCx ι} {X : Cx ι} {p : Y.cx.Cover X} {f g : Equiv.Perm Y.Cube}

lemma Deck.col (hf : f ∈ Deck p) (y : Y.Cube) : Y.col (f y) = Y.col y := by
  have h := p.col (f y)
  rw [hf.1, p.col] at h; exact h.symm

lemma Deck.step (hf : f ∈ Deck p) (hg : g ∈ Deck p) {ε : Bool} {i : ι} {c : Y.Cube}
    (hi : i ∈ Y.col c) : f (Y.d ε i c) = g (Y.d ε i c) ↔ f c = g c := by
  have h1 : f (Y.d ε i c) = Y.d ε i (f c) := hf.2 ε i c hi
  have h2 : g (Y.d ε i c) = Y.d ε i (g c) := hg.2 ε i c hi
  rw [h1, h2]
  refine ⟨fun h => p.uniq ε i _ _ ?_ ((hf.1 c).trans (hg.1 c).symm) h, fun h => by rw [h]⟩
  show i ∈ Y.col (f c)
  rw [Deck.col hf]; exact hi

/-- Deck transformations of a connected covering that agree at one vertex are equal. -/
lemma Deck.ext (hc : Y.Conn Set.univ) (hf : f ∈ Deck p) (hg : g ∈ Deck p) {v : Y.Cube}
    (hv : Y.col v = ∅) (h : f v = g v) : f = g := by
  have h0 : ∀ w, Y.col w = ∅ → f w = g w := fun w hw =>
    hc (fun u => f u = g u) (fun e _ i he => by
      have mi : i ∈ Y.col e := by simp [he]
      exact (Deck.step hf hg mi).trans (Deck.step hf hg mi).symm) v trivial w trivial hv hw h
  have h1 : ∀ m c, (Y.col c).card = m → f c = g c := by
    intro m
    induction m with
    | zero => intro c hm; exact h0 c (card_eq_zero.mp hm)
    | succ m ih =>
      intro c hm
      obtain ⟨i, hi⟩ : (Y.col c).Nonempty := card_pos.mp (by omega)
      refine (Deck.step (ε := false) hf hg hi).mp (ih _ ?_)
      rw [Y.col_d _ _ _ hi, card_erase_of_mem hi]; omega
  exact Equiv.ext fun c => h1 _ c rfl

end deck

namespace Based

section deck

variable {Z X : Cx ι} (B : Based Z) (q : Z.Cover X)

/-- The group `H` acts by deck transformations. -/
noncomputable def toDeck : B.H →* Deck (B.proj.comp q) where
  toFun h := ⟨⟨fun y => (y.1, h * y.2), fun y => (y.1, h⁻¹ * y.2),
      fun y => Prod.ext rfl (inv_mul_cancel_left h y.2),
      fun y => Prod.ext rfl (mul_inv_cancel_left h y.2)⟩, fun _ => rfl, fun ε i y _ => by
    refine Prod.ext rfl ?_
    show h * (if ε then y.2 * B.g _ else y.2) = if ε then h * y.2 * B.g _ else h * y.2
    cases ε
    · rfl
    · exact (mul_assoc _ _ _).symm⟩
  map_one' := Subtype.ext (Equiv.ext fun y => Prod.ext rfl (one_mul y.2))
  map_mul' h h' := Subtype.ext (Equiv.ext fun y => Prod.ext rfl (mul_assoc h h' y.2))

lemma toDeck_apply (h : B.H) (y : B.U.Cube) : (B.toDeck q h).1 y = (y.1, h * y.2) := rfl

/-- **The group `H` is the whole group of deck transformations.** -/
noncomputable def deckEquiv (hq : Function.Injective q.f) : B.H ≃* Deck (B.proj.comp q) :=
  MulEquiv.ofBijective (B.toDeck q) ⟨fun h h' e => by
    have := congrArg (fun f : Deck (B.proj.comp q) => (f.1 (B.b, 1)).2) e
    have : h * 1 = h' * 1 := this
    simpa using this, by
    rintro ⟨f, hf⟩
    refine ⟨(f (B.b, 1)).2, Subtype.ext ?_⟩
    refine Deck.ext B.conn (B.toDeck q _).2 hf (v := (B.b, 1)) B.b_col ?_
    rw [toDeck_apply]
    exact Prod.ext (hq (hf.1 (B.b, 1))).symm (mul_one _)⟩

lemma toDeck_ht (h : B.H) (y : B.U.Cube) :
    B.U.ht ((B.toDeck q h).1 y) = B.U.ht y + Multiplicative.toAdd (B.φ h) := by
  show Multiplicative.toAdd (B.φ (h * y.2)) + B.pot (B.lv y.1) =
    Multiplicative.toAdd (B.φ y.2) + B.pot (B.lv y.1) + _
  rw [map_mul, toAdd_mul]; ring

lemma deckEquiv_ht (hq : Function.Injective q.f) (f : Deck (B.proj.comp q)) (y : B.U.Cube) :
    B.U.ht (f.1 y) = B.U.ht y + Multiplicative.toAdd (B.φ ((B.deckEquiv q hq).symm f)) := by
  obtain ⟨h, rfl⟩ := (B.deckEquiv q hq).surjective f
  rw [MulEquiv.symm_apply_apply]; exact B.toDeck_ht q h y

/-- The orbits of `N` are the orbits of the deck transformations that keep heights. -/
lemma deck_orbits (hq : Function.Injective q.f) (t : ℤ) (k : ℕ) :
    Nat.card (Orb B.N (B.U.Sl B.acts t k)) =
      Nat.card (Quot fun x y : {y | y ∈ B.U.cross t ∧ (B.U.col y).card = k} =>
        ∃ f ∈ Deck (B.proj.comp q), (∀ z, B.U.ht (f z) = B.U.ht z) ∧ f x.1 = y.1) := by
  refine Nat.card_congr (Quot.congr (Equiv.refl _) fun x y => ?_)
  constructor
  · rintro ⟨n, hn⟩
    have hn : (n.1 : B.H) • y.1 = x.1 := congrArg Subtype.val hn
    have h1 : B.φ n.1⁻¹ = 1 := by rw [map_inv, n.2, inv_one]
    refine ⟨_, (B.toDeck q n.1⁻¹).2, fun z => ?_, ?_⟩
    · rw [B.toDeck_ht, h1]; simp
    · show n.1⁻¹ • x.1 = y.1
      rw [← hn, inv_smul_smul]
  · rintro ⟨f, hf, h1, h2⟩
    let h := (B.deckEquiv q hq).symm ⟨f, hf⟩
    have h3 : B.φ h = 1 := by
      have h4 : B.U.ht (f x.1) = _ := B.deckEquiv_ht q hq ⟨f, hf⟩ x.1
      rw [h1 x.1] at h4
      exact Multiplicative.toAdd.injective (left_eq_add.mp h4)
    have h4 : h • x.1 = y.1 := (congrArg (fun z : Deck (B.proj.comp q) => z.1 x.1)
      ((B.deckEquiv q hq).apply_symm_apply ⟨f, hf⟩)).trans h2
    refine ⟨⟨h, h3⟩⁻¹, Subtype.ext ?_⟩
    show h⁻¹ • y.1 = x.1
    rw [← h4, inv_smul_smul]

end deck

section levels

variable {Z : Cx (Fin 3)} (B : Based Z)

lemma cr_finite [Finite Z.Cube] (t : ℤ) (k : ℕ) : Finite (B.Cr t k) := by
  let F : B.Cr t k → Z.Cube × Fin k := fun s =>
    (s.1.1, ⟨(t - (s.1.2 + B.pot (B.lv s.1.1))).toNat, by have := s.2.2.2; omega⟩)
  refine Finite.of_injective F ?_
  rintro ⟨⟨c, m⟩, h1, h2, h3, h4⟩ ⟨⟨c', m'⟩, h1', h2', h3', h4'⟩ h
  obtain rfl : c = c' := congrArg Prod.fst h
  have h5 : (t - (m + B.pot (B.lv c))).toNat = (t - (m' + B.pot (B.lv c))).toNat :=
    congrArg (fun z : Z.Cube × Fin k => (z.2 : ℕ)) h
  have h3 : m + B.pot (B.lv c) ≤ t := h3
  have h3' : m' + B.pot (B.lv c) ≤ t := h3'
  obtain rfl : m = m' := by omega
  rfl

/-- Every level is nonempty. -/
lemma cross_nonempty [Finite Z.Cube] (D : ConeData Z false) (t : ℤ) : (B.U.cross t).Nonempty := by
  let D' := D.pull B.proj
  have up : ∀ v : B.U.Cube, B.U.col v = ∅ → ∃ e i, B.U.col e = {i} ∧ B.U.d false i e = v := by
    intro v hv
    have hn : ¬ D'.In v := fun h => by
      have h1 : D'.o v ∈ B.U.col v := (D'.a₃ v h).1
      rw [hv] at h1; simp at h1
    obtain ⟨-, h2, h3, -⟩ := D'.a₁ v hn
    have h2 : B.U.col (D'.ap v) = insert (D'.o v) (B.U.col v) := h2
    exact ⟨D'.ap v, D'.o v, by rw [h2, hv]; rfl, h3⟩
  obtain ⟨h, h0, -, hh⟩ := B.period D
  have h0 : (0 : ℤ) < h := by exact_mod_cast h0
  obtain ⟨a, ha⟩ := (hh (h * (t / h))).mpr (dvd_mul_right _ _)
  have key : ∀ m : ℕ, ∃ v, B.U.col v = ∅ ∧ B.U.ht v = h * (t / h) + m := by
    intro m
    induction m with
    | zero =>
      refine ⟨(B.b, a), B.b_col, ?_⟩
      show Multiplicative.toAdd (B.φ a) + B.pot (B.lv B.b) = _
      have : B.pot B.b = 0 := by unfold pot; rw [B.wd_b, map_one]; rfl
      rw [ha, B.lv_v _ B.b_col, this]; simp
    | succ m ih =>
      obtain ⟨v, hv, h1⟩ := ih
      obtain ⟨e, i, he, rfl⟩ := up v hv
      have mi : i ∈ B.U.col e := by rw [he]; simp
      refine ⟨B.U.d true i e, CubeCx.col_edge he true, ?_⟩
      rw [B.U.ht_bot i e mi] at h1
      rw [B.U.ht_top i e mi, h1]; push_cast; ring
  obtain ⟨v, hv, h1⟩ := key (t % h).toNat
  obtain ⟨e, i, he, rfl⟩ := up v hv
  have mi : i ∈ B.U.col e := by rw [he]; simp
  rw [B.U.ht_bot i e mi] at h1
  have h2 := Int.emod_nonneg t h0.ne'
  have h3 := Int.mul_ediv_add_emod t h
  have h4 : B.U.ht e = t := by rw [h1]; omega
  refine ⟨e, h4.le, ?_⟩
  show t < B.U.ht e + ((B.U.col e).card : ℤ)
  rw [he, h4, card_singleton]; simp

/-- The resolution, for a group identified with `N`. -/
theorem finRes_congr (I1 : CAT0Input) (hf : Flag Z) [Finite Z.Cube] (D : ∀ ε, ConeData Z ε) (t : ℤ)
    {K : Type} [Group K] (e : K ≃* B.N) :
    FinRes K (Nat.card (B.Cr t 3)) (Nat.card (B.Cr t 2)) (Nat.card (B.Cr t 1)) := by
  let _ : MulAction K B.U.Cube := MulAction.compHom _ e.toMonoidHom
  have hK : B.U.Acts K :=
    ⟨fun n c => B.acts.col (e n) c, fun n ε i c h => B.acts.d (e n) ε i c h,
      fun n c => B.acts.ht (e n) c, fun n c hc h =>
        (MulEquiv.map_eq_one_iff e).mp (B.acts.free (e n) c hc h)⟩
  let F : ∀ k, Orb K (B.U.Sl hK t k) ≃ Orb B.N (B.U.Sl B.acts t k) := fun k =>
    Quotient.congr ⟨fun s => ⟨s.1, s.2⟩, fun s => ⟨s.1, s.2⟩, fun _ => rfl, fun _ => rfl⟩ (by
      intro s s'
      constructor
      · rintro ⟨n, hn⟩
        exact ⟨e n, Subtype.ext (congrArg Subtype.val hn)⟩
      · rintro ⟨n, hn⟩
        refine ⟨e.symm n, Subtype.ext ?_⟩
        show e (e.symm n) • s'.1 = s.1
        rw [e.apply_symm_apply]; exact congrArg Subtype.val hn)
  have hfin : ∀ k, Finite (Orb K (B.U.Sl hK t k)) := fun k =>
    have := B.cr_finite t k
    Finite.of_equiv _ ((F k).trans (B.orbEquiv t k)).symm
  have R := CubeCx.finRes hK t (fun c => card_finset_fin_le _) (B.fibre I1 hf D t).2
    (B.cross_nonempty (D false) t) hfin
  rwa [Nat.card_congr ((F 1).trans (B.orbEquiv t 1)), Nat.card_congr ((F 2).trans (B.orbEquiv t 2)),
    Nat.card_congr ((F 3).trans (B.orbEquiv t 3))] at R

end levels
end Based

/-! ### Cubes of the universal cover of a component of `X n` -/

section paper

variable {n : ℕ}

/-- The lowest vertex of a cube. -/
def lowest (c : (X n).Cube) : (X n).Cube :=
  part c (fun i => (c.1 i).fin false) fun _ => .inr ⟨false, rfl⟩

/-- The `k`-cubes of the universal cover that cross the level `t + 1/2`. Such a cube is a `k`-cube of
`X n` with the class of a path from `b` to its lowest vertex. The signed length of the path is the
height of that vertex. -/
def crossing (n : ℕ) (b : (X n).Cube) (t : ℤ) (k : ℕ) : Set ((X n).Cube × Words (X n)) :=
  {p | ((X n).col p.1).card = k ∧
    (∃ w, Reach (X n) b (lowest p.1) w ∧ PresentedGroup.mk _ w = p.2) ∧
    Multiplicative.toAdd (height _ p.2) ≤ t ∧ t < Multiplicative.toAdd (height _ p.2) + k}

/-- The orbits of these cubes under the loops of signed length zero. -/
def Cells (n : ℕ) (b : (X n).Cube) (t : ℤ) (k : ℕ) : Type :=
  Quot fun p q : crossing n b t k =>
    p.1.1 = q.1.1 ∧ ∃ g ∈ levelLoops (X n) b, g * p.1.2 = q.1.2

open CdTwo.Comp in
/-- The orbits are counted by `Based.Cr`. -/
noncomputable def cellsEquiv {b : (X n).Cube} (hb : (X n).col b = ∅) (t : ℤ) (k : ℕ) :
    Cells n b t k ≃ (based (low n) hb).Cr t k := by
  let B := based (low n) hb
  have hc : ∀ p : crossing n b t k, Conn₀ (low n) b p.1.1 := fun p => p.2.2.1.imp fun _ h => h.1
  have ht : ∀ p : crossing n b t k, Multiplicative.toAdd (B.φ (toH (low n) hb p.1.2)) =
      Multiplicative.toAdd (height _ p.1.2) - B.pot (B.lv ⟨p.1.1, hc p⟩) := by
    intro p
    obtain ⟨w, hw, e⟩ := p.2.2.1
    have := (phi_path (low n) hb hw).2
    rw [e] at this; exact this
  let F : crossing n b t k → B.Cr t k := fun p =>
    ⟨(⟨p.1.1, hc p⟩, Multiplicative.toAdd (B.φ (toH (low n) hb p.1.2))), p.2.1, ⟨_, rfl⟩, by
      show _ + B.pot (B.lv ⟨p.1.1, hc p⟩) ≤ t
      rw [ht p]; have := p.2.2.2.1; omega, by
      show t < _ + B.pot (B.lv ⟨p.1.1, hc p⟩) + _
      rw [ht p]; have := p.2.2.2.2; omega⟩
  have hF : ∀ p q : crossing n b t k, F p = F q ↔
      p.1.1 = q.1.1 ∧ ∃ g ∈ levelLoops (X n) b, g * p.1.2 = q.1.2 := by
    intro p q
    constructor
    · intro h
      have h1 : p.1.1 = q.1.1 := congrArg (fun s : B.Cr t k => s.1.1.1) h
      have h2 : Multiplicative.toAdd (B.φ (toH (low n) hb p.1.2)) =
        Multiplicative.toAdd (B.φ (toH (low n) hb q.1.2)) := congrArg (fun s : B.Cr t k => s.1.2) h
      have h3 : (⟨p.1.1, hc p⟩ : (comp (low n) b).Cube) = ⟨q.1.1, hc q⟩ := Subtype.ext h1
      rw [ht p, ht q, h3] at h2
      have h2 := Multiplicative.toAdd.injective (sub_left_injective h2)
      obtain ⟨w, hw, e⟩ := p.2.2.1
      obtain ⟨w', hw', e'⟩ := q.2.2.1
      rw [← h1] at hw'
      refine ⟨h1, PresentedGroup.mk _ (w' * w⁻¹), ⟨⟨_, hw'.trans hw.inv, rfl⟩, ?_⟩, ?_⟩
      · show height (X n) _ = 1
        rw [map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one,
          e, e']
        exact h2.symm
      · rw [map_mul, map_inv, e, e', inv_mul_cancel_right]
    · rintro ⟨h1, g, hg, h2⟩
      refine Subtype.ext (Prod.ext (Subtype.ext h1) ?_)
      show Multiplicative.toAdd (B.φ (toH (low n) hb p.1.2)) =
        Multiplicative.toAdd (B.φ (toH (low n) hb q.1.2))
      have h3 : B.φ (toH (low n) hb g) = 1 := (phi_loop (low n) hb ⟨g, hg.1⟩).trans hg.2
      rw [← h2, map_mul, map_mul, h3, one_mul]
  refine Equiv.ofBijective (Quot.lift F fun p q h => (hF p q).mpr h) ⟨?_, ?_⟩
  · rintro ⟨p⟩ ⟨q⟩ h; exact Quot.sound ((hF p q).mp h)
  · rintro ⟨⟨⟨c, hc'⟩, m⟩, h1, ⟨a, ha⟩, h2, h3⟩
    have ha : Multiplicative.toAdd (B.φ a) = m := ha
    subst ha
    obtain ⟨u, hu, hu'⟩ := ofH_mem (low n) hb a
    let v := B.lv ⟨c, hc'⟩
    have hv := reach_val (low n) (B.wd_r v (B.lv_col _))
    have e1 : Multiplicative.toAdd (height (X n) (ofH (low n) hb a)) = Multiplicative.toAdd (B.φ a) := by
      have := phi_loop (low n) hb ⟨_, ofH_mem (low n) hb a⟩
      rw [← this]
      exact congrArg (fun z => Multiplicative.toAdd (B.φ z)) (toH_ofH (low n) hb a)
    have e2 : Multiplicative.toAdd (height (X n) (ofH (low n) hb a * P (low n) hb v)) =
        Multiplicative.toAdd (B.φ a) + B.pot v := by
      rw [map_mul, toAdd_mul, e1, P, height_psi]; rfl
    refine ⟨Quot.mk _ ⟨(c, ofH (low n) hb a * P (low n) hb v), h1, ⟨_, hu.trans hv, ?_⟩, ?_, ?_⟩, ?_⟩
    · rw [map_mul, hu']; rfl
    · rw [e2]; exact h2
    · rw [e2]; exact h3
    · refine Subtype.ext (Prod.ext rfl ?_)
      show Multiplicative.toAdd (B.φ (toH (low n) hb (ofH (low n) hb a * P (low n) hb v))) = _
      rw [map_mul, toH_ofH, P, toH_psi]
      have : B.cl (B.wd v) = 1 := B.rel (.wd (B.lv_col _))
      rw [this, mul_one]

end paper

/-- Hyperbolicity is invariant under isomorphism. -/
lemma HypGroup.congr {G K : Type} [Group G] [Group K] (h : HypGroup G) (e : K ≃* G) : HypGroup K := by
  obtain ⟨V, Δ, act, h1, h2, h3, h4, h5, h6⟩ := h
  let _ : MulAction K V := MulAction.compHom _ e.toMonoidHom
  refine ⟨V, Δ, inferInstance, h1, h2, fun g => h3 (e g), fun v => ?_, ?_, h6⟩
  · refine Set.Finite.of_finite_image (f := e) ((h4 v).subset ?_) e.injective.injOn
    rintro _ ⟨g, hg, rfl⟩; exact hg
  · refine Finite.of_surjective (α := Quotient (MulAction.orbitRel G V))
      (Quotient.lift (fun v => Quotient.mk _ v) ?_) ?_
    · rintro v w ⟨g, hg⟩
      refine Quotient.sound ⟨e.symm g, ?_⟩
      show e (e.symm g) • w = v
      rw [e.apply_symm_apply]; exact hg
    · rintro ⟨v⟩; exact ⟨Quotient.mk _ v, rfl⟩

end CdTwo

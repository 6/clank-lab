import BoundedTreewidth.CutUnl

/-!
# The quadratic inequality for labelled blocks
-/

namespace BTW

open scoped ENNReal

/-- Labelled blocks of tree-width at most `t`. -/
abbrev LB (t k : ℕ) : Type := {K : SimpleGraph (Fin k) // WidthLE K t ∧ IsBlock K}

/-- Labelled blocks with an ordered clique. -/
abbrev LMB (t s i : ℕ) : Type :=
  Σ K : LB t i, {f : Fin s → Fin i // ∀ x y, x ≠ y → K.1.Adj (f x) (f y)}

/-- The coefficients `β k * τ ^ k / k!`. -/
noncomputable def bLab (t : ℕ) (τ : ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  Nat.card (LB t k) * τ ^ k / k.factorial

/-- What a cut of a labelled block gives. -/
structure LEnc (t : ℕ) {k : ℕ} (K : LB t k) (s i j : ℕ) where
  cut : CutOf K.1 s i j
  w₁ : WidthLE (side K.1 cut.g₁ cut.f₁) t ∧ IsBlock (side K.1 cut.g₁ cut.f₁)
  w₂ : WidthLE (side K.1 cut.g₂ cut.f₂) t ∧ IsBlock (side K.1 cut.g₂ cut.f₂)

theorem exists_lenc {t k : ℕ} (hk : 16 * (t + 2) ≤ k) (K : LB t k) :
    ∃ q ∈ cutRange t k, Nonempty (LEnc t K q.1 q.2 (k + q.1 - q.2)) := by
  obtain ⟨s, i, j, C, hs2, hs, hij, hi, hj, hik, hjk, w1, w2⟩ := exists_cut t hk K.2.2 K.2.1
  obtain rfl : j = k + s - i := by omega
  exact ⟨⟨s, i⟩, Finset.mem_sigma.2 ⟨Finset.mem_Icc.2 ⟨hs2, hs⟩,
    Finset.mem_filter.2 ⟨Finset.mem_range.2 hik, hi, hj, hjk⟩⟩,
    ⟨C, ⟨w1, C.isBlock_side K.2.2 (by omega)⟩, ⟨w2, C.swap.isBlock_side K.2.2 (by omega)⟩⟩⟩

theorem side_iso {V : Type} {K : SimpleGraph V} {i s : ℕ} (g : Fin i ↪ V) (f : Fin s ↪ Fin i)
    (π : Fin i ≃ Fin i) : Nonempty (side K g f ≃g
      side K (π.toEmbedding.trans g) (f.trans π.symm.toEmbedding)) :=
  ⟨SimpleGraph.Iso.symm ⟨π, fun {a b} => (side_reindex g f π a b).symm⟩⟩

theorem lab_count {t : ℕ} {L : ℕ} (hL : ∀ (V : Type) [Fintype V] (G : SimpleGraph V), WidthLE G t →
      ∀ s, 1 ≤ s → Nat.card {f : Fin s → V // ∀ i j, i ≠ j → G.Adj (f i) (f j)} ≤
        L * Fintype.card V) {k : ℕ} (hk : 16 * (t + 2) ≤ k) :
    (Nat.card (LB t k) : ℝ≥0∞) / k.factorial ≤ ∑ q ∈ cutRange t k,
      ((2 : ℝ≥0∞) ^ (q.1 * q.1) *
          ((L : ℝ≥0∞) * ((q.2 : ℝ≥0∞) * (Nat.card (LB t q.2) : ℝ≥0∞) / (q.2.factorial : ℝ≥0∞))) *
        ((L : ℝ≥0∞) * (((k + q.1 - q.2 : ℕ) : ℝ≥0∞) * (Nat.card (LB t (k + q.1 - q.2)) : ℝ≥0∞) /
          ((k + q.1 - q.2).factorial : ℝ≥0∞)))) := by
  classical
  choose q hq E using fun K : LB t k => exists_lenc hk K
  replace E := fun K => (E K).some
  have hfin : ∀ n, Fintype (LB t n) := fun n => Fintype.ofFinite _
  -- the count for one shape
  have key : ∀ p ∈ cutRange t k, (Finset.univ.filter fun K : LB t k => q K = p).card *
      (p.2.factorial * (k + p.1 - p.2).factorial) ≤ k.factorial *
        ((L * (p.2 * Nat.card (LB t p.2))) *
          (L * ((k + p.1 - p.2) * Nat.card (LB t (k + p.1 - p.2)))) * 2 ^ (p.1 * p.1)) := by
    rintro ⟨s, i⟩ hp
    change _ * (i.factorial * (k + s - i).factorial) ≤ _
    set j := k + s - i
    have hs1 : 1 ≤ s := by
      have := (Finset.mem_Icc.1 (Finset.mem_sigma.1 hp).1).1
      change 2 ≤ s at this
      omega
    let 𝒦 := {K : LB t k // q K = ⟨s, i⟩}
    have E' : ∀ K : 𝒦, LEnc t K.1 s i j := by
      rintro ⟨K, hK⟩
      have := E K
      rw [hK] at this
      exact this
    let Z := (LMB t s i × LMB t s j) × (Fin s → Fin s → Bool)
    let c := fun x : 𝒦 × (Equiv.Perm (Fin i) × Equiv.Perm (Fin j)) =>
      (E' x.1).cut.reindex x.2.1 x.2.2
    have hc1 : ∀ x, WidthLE (side x.1.1.1 (c x).g₁ (c x).f₁) t ∧
        IsBlock (side x.1.1.1 (c x).g₁ (c x).f₁) := fun x => by
      obtain ⟨φ⟩ := side_iso (K := x.1.1.1) (E' x.1).cut.g₁ (E' x.1).cut.f₁ x.2.1
      exact ⟨(E' x.1).w₁.1.of_embed φ.symm.toEquiv.toEmbedding
        fun a b h => φ.symm.map_adj_iff.2 h, isBlock_iso φ (E' x.1).w₁.2⟩
    have hc2 : ∀ x, WidthLE (side x.1.1.1 (c x).g₂ (c x).f₂) t ∧
        IsBlock (side x.1.1.1 (c x).g₂ (c x).f₂) := fun x => by
      obtain ⟨φ⟩ := side_iso (K := x.1.1.1) (E' x.1).cut.g₂ (E' x.1).cut.f₂ x.2.2
      exact ⟨(E' x.1).w₂.1.of_embed φ.symm.toEquiv.toEmbedding
        fun a b h => φ.symm.map_adj_iff.2 h, isBlock_iso φ (E' x.1).w₂.2⟩
    let F : 𝒦 × (Equiv.Perm (Fin i) × Equiv.Perm (Fin j)) → Z := fun x =>
      ((⟨⟨_, hc1 x⟩, (c x).f₁, fun a b hab => side_adj.2
          (.inr ⟨(c x).f₁.injective.ne hab, ⟨a, rfl⟩, b, rfl⟩)⟩,
        ⟨⟨_, hc2 x⟩, (c x).f₂, fun a b hab => side_adj.2
          (.inr ⟨(c x).f₂.injective.ne hab, ⟨a, rfl⟩, b, rfl⟩)⟩),
        fun a b => decide (x.1.1.1.Adj ((c x).g₁ ((c x).f₁ a)) ((c x).g₁ ((c x).f₁ b))))
    -- two elements with the same image differ by a permutation of the labels
    have hF : ∀ x y, F x = F y → ∃ e : x.1.1.1 ≃g y.1.1.1, (∀ a, e ((c x).g₁ a) = (c y).g₁ a) ∧
        ∀ b, e ((c x).g₂ b) = (c y).g₂ b := by
      intro x y h
      have h1 := congrArg (fun z : Z => z.1.1.1.1) h
      have h2 := congrArg (fun z : Z => z.1.1.2.1) h
      have h3 := congrArg (fun z : Z => z.1.2.1.1) h
      have h4 := congrArg (fun z : Z => z.1.2.2.1) h
      have h5 := congrArg (fun z : Z => z.2) h
      exact (c x).reconstruct (c y) (DFunLike.coe_injective h2) (DFunLike.coe_injective h4) h1 h3
        fun a b => decide_eq_decide.1 (congrFun (congrFun h5 a) b)
    have hfib : ∀ z : Z, (Finset.univ.filter fun x => F x = z).card ≤ k.factorial := by
      intro z
      rcases Finset.eq_empty_or_nonempty (Finset.univ.filter fun x => F x = z) with h0 | ⟨x₀, hx₀⟩
      · rw [h0]; simp
      have hx₀ := (Finset.mem_filter.1 hx₀).2
      have hex : ∀ x : {x // F x = z}, ∃ e : Equiv.Perm (Fin k),
          (∀ a b, x₀.1.1.1.Adj a b ↔ x.1.1.1.1.Adj (e a) (e b)) ∧
          (∀ a, e ((c x₀).g₁ a) = (c x.1).g₁ a) ∧ ∀ b, e ((c x₀).g₂ b) = (c x.1).g₂ b := by
        intro x
        obtain ⟨e, h1, h2⟩ := hF x₀ x.1 (hx₀.trans x.2.symm)
        exact ⟨e.toEquiv, fun a b => e.map_adj_iff.symm, h1, h2⟩
      choose e h1 h2 h3 using hex
      have he : Function.Injective e := by
        intro x y hxy
        have hK : x.1.1 = y.1.1 := by
          apply Subtype.ext
          apply Subtype.ext
          ext a b
          obtain ⟨a, rfl⟩ := (e x).surjective a
          obtain ⟨b, rfl⟩ := (e x).surjective b
          rw [← h1 x, hxy, ← h1 y]
        obtain ⟨⟨K, π, π'⟩, hx⟩ := x
        obtain ⟨⟨K', ϖ, ϖ'⟩, hy⟩ := y
        have hK : K = K' := hK
        subst hK
        have e1 : π = ϖ := by
          ext a
          have := (h2 ⟨⟨K, π, π'⟩, hx⟩ a).symm.trans ((congrFun (congrArg DFunLike.coe hxy) _).trans
            (h2 ⟨⟨K, ϖ, ϖ'⟩, hy⟩ a))
          exact congrArg Fin.val ((E' K).cut.g₁.injective this)
        have e2 : π' = ϖ' := by
          ext a
          have := (h3 ⟨⟨K, π, π'⟩, hx⟩ a).symm.trans ((congrFun (congrArg DFunLike.coe hxy) _).trans
            (h3 ⟨⟨K, ϖ, ϖ'⟩, hy⟩ a))
          exact congrArg Fin.val ((E' K).cut.g₂.injective this)
        subst e1
        subst e2
        rfl
      have := Fintype.card_le_of_injective e he
      rw [Fintype.card_perm, Fintype.card_fin, Fintype.card_subtype] at this
      exact this
    have hcard : Fintype.card (𝒦 × (Equiv.Perm (Fin i) × Equiv.Perm (Fin j))) ≤
        k.factorial * Fintype.card Z := by
      rw [← Finset.card_univ, ← Finset.card_univ]
      refine (Finset.card_le_mul_card_image_of_maps_to (f := F) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _) k.factorial fun z _ => hfib z)
    have hMB : ∀ n, Fintype.card (LMB t s n) ≤ L * (n * Nat.card (LB t n)) := by
      intro n
      rw [Fintype.card_sigma]
      calc _ ≤ ∑ _K : LB t n, L * n := Finset.sum_le_sum fun K _ => by
            have := hL (Fin n) K.1 K.2.1 s hs1
            rwa [Fintype.card_fin, Nat.card_eq_fintype_card] at this
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Nat.card_eq_fintype_card, smul_eq_mul]; ring
    have hZ : Fintype.card Z ≤ (L * (i * Nat.card (LB t i))) * (L * (j * Nat.card (LB t j))) *
        2 ^ (s * s) := by
      simp only [Z, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      rw [← pow_mul]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (hMB i) (hMB j))
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_perm, Fintype.card_perm,
      Fintype.card_fin, Fintype.card_fin, Fintype.card_subtype] at hcard
    exact hcard.trans (Nat.mul_le_mul_left _ hZ)
  have hsum : (Nat.card (LB t k) : ℝ≥0∞) =
      ∑ p ∈ cutRange t k, ((Finset.univ.filter fun K : LB t k => q K = p).card : ℝ≥0∞) := by
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ,
      Finset.card_eq_sum_card_fiberwise (f := q) (t := cutRange t k) fun K _ => hq K]
    push_cast
    rfl
  rw [hsum, ENNReal.div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp => ?_
  have h1 := key p hp
  have f0 : ∀ n : ℕ, (n.factorial : ℝ≥0∞) ≠ 0 := fun n => by exact_mod_cast n.factorial_ne_zero
  have ft : ∀ n : ℕ, (n.factorial : ℝ≥0∞) ≠ ⊤ := fun n => ENNReal.natCast_ne_top _
  have h2 := (Nat.cast_le (α := ℝ≥0∞)).2 h1
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h2
  set x : ℝ≥0∞ := ((Finset.univ.filter fun K : LB t k => q K = p).card : ℝ≥0∞)
  set j := k + p.1 - p.2
  calc (k.factorial : ℝ≥0∞)⁻¹ * x
      = (k.factorial : ℝ≥0∞)⁻¹ * (x * (p.2.factorial * j.factorial)) *
          ((p.2.factorial : ℝ≥0∞)⁻¹ * (j.factorial : ℝ≥0∞)⁻¹) := by
        have h3 : ((p.2.factorial : ℝ≥0∞) * j.factorial) *
            ((p.2.factorial : ℝ≥0∞)⁻¹ * (j.factorial : ℝ≥0∞)⁻¹) = 1 := by
          rw [mul_mul_mul_comm, ENNReal.mul_inv_cancel (f0 _) (ft _),
            ENNReal.mul_inv_cancel (f0 _) (ft _), one_mul]
        rw [mul_assoc, mul_assoc x, h3, mul_one]
    _ ≤ (k.factorial : ℝ≥0∞)⁻¹ * (k.factorial *
          ((L * (p.2 * Nat.card (LB t p.2))) * (L * (j * Nat.card (LB t j))) * 2 ^ (p.1 * p.1))) *
          ((p.2.factorial : ℝ≥0∞)⁻¹ * (j.factorial : ℝ≥0∞)⁻¹) :=
        mul_le_mul' (mul_le_mul' le_rfl h2) le_rfl
    _ = _ := by
        rw [← mul_assoc (k.factorial : ℝ≥0∞)⁻¹, ENNReal.inv_mul_cancel (f0 _) (ft _), one_mul]
        simp only [ENNReal.div_eq_inv_mul]
        ring

/-- **[Lemma 4, labelled]** -/
theorem labCut {t : ℕ} {τ : ℝ≥0∞} (h0 : τ ≠ 0) (ht : τ ≠ ⊤) :
    Quadratic t fun k => (k : ℝ≥0∞) ^ 2 * bLab t τ k := by
  obtain ⟨L, hL⟩ := linearCliques t
  let m : ℝ≥0∞ := max 1 τ⁻¹
  have hm : m ≠ ⊤ := (max_lt ENNReal.one_lt_top (ENNReal.inv_lt_top.2 (pos_iff_ne_zero.2 h0))).ne
  let C : ℝ≥0∞ := 2 ^ ((t + 1) * (t + 1)) * m ^ (t + 1) * (L * L)
  have hC : C ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top hm))
    (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _))
  refine quadratic_of (k₀ := 16 * (t + 2)) hC fun k hk => ?_
  have h1 := lab_count hL hk
  rw [Finset.mul_sum]
  calc bLab t τ k = (Nat.card (LB t k) : ℝ≥0∞) / k.factorial * τ ^ k := by
        simp only [bLab, ENNReal.div_eq_inv_mul]; ring
    _ ≤ _ := mul_le_mul' h1 le_rfl
    _ ≤ _ := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨hs2, hs⟩ := Finset.mem_Icc.1 (Finset.mem_sigma.1 hq).1
        have hik := (Finset.mem_filter.1 (Finset.mem_sigma.1 hq).2)
        have hi := Finset.mem_range.1 hik.1
        set j := k + q.1 - q.2
        have h2 : τ ^ k ≤ m ^ (t + 1) * (τ ^ q.2 * τ ^ j) := by
          have h3 : q.2 + j = k + q.1 := by omega
          rw [← pow_add, h3, pow_add τ k]
          calc τ ^ k = τ ^ k * (τ⁻¹ ^ q.1 * τ ^ q.1) := by
                rw [← mul_pow, ENNReal.inv_mul_cancel h0 ht, one_pow, mul_one]
            _ = τ⁻¹ ^ q.1 * (τ ^ k * τ ^ q.1) := by ring
            _ ≤ m ^ q.1 * (τ ^ k * τ ^ q.1) := by gcongr; exact le_max_right (1 : ℝ≥0∞) τ⁻¹
            _ ≤ _ := mul_le_mul' (pow_le_pow_right₀ (le_max_left (1 : ℝ≥0∞) τ⁻¹) hs) le_rfl
        have h4 : (2 : ℝ≥0∞) ^ (q.1 * q.1) ≤ 2 ^ ((t + 1) * (t + 1)) :=
          pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hs hs)
        calc _ ≤ 2 ^ ((t + 1) * (t + 1)) * (L * (q.2 * Nat.card (LB t q.2) / q.2.factorial)) *
              (L * (j * Nat.card (LB t j) / j.factorial)) * (m ^ (t + 1) * (τ ^ q.2 * τ ^ j)) := by
              gcongr
          _ = _ := by simp only [bLab, C, ENNReal.div_eq_inv_mul]; ring

end BTW

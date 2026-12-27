import BoundedTreewidth.LabMoment
import BoundedTreewidth.Stable

/-!
# Cycle index sums of blocks and decorated blocks
-/

namespace BTW

open Published
open scoped ENNReal

variable {t : ℕ} {V W : Type}

/-! ### Products over cycles -/

/-- The cycles of a permutation. -/
abbrev Cyc (σ : Equiv.Perm V) : Type := Quotient (Equiv.Perm.SameCycle.setoid σ)

theorem cyc_eq [Fintype V] (σ : Equiv.Perm V) [Fintype (Cyc σ)] (s : ℕ → ℝ≥0∞) :
    cyc σ s = ∏ o : Cyc σ, s (Nat.card {v : V // (Quotient.mk _ v : Cyc σ) = o}) :=
  finprod_eq_prod_of_fintype _

theorem cyc_mk_eq {σ : Equiv.Perm V} {x y : V} :
    (Quotient.mk _ x : Cyc σ) = Quotient.mk _ y ↔ σ.SameCycle x y :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem sameCycle_map {σ : Equiv.Perm V} {τ : Equiv.Perm W} (f : V → W)
    (h : ∀ v, f (σ v) = τ (f v)) {x y : V} (hxy : σ.SameCycle x y) : τ.SameCycle (f x) (f y) := by
  have h1 : ∀ (n : ℕ) (x : V), f ((σ ^ n) x) = (τ ^ n) (f x) := by
    intro n
    induction n with
    | zero => intro x; rfl
    | succ n ih => intro x; rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        h, ih]
  obtain ⟨i, rfl⟩ := hxy
  rcases i with n | n
  · exact ⟨n, by simpa using (h1 n x).symm⟩
  · refine Equiv.Perm.SameCycle.symm ⟨(n + 1 : ℕ), ?_⟩
    rw [zpow_natCast, ← h1, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]
    have : ((n + 1 : ℕ) : ℤ) + Int.negSucc n = 0 := by omega
    rw [this]; rfl

theorem const_of_sameCycle {β : Type} {σ : Equiv.Perm V} {κ : V → β} (h : ∀ v, κ (σ v) = κ v)
    {x y : V} (hxy : σ.SameCycle x y) : κ x = κ y := by
  obtain ⟨i, hi⟩ := sameCycle_map (τ := (1 : Equiv.Perm β)) κ (fun v => (h v)) hxy
  simpa using hi

theorem cyc_congr {σ : Equiv.Perm V} {τ : Equiv.Perm W} (e : V ≃ W)
    (h : ∀ v, e (σ v) = τ (e v)) (s : ℕ → ℝ≥0∞) : cyc σ s = cyc τ s := by
  have h' : ∀ w, e.symm (τ w) = σ (e.symm w) := fun w => by
    rw [Equiv.symm_apply_eq, h, Equiv.apply_symm_apply]
  have h1 : ∀ x y, σ.SameCycle x y ↔ τ.SameCycle (e x) (e y) := fun x y =>
    ⟨sameCycle_map e h, fun hxy => by simpa using sameCycle_map e.symm h' hxy⟩
  let E : Cyc σ ≃ Cyc τ := Quotient.congr e h1
  refine finprod_eq_of_bijective E E.bijective fun o => ?_
  congr 1
  refine Nat.card_congr (e.subtypeEquiv fun v => ?_)
  change _ ↔ E (Quotient.mk _ v) = E o
  exact E.apply_eq_iff_eq.symm

theorem cyc_mono [Fintype V] (σ : Equiv.Perm V) {s s' : ℕ → ℝ≥0∞} (w : ℝ≥0∞)
    (h : ∀ j, 1 ≤ j → s j ≤ w ^ j * s' j) : cyc σ s ≤ w ^ Fintype.card V * cyc σ s' := by
  classical
  have : Fintype (Cyc σ) := Fintype.ofFinite _
  have h1 : ∑ o : Cyc σ, Nat.card {v : V // (Quotient.mk _ v : Cyc σ) = o} = Fintype.card V := by
    rw [← Nat.card_sigma, Nat.card_congr (Equiv.sigmaFiberEquiv _), Nat.card_eq_fintype_card]
  rw [cyc_eq, cyc_eq, ← h1, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod fun o _ => h _ ?_
  obtain ⟨v, rfl⟩ := Quotient.exists_rep o
  have : Nonempty {v' : V // (Quotient.mk _ v' : Cyc σ) = Quotient.mk _ v} := ⟨⟨v, rfl⟩⟩
  exact Nat.card_pos

theorem cyc_option [Fintype V] (σ : Equiv.Perm V) (s : ℕ → ℝ≥0∞) :
    cyc (Equiv.optionCongr σ) s = s 1 * cyc σ s := by
  classical
  let τ : Equiv.Perm (Option V) := Equiv.optionCongr σ
  have : Fintype (Cyc σ) := Fintype.ofFinite _
  have : Fintype (Cyc τ) := Fintype.ofFinite _
  -- being `none` is constant on cycles
  have hn : ∀ x y, τ.SameCycle x y → (x = none ↔ y = none) := fun x y h => by
    have := const_of_sameCycle (κ := fun v : Option V => (v = none : Prop)) (σ := τ)
      (fun v => by cases v <;> simp [τ]) h
    exact iff_of_eq this
  have hs : ∀ x y : V, σ.SameCycle x y ↔ τ.SameCycle (some x) (some y) := by
    refine fun x y => ⟨sameCycle_map some fun v => rfl, fun h => ?_⟩
    have := const_of_sameCycle (σ := τ)
      (κ := fun v : Option V => (v.elim False fun y => σ.SameCycle x y : Prop)) (fun v => by
        rcases v with _ | v
        · rfl
        · change (σ.SameCycle x (σ v)) = (σ.SameCycle x v)
          exact propext Equiv.Perm.sameCycle_apply_right) h
    exact (iff_of_eq this).1 (Equiv.Perm.SameCycle.refl _ _)
  let E : Option (Cyc σ) → Cyc τ := fun o => o.elim (Quotient.mk _ none)
    (Quotient.map' some fun x y h => (hs x y).1 h)
  have hE : Function.Bijective E := by
    constructor
    · rintro (_ | a) (_ | b) h
      · rfl
      · obtain ⟨b, rfl⟩ := Quotient.exists_rep b
        exact absurd ((hn _ _ (cyc_mk_eq.1 h)).1 rfl) (by simp)
      · obtain ⟨a, rfl⟩ := Quotient.exists_rep a
        exact absurd ((hn _ _ (cyc_mk_eq.1 h)).2 rfl) (by simp)
      · obtain ⟨a, rfl⟩ := Quotient.exists_rep a
        obtain ⟨b, rfl⟩ := Quotient.exists_rep b
        exact congrArg some (cyc_mk_eq.2 ((hs _ _).2 (cyc_mk_eq.1 h)))
    · intro o
      obtain ⟨v | v, rfl⟩ := Quotient.exists_rep o
      · exact ⟨none, rfl⟩
      · exact ⟨some (Quotient.mk _ v), rfl⟩
  rw [cyc_eq, cyc_eq, ← Fintype.prod_bijective E hE _ _ fun _ => rfl, Fintype.prod_option]
  congr 1
  · congr 1
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨none, rfl⟩⟩⟩
    rw [(hn _ _ (cyc_mk_eq.1 a.2)).2 rfl, (hn _ _ (cyc_mk_eq.1 b.2)).2 rfl]
  · refine Finset.prod_congr rfl fun o _ => ?_
    obtain ⟨o, rfl⟩ := Quotient.exists_rep o
    congr 1
    refine (Nat.card_congr (Equiv.ofBijective
      (fun v : {v : V // (Quotient.mk _ v : Cyc σ) = Quotient.mk _ o} =>
        (⟨some v.1, cyc_mk_eq.2 ((hs _ _).1 (cyc_mk_eq.1 v.2))⟩ :
          {v : Option V // (Quotient.mk _ v : Cyc τ) = E (some (Quotient.mk _ o))})) ⟨?_, ?_⟩)).symm
    · intro a b h
      exact Subtype.ext (Option.some_injective _ (congrArg Subtype.val h))
    · rintro ⟨v | v, hv⟩
      · exact absurd ((hn _ _ (cyc_mk_eq.1 hv)).1 rfl) (by simp)
      · exact ⟨⟨v, cyc_mk_eq.2 ((hs _ _).2 (cyc_mk_eq.1 hv))⟩, rfl⟩

/-- Sums over functions with a weight that depends on the argument. -/
theorem tsum_pi_fintype {ι β : Type} [Fintype ι] (g : ι → β → ℝ≥0∞) :
    ∑' f : ι → β, ∏ i, g i (f i) = ∏ i, ∑' x, g i x := by
  classical
  let e := Fintype.equivFin ι
  rw [← (e.symm.arrowCongr (Equiv.refl β)).tsum_eq fun f : ι → β => ∏ i, g i (f i)]
  have h : ∀ f : Fin (Fintype.card ι) → β,
      ∏ i, g i ((e.symm.arrowCongr (Equiv.refl β)) f i) = ∏ i, g (e.symm i) (f i) := fun f =>
    Fintype.prod_equiv e _ _ fun i => by simp [e]
  rw [tsum_congr h, tsum_pi_prod fun i : Fin (Fintype.card ι) => g (e.symm i)]
  exact Fintype.prod_equiv e.symm _ _ fun i => rfl

/-- The sum over the colourings that a permutation preserves. -/
theorem sum_colour [Fintype V] {β : Type} (σ : Equiv.Perm V) (size : β → ℕ) (x : ℝ≥0∞) :
    ∑' κ : {κ : V → β // ∀ v, κ (σ v) = κ v}, ∏ v, x ^ size (κ.1 v) =
      cyc σ fun j => ∑' c : β, (x ^ j) ^ size c := by
  classical
  have : Fintype (Cyc σ) := Fintype.ofFinite _
  let e : (Cyc σ → β) ≃ {κ : V → β // ∀ v, κ (σ v) = κ v} :=
    { toFun := fun f => ⟨fun v => f (Quotient.mk _ v), fun v => congrArg f
        (cyc_mk_eq.2 (Equiv.Perm.SameCycle.symm ⟨1, by simp⟩))⟩
      invFun := fun κ => Quotient.lift κ.1 fun _ _ h => const_of_sameCycle κ.2 h
      left_inv := fun f => by
        funext o
        obtain ⟨v, rfl⟩ := Quotient.exists_rep o
        rfl
      right_inv := fun κ => rfl }
  rw [← e.tsum_eq, cyc_eq, ← tsum_pi_fintype]
  refine tsum_congr fun f => ?_
  change ∏ v : V, (fun o => x ^ size (f o)) (Quotient.mk _ v : Cyc σ) = _
  rw [← Finset.prod_fiberwise' Finset.univ (fun v : V => (Quotient.mk _ v : Cyc σ))
    fun o => x ^ size (f o)]
  refine Finset.prod_congr rfl fun o _ => ?_
  rw [Finset.prod_const, ← pow_mul, ← pow_mul, mul_comm, Nat.card_eq_fintype_card,
    Fintype.card_subtype]

/-! ### Blocks -/

/-- Automorphisms of labelled blocks. -/
abbrev AB (t k : ℕ) : Type :=
  {p : Equiv.Perm (Fin k) × SimpleGraph (Fin k) // widthG t _ p.2 ∧ IsBlock p.2 ∧ Fixes p.1 p.2}

/-- `k!` times the part of order `k` of the cycle index sum of the blocks. -/
noncomputable def ZBk (t k : ℕ) (s : ℕ → ℝ≥0∞) : ℝ≥0∞ := ∑' p : AB t k, cyc p.1.1 s

theorem ZBk_mono {k : ℕ} {s s' : ℕ → ℝ≥0∞} (w : ℝ≥0∞) (h : ∀ j, 1 ≤ j → s j ≤ w ^ j * s' j) :
    ZBk t k s ≤ w ^ k * ZBk t k s' := by
  rw [ZBk, ZBk, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun p => ?_
  have := cyc_mono p.1.1 w h
  rwa [Fintype.card_fin] at this

/-- Automorphisms of labelled blocks with colourings that they preserve. -/
abbrev CB (t k : ℕ) : Type :=
  Σ p : AB t k, {κ : Fin k → Col (widthClass t) // ∀ v, κ (p.1.1 v) = κ v}

theorem ZBk_eq (k : ℕ) (x : ℝ≥0∞) : ZBk t k (fun j => Rgf (widthClass t) (x ^ j)) =
    ∑' c : CB t k, ∏ v, x ^ (c.2.1 v).size := by
  rw [ENNReal.tsum_sigma', ZBk]
  exact tsum_congr fun p => (sum_colour p.1.1 Col.size x).symm

/-- The decorated block. -/
def CB.piece {k : ℕ} (c : CB t k) : Piece (Col (widthClass t)) (Fin k) (Fin 0) :=
  ⟨c.1.1.2, fun _ i => i.elim0, c.2.1⟩

/-- [Burnside] -/
theorem ZBk_le (k : ℕ) (x : ℝ≥0∞) : ZBk t k (fun j => Rgf (widthClass t) (x ^ j)) ≤
    k.factorial * blkWeight (widthClass t) x k := by
  classical
  have f0 : (k.factorial : ℝ≥0∞) ≠ 0 := by exact_mod_cast k.factorial_ne_zero
  have ft : (k.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  let g : CB t k → Blk (widthClass t) k := fun c =>
    ⟨Quotient.mk _ c.piece, c.piece, rfl, real_of_block c.1.2.2.1 c.1.2.1⟩
  have h : ∑' c : CB t k, (k.factorial : ℝ≥0∞)⁻¹ * (g c).1.wt x ≤ blkWeight (widthClass t) x k := by
    refine tsum_fibre_le g (fun _ => (k.factorial : ℝ≥0∞)⁻¹) (fun b => b.1.wt x) fun c₀ => ?_
    refine ⟨Equiv.Perm (Fin k), inferInstance, ?_, fun c _ => ?_⟩
    · have hi : ∀ p : {p : Piece (Col (widthClass t)) (Fin k) (Fin 0) // Nonempty (c₀.piece.Iso p)},
          ∃ _i : c₀.piece.Iso p.1, True := fun p => ⟨p.2.some, trivial⟩
      choose i _ using hi
      have hp : ∀ c : {c // g c = g c₀}, Nonempty (c₀.piece.Iso c.1.piece) := fun c =>
        Quotient.exact (congrArg Subtype.val c.2.symm)
      let h : {c // g c = g c₀} → Equiv.Perm (Fin k) := fun c =>
        (i ⟨c.1.piece, hp c⟩).e.trans c.1.1.1.1
      refine ⟨⟨h, fun c c' hcc => ?_⟩⟩
      have hG : ∀ (c : {c // g c = g c₀}) a b,
          c.1.1.1.2.Adj (h c a) (h c b) ↔ c₀.1.1.2.Adj a b := fun c a b =>
        (c.1.1.2.2.2 _ _).trans ((i ⟨c.1.piece, hp c⟩).adj a b).symm
      have hκ : ∀ (c : {c // g c = g c₀}) a, c.1.2.1 (h c a) = c₀.2.1 a := fun c a =>
        (c.1.2.2 _).trans ((i ⟨c.1.piece, hp c⟩).col a).symm
      have e1 : c.1.1.1.2 = c'.1.1.1.2 := by
        ext a b
        obtain ⟨a, rfl⟩ := (h c).surjective a
        obtain ⟨b, rfl⟩ := (h c).surjective b
        rw [hG, hcc, hG]
      have e2 : c.1.2.1 = c'.1.2.1 := by
        funext a
        obtain ⟨a, rfl⟩ := (h c).surjective a
        rw [hκ, hcc, hκ]
      have e3 : c.1.piece = c'.1.piece := by unfold CB.piece; rw [e1, e2]
      have e4 : c.1.1.1.1 = c'.1.1.1.1 := by
        ext a
        obtain ⟨a, rfl⟩ := (i ⟨c.1.piece, hp c⟩).e.surjective a
        have h1 : c.1.1.1.1 ((i ⟨c.1.piece, hp c⟩).e a) =
            c'.1.1.1.1 ((i ⟨c'.1.piece, hp c'⟩).e a) := DFunLike.congr_fun hcc a
        rw [h1]
        congr 3
        have : (⟨c.1.piece, hp c⟩ : {p : Piece (Col (widthClass t)) (Fin k) (Fin 0) //
          Nonempty (c₀.piece.Iso p)}) = ⟨c'.1.piece, hp c'⟩ := Subtype.ext e3
        rw [this]
      obtain ⟨⟨⟨⟨σ, K⟩, hK⟩, κ, hκ'⟩, hc⟩ := c
      obtain ⟨⟨⟨⟨σ', K'⟩, hK'⟩, κ', hκ''⟩, hc'⟩ := c'
      obtain rfl : K = K' := e1
      obtain rfl : κ = κ' := e2
      obtain rfl : σ = σ' := e4
      rfl
    · rw [Fintype.card_perm, Fintype.card_fin, ENNReal.inv_mul_cancel f0 ft]
  rw [ENNReal.tsum_mul_left] at h
  rw [ZBk_eq]
  calc _ = (k.factorial : ℝ≥0∞) * ((k.factorial : ℝ≥0∞)⁻¹ * ∑' c : CB t k, (g c).1.wt x) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel f0 ft, one_mul]; rfl
    _ ≤ _ := mul_le_mul' le_rfl h

/-- The derived cycle index sum. -/
theorem ZB'_le (s : ℕ → ℝ≥0∞) : s 1 * ZB' (widthG t) s ≤
    ∑' k : ℕ, (k : ℝ≥0∞) * ((k.factorial : ℝ≥0∞)⁻¹ * ZBk t k s) := by
  classical
  rw [ZB', ← ENNReal.tsum_mul_left]
  refine le_trans (ENNReal.tsum_le_tsum fun n => ?_) (ENNReal.tsum_comp_le_tsum_of_injective
    (add_left_injective 1) fun k : ℕ => (k : ℝ≥0∞) * ((k.factorial : ℝ≥0∞)⁻¹ * ZBk t k s))
  have hn0 : ((n + 1 : ℕ) : ℝ≥0∞) ≠ 0 := by exact_mod_cast n.succ_ne_zero
  have hnt : ((n + 1 : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have h4 : ((n + 1 : ℕ) : ℝ≥0∞) * ((n + 1).factorial : ℝ≥0∞)⁻¹ = (n.factorial : ℝ≥0∞)⁻¹ := by
    rw [Nat.factorial_succ, Nat.cast_mul, ENNReal.mul_inv (.inl hn0) (.inl hnt), ← mul_assoc,
      ENNReal.mul_inv_cancel hn0 hnt, one_mul]
  rw [← mul_assoc _ _ (ZBk t (n + 1) s), h4, mul_left_comm]
  refine mul_le_mul' le_rfl ?_
  rw [← ENNReal.tsum_mul_left]
  let e : Option (Fin n) ≃ Fin (n + 1) := (finSuccEquiv n).symm
  let F : {p : Equiv.Perm (Fin n) × SimpleGraph (Option (Fin n)) //
      widthG t _ p.2 ∧ IsBlock p.2 ∧ Fixes (Equiv.optionCongr p.1) p.2} → AB t (n + 1) := fun p =>
    ⟨(e.permCongr (Equiv.optionCongr p.1.1), p.1.2.comap e.symm),
      WidthLE.of_embed e.symm.toEmbedding (fun _ _ h => h) p.2.1,
      isBlock_iso (SimpleGraph.Iso.comap e.symm p.1.2).symm p.2.2.1, fun x y => by
        change p.1.2.Adj (e.symm (e _)) (e.symm (e _)) ↔ _
        rw [e.symm_apply_apply, e.symm_apply_apply]
        exact p.2.2.2 _ _⟩
  have hF : Function.Injective F := by
    rintro ⟨⟨σ, K⟩, h⟩ ⟨⟨σ', K'⟩, h'⟩ hp
    have h1 : e.permCongr (Equiv.optionCongr σ) = e.permCongr (Equiv.optionCongr σ') :=
      congrArg (fun p : AB t (n + 1) => p.1.1) hp
    have h2 : K.comap e.symm = K'.comap e.symm := congrArg (fun p : AB t (n + 1) => p.1.2) hp
    obtain rfl : σ = σ' := Equiv.optionCongr_injective (e.permCongr.injective h1)
    obtain rfl : K = K' := by
      ext a b
      have := congrArg (fun G : SimpleGraph (Fin (n + 1)) => G.Adj (e a) (e b)) h2
      simpa using this
    rfl
  refine le_trans (ENNReal.tsum_le_tsum fun p => ?_) (ENNReal.tsum_comp_le_tsum_of_injective hF
    fun p : AB t (n + 1) => cyc p.1.1 s)
  rw [← cyc_option]
  exact (cyc_congr e (fun v => by simp [F]) s).le

end BTW

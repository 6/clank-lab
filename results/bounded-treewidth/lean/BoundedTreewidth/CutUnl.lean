import BoundedTreewidth.Cut
import BoundedTreewidth.Crit

/-!
# The quadratic inequality for decorated blocks
-/

namespace BTW

open scoped ENNReal

/-- The pairs `(s, i)` that can occur for a cut of a block with `k` vertices. -/
def cutRange (t k : ℕ) : Finset (Σ _ : ℕ, ℕ) :=
  (Finset.Icc 2 (t + 1)).sigma fun s =>
    (Finset.range k).filter fun i => k ≤ 4 * i ∧ k ≤ 4 * (k + s - i) ∧ k + s - i < k

theorem quadratic_of {t k₀ : ℕ} {b : ℕ → ℝ≥0∞} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    (h : ∀ k, k₀ ≤ k → b k ≤ C * ∑ q ∈ cutRange t k,
      (q.2 * b q.2) * ((k + q.1 - q.2 : ℕ) * b (k + q.1 - q.2))) :
    Quadratic t fun k => (k : ℝ≥0∞) ^ 2 * b k := by
  refine ⟨16 * C, k₀, ENNReal.mul_ne_top (by simp) hC, fun k hk => ?_⟩
  rw [← Finset.sum_sigma (Finset.Icc 2 (t + 1)) (fun s =>
    (Finset.range k).filter fun i => k ≤ 4 * i ∧ k ≤ 4 * (k + s - i) ∧ k + s - i < k)
    (fun q : Σ _ : ℕ, ℕ => (q.2 : ℝ≥0∞) ^ 2 * b q.2 *
      (((k + q.1 - q.2 : ℕ) : ℝ≥0∞) ^ 2 * b (k + q.1 - q.2)))]
  change _ ≤ 16 * C * ∑ q ∈ cutRange t k, _
  calc (k : ℝ≥0∞) ^ 2 * b k ≤ (k : ℝ≥0∞) ^ 2 * (C * ∑ q ∈ cutRange t k,
      (q.2 * b q.2) * ((k + q.1 - q.2 : ℕ) * b (k + q.1 - q.2))) := by gcongr; exact h k hk
    _ = C * ∑ q ∈ cutRange t k, (k : ℝ≥0∞) ^ 2 *
      ((q.2 * b q.2) * ((k + q.1 - q.2 : ℕ) * b (k + q.1 - q.2))) := by
        rw [← Finset.mul_sum]; ring
    _ ≤ C * ∑ q ∈ cutRange t k, 16 * ((q.2 : ℝ≥0∞) ^ 2 * b q.2 *
      (((k + q.1 - q.2 : ℕ) : ℝ≥0∞) ^ 2 * b (k + q.1 - q.2))) := by
        refine mul_le_mul' le_rfl (Finset.sum_le_sum fun q hq => ?_)
        have h1 : k ≤ 4 * q.2 ∧ k ≤ 4 * (k + q.1 - q.2) := by
          have := (Finset.mem_filter.1 (Finset.mem_sigma.1 hq).2).2
          exact ⟨this.1, this.2.1⟩
        have h2 : (k : ℝ≥0∞) ^ 2 ≤ 16 * (q.2 * (k + q.1 - q.2 : ℕ)) := by
          have := Nat.mul_le_mul h1.1 h1.2
          have h3 : k ^ 2 ≤ 16 * (q.2 * (k + q.1 - q.2)) := by
            calc k ^ 2 = k * k := sq k
              _ ≤ _ := this
              _ = _ := by ring
          exact_mod_cast h3
        calc _ ≤ 16 * (q.2 * (k + q.1 - q.2 : ℕ)) *
              ((q.2 * b q.2) * ((k + q.1 - q.2 : ℕ) * b (k + q.1 - q.2))) :=
              mul_le_mul' h2 le_rfl
          _ = _ := by ring
    _ = _ := by rw [← Finset.mul_sum]; ring

variable {t : ℕ}

theorem stars (ht : 1 ≤ t) : (widthClass t).Stars := fun m => star_width m ht

theorem isBlock_iso {V W : Type} [Finite V] {G : SimpleGraph V} {H : SimpleGraph W} (φ : G ≃g H)
    (h : IsBlock G) : IsBlock H := by
  refine ⟨φ.toEquiv.nontrivial_congr.1 h.1, φ.connected_iff.1 h.2.1, fun w => ?_⟩
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  have h1 : Avoid G (φ.symm w) (φ.symm a) (φ.symm b) :=
    h.avoid (φ.symm.injective.ne ha) (φ.symm.injective.ne hb)
  have h2 : Avoid H w a b := by
    have := Avoid.map (H := H) φ φ.injective (fun _ _ h => φ.map_adj_iff.2 h) h1
    simpa using this
  have key : ∀ b, Avoid H w a b → ∃ hb : b ≠ w, (H.induce {w}ᶜ).Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro b hab
    induction hab with
    | refl => exact ⟨ha, .refl _⟩
    | tail _ hs ih =>
      obtain ⟨hy, ih⟩ := ih
      exact ⟨hs.2.2, ih.trans (SimpleGraph.Adj.reachable hs.1)⟩
  exact (key b h2).2

/-- A block of the class with colours is a decorated block. -/
theorem real_of_block {C : Type} {𝒢 : GClass} {i : ℕ} {p : Piece C (Fin i) (Fin 0)}
    (h1 : IsBlock p.G) (h2 : 𝒢.mem p.G) : p.Real 𝒢 := by
  refine ⟨Fin i, inferInstance, p.G, ⟨Sum.elim id Fin.elim0, ?_⟩, h2, h1, fun _ _ => Iff.rfl,
    fun _ x => x.elim0, fun u w _ => ⟨.inl w, rfl⟩⟩
  rintro (a | a) (b | b) h
  · exact congrArg Sum.inl h
  · exact b.elim0
  · exact a.elim0
  · exact a.elim0

theorem Piece.Real.mem {C : Type} {𝒢 : GClass} {i : ℕ} {p : Piece C (Fin i) (Fin 0)}
    (h : p.Real 𝒢) : 𝒢.mem p.G := by
  obtain ⟨V, _, K, f, hK, -, h1, -⟩ := h
  exact 𝒢.of_embed ⟨fun u => f (.inl u), fun a b h => Sum.inl_injective (f.injective h)⟩
    (fun _ _ h => (h1 _ _).1 h) hK

theorem side_reindex {V : Type} {K : SimpleGraph V} {i s : ℕ} (g : Fin i ↪ V) (f : Fin s ↪ Fin i)
    (π : Fin i ≃ Fin i) (a b : Fin i) :
    (side K (π.toEmbedding.trans g) (f.trans π.symm.toEmbedding)).Adj a b ↔
      (side K g f).Adj (π a) (π b) := by
  have h : ∀ a, a ∈ Set.range (f.trans π.symm.toEmbedding) ↔ π a ∈ Set.range f := by
    intro a
    constructor
    · rintro ⟨x, rfl⟩; exact ⟨x, by simp⟩
    · rintro ⟨x, hx⟩; exact ⟨x, by simp [hx]⟩
  rw [side_adj, side_adj, h, h, π.injective.ne_iff]
  rfl

/-! ### Blocks with colours from any set -/

/-- Isomorphism classes of blocks of tree-width at most `t` with `k` vertices and a colour from `κ`
on each vertex. -/
def CBlk (κ : Type) (t k : ℕ) : Type :=
  {c : Quotient (Piece.setoid (C := κ) (U := Fin k) (τ := Fin 0)) //
    ∃ p, Quotient.mk _ p = c ∧ IsBlock p.G ∧ WidthLE p.G t}

/-- The weight `r ^ m(H)`, where `m(H)` is the sum of the sizes of the colours. -/
noncomputable def CBlk.wt {κ : Type} (m : κ → ℕ) (r : ℝ≥0∞) {t k : ℕ} (c : CBlk κ t k) : ℝ≥0∞ :=
  Quotient.lift (fun p : Piece κ (Fin k) (Fin 0) => ∏ u, r ^ m (p.col u))
    (fun _ _ (h : Nonempty (Piece.Iso _ _)) =>
      h.elim fun i => Fintype.prod_equiv i.e _ _ fun u => by rw [i.col]) c.1

/-- The total weight of the coloured blocks with `k` vertices. -/
noncomputable def colWeight {κ : Type} (m : κ → ℕ) (t : ℕ) (r : ℝ≥0∞) (k : ℕ) : ℝ≥0∞ :=
  ∑' c : CBlk κ t k, c.wt m r

variable {κ : Type} {m : κ → ℕ}

theorem CBlk.out_spec {k : ℕ} (c : CBlk κ t k) : IsBlock c.1.out.G ∧ WidthLE c.1.out.G t := by
  obtain ⟨p, hp, h1, h2⟩ := c.2
  obtain ⟨i⟩ := Quotient.exact (hp.trans (Quotient.out_eq c.1).symm)
  let φ : p.G ≃g c.1.out.G := ⟨i.e, (i.adj _ _).symm⟩
  exact ⟨isBlock_iso φ h1, (widthClass t).of_embed φ.symm.toEmbedding.toEmbedding
    (fun _ _ h => φ.symm.map_adj_iff.2 h) h2⟩

/-- What a cut of a coloured block records. -/
structure Enc (e : κ) {k : ℕ}
    (c : CBlk κ t k) (s i j : ℕ) where
  cut : CutOf c.1.out.G s i j
  c₁ : CBlk κ t i
  c₂ : CBlk κ t j
  G₁ : side c.1.out.G cut.g₁ cut.f₁ = c₁.1.out.G
  G₂ : side c.1.out.G cut.g₂ cut.f₂ = c₂.1.out.G
  col₁ : ∀ a, c₁.1.out.col a = c.1.out.col (cut.g₁ a)
  col₂ : ∀ b, b ∉ Set.range cut.f₂ → c₂.1.out.col b = c.1.out.col (cut.g₂ b)
  col₂' : ∀ x, c₂.1.out.col (cut.f₂ x) = e

/-- Rename the vertices so that a coloured block becomes the chosen representative. -/
theorem exists_blk {i : ℕ} (p : Piece (κ) (Fin i) (Fin 0)) (h1 : IsBlock p.G)
    (h2 : WidthLE p.G t) : ∃ (c : CBlk κ t i) (π : Fin i ≃ Fin i),
      (∀ a b, c.1.out.G.Adj a b ↔ p.G.Adj (π a) (π b)) ∧ ∀ a, c.1.out.col a = p.col (π a) := by
  let c : CBlk κ t i := ⟨Quotient.mk _ p, p, rfl, h1, h2⟩
  have ψ : Piece.Iso c.1.out p := (Quotient.exact (Quotient.out_eq c.1)).some
  exact ⟨c, ψ.e, ψ.adj, ψ.col⟩

theorem exists_enc (e : κ) {k : ℕ}
    (hk : 16 * (t + 2) ≤ k) (c : CBlk κ t k) :
    ∃ q ∈ cutRange t k, Nonempty (Enc e c q.1 q.2 (k + q.1 - q.2)) := by
  classical
  have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  have hb : IsBlock c.1.out.G := c.out_spec.1
  obtain ⟨s, i, j, C, hs2, hs, hij, hi, hj, hik, hjk, w1, w2⟩ :=
    exists_cut t hk hb c.out_spec.2
  obtain rfl : j = k + s - i := by omega
  refine ⟨⟨s, i⟩, Finset.mem_sigma.2 ⟨Finset.mem_Icc.2 ⟨hs2, hs⟩,
    Finset.mem_filter.2 ⟨Finset.mem_range.2 hik, hi, hj, hjk⟩⟩, ?_⟩
  obtain ⟨c₁, π₁, h1, h1'⟩ := exists_blk ⟨side c.1.out.G C.g₁ C.f₁, fun _ x => x.elim0,
    fun a => c.1.out.col (C.g₁ a)⟩ (C.isBlock_side hb (by omega)) w1
  obtain ⟨c₂, π₂, h2, h2'⟩ := exists_blk ⟨side c.1.out.G C.g₂ C.f₂, fun _ x => x.elim0,
    fun b => if b ∈ Set.range C.f₂ then e else c.1.out.col (C.g₂ b)⟩
    (C.swap.isBlock_side hb (by omega)) w2
  refine ⟨⟨C.reindex π₁ π₂, c₁, c₂, ?_, ?_, h1', ?_, ?_⟩⟩
  · ext a b
    rw [h1]
    exact side_reindex C.g₁ C.f₁ π₁ a b
  · ext a b
    rw [h2]
    exact side_reindex C.g₂ C.f₂ π₂ a b
  · intro b hb
    rw [h2']
    refine ite_eq_right fun ⟨x, hx⟩ => hb ⟨x, ?_⟩
    change π₂.symm (C.f₂ x) = b
    rw [hx]; simp
  · intro x
    rw [h2']
    refine ite_eq_left ⟨x, ?_⟩
    change _ = π₂ (π₂.symm (C.f₂ x))
    simp

/-- The product over all vertices splits over the two parts. -/
theorem CutOf.prod_eq {V : Type} [Fintype V] {K : SimpleGraph V} {s i j : ℕ} (c : CutOf K s i j)
    (w : V → ℝ≥0∞) (w₂ : Fin j → ℝ≥0∞) (r : ℝ≥0∞)
    (h : ∀ b, b ∉ Set.range c.f₂ → w₂ b = w (c.g₂ b)) (h' : ∀ x, w₂ (c.f₂ x) = r) :
    (∏ v, w v) * r ^ s = (∏ a, w (c.g₁ a)) * ∏ b, w₂ b := by
  classical
  let φ : Fin i ⊕ {b // b ∉ Set.range c.f₂} → V := Sum.elim c.g₁ fun b => c.g₂ b.1
  have hφ : Function.Bijective φ := by
    constructor
    · rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩) hab
      · exact congrArg Sum.inl (c.g₁.injective hab)
      · obtain ⟨x, -, rfl⟩ := c.meet _ _ hab
        exact (hb ⟨x, rfl⟩).elim
      · obtain ⟨x, -, rfl⟩ := c.meet _ _ hab.symm
        exact (ha ⟨x, rfl⟩).elim
      · exact congrArg Sum.inr (Subtype.ext (c.g₂.injective hab))
    · intro v
      rcases c.cover v with ⟨a, rfl⟩ | ⟨b, rfl⟩
      · exact ⟨.inl a, rfl⟩
      · by_cases hb : b ∈ Set.range c.f₂
        · obtain ⟨x, rfl⟩ := hb
          exact ⟨.inl (c.f₁ x), c.glue x⟩
        · exact ⟨.inr ⟨b, hb⟩, rfl⟩
  have h1 : ∏ v, w v = (∏ a, w (c.g₁ a)) * ∏ b : {b // b ∉ Set.range c.f₂}, w (c.g₂ b.1) := by
    rw [← Fintype.prod_equiv (Equiv.ofBijective φ hφ) (fun x => w (φ x)) w fun _ => rfl,
      Fintype.prod_sum_type]
    rfl
  have h2 : ∏ b, w₂ b = r ^ s * ∏ b : {b // b ∉ Set.range c.f₂}, w (c.g₂ b.1) := by
    let ψ : Fin s ⊕ {b // b ∉ Set.range c.f₂} → Fin j := Sum.elim c.f₂ fun b => b.1
    have hψ : Function.Bijective ψ := by
      constructor
      · rintro (a | ⟨a, ha⟩) (b | ⟨b, hb⟩) hab
        · exact congrArg Sum.inl (c.f₂.injective hab)
        · exact (hb ⟨a, hab⟩).elim
        · exact (ha ⟨b, hab.symm⟩).elim
        · exact congrArg Sum.inr (Subtype.ext hab)
      · intro b
        by_cases hb : b ∈ Set.range c.f₂
        · obtain ⟨x, rfl⟩ := hb
          exact ⟨.inl x, rfl⟩
        · exact ⟨.inr ⟨b, hb⟩, rfl⟩
    rw [← Fintype.prod_equiv (Equiv.ofBijective ψ hψ) (fun x => w₂ (ψ x)) w₂ fun _ => rfl,
      Fintype.prod_sum_type]
    congr 1
    · refine (Finset.prod_congr rfl fun x _ => h' x).trans (by simp)
    · exact Finset.prod_congr rfl fun b _ => h b.1 b.2
  rw [h1, h2]; ring

/-- Blocks with an ordered clique. -/
abbrev MB (κ : Type) (t s i : ℕ) : Type :=
  Σ c : CBlk κ t i, {f : Fin s → Fin i // ∀ x y, x ≠ y → c.1.out.G.Adj (f x) (f y)}

theorem colCut {r : ℝ≥0∞} {e : κ} (he : m e = 1) (h0 : r ≠ 0) (h1 : r ≤ 1) :
    Quadratic t fun k => (k : ℝ≥0∞) ^ 2 * colWeight m t r k := by
  classical
  obtain ⟨L, hL⟩ := linearCliques t
  have hrt : r ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top h1
  let C : ℝ≥0∞ := 2 ^ ((t + 1) * (t + 1)) * r⁻¹ ^ (t + 1) * (L * L)
  have hC : C ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp)
      (ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 h0))) ?_
    exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (ENNReal.natCast_ne_top _)
  refine quadratic_of (k₀ := 16 * (t + 2)) (C := C) hC fun k hk => ?_
  choose q hq E using fun c : CBlk κ t k => exists_enc e hk c
  replace E := fun c => (E c).some
  have hclique₁ : ∀ c x y, x ≠ y → (E c).c₁.1.out.G.Adj ((E c).cut.f₁ x) ((E c).cut.f₁ y) := by
    intro c x y hxy
    rw [← (E c).G₁, side_adj]
    exact .inr ⟨(E c).cut.f₁.injective.ne hxy, ⟨x, rfl⟩, y, rfl⟩
  have hclique₂ : ∀ c x y, x ≠ y → (E c).c₂.1.out.G.Adj ((E c).cut.f₂ x) ((E c).cut.f₂ y) := by
    intro c x y hxy
    rw [← (E c).G₂, side_adj]
    exact .inr ⟨(E c).cut.f₂.injective.ne hxy, ⟨x, rfl⟩, y, rfl⟩
  let T := Σ q : {q // q ∈ cutRange t k}, (MB κ t q.1.1 q.1.2 × MB κ t q.1.1 (k + q.1.1 - q.1.2)) ×
    (Fin q.1.1 → Fin q.1.1 → Bool)
  let F : CBlk κ t k → T := fun c => ⟨⟨q c, hq c⟩,
    (⟨(E c).c₁, (E c).cut.f₁, hclique₁ c⟩, ⟨(E c).c₂, (E c).cut.f₂, hclique₂ c⟩),
    fun x y => decide (c.1.out.G.Adj ((E c).cut.g₁ ((E c).cut.f₁ x)) ((E c).cut.g₁ ((E c).cut.f₁ y)))⟩
  have hF : Function.Injective F := by
    intro c c' hcc
    have key : ∀ (q' : Σ _ : ℕ, ℕ) (hq' : q' ∈ cutRange t k)
        (E' : Enc e c' q'.1 q'.2 (k + q'.1 - q'.2)) hc₁ hc₂, F c = ⟨⟨q', hq'⟩,
        (⟨E'.c₁, E'.cut.f₁, hc₁⟩, ⟨E'.c₂, E'.cut.f₂, hc₂⟩), fun x y => decide
          (c'.1.out.G.Adj (E'.cut.g₁ (E'.cut.f₁ x)) (E'.cut.g₁ (E'.cut.f₁ y)))⟩ → c = c' := by
      intro q' hq' E' hc₁ hc₂ h
      obtain ⟨h1, h2⟩ := Sigma.mk.inj h
      have h1 : q c = q' := congrArg Subtype.val h1
      subst h1
      have h2 := eq_of_heq h2
      have h3 := congrArg Prod.fst h2
      have h4 := congrArg Prod.snd h2
      have h5 := congrArg Prod.fst h3
      have h6 := congrArg Prod.snd h3
      obtain ⟨k1, k2⟩ := Sigma.mk.inj h5
      obtain ⟨k3, k4⟩ := Sigma.mk.inj h6
      have f1 : (E c).cut.f₁ = E'.cut.f₁ := by
        have : ∀ (d d' : CBlk κ t (q c).2) (f f') (_ : d = d'),
            HEq (f : {f : Fin (q c).1 → Fin (q c).2 // ∀ x y, x ≠ y → d.1.out.G.Adj (f x) (f y)})
              (f' : {f : Fin (q c).1 → Fin (q c).2 // ∀ x y, x ≠ y → d'.1.out.G.Adj (f x) (f y)}) →
            f.1 = f'.1 := by
          rintro d _ f f' rfl h
          rw [eq_of_heq h]
        exact DFunLike.coe_injective (this _ _ _ _ k1 k2)
      have f2 : (E c).cut.f₂ = E'.cut.f₂ := by
        have : ∀ (d d' : CBlk κ t (k + (q c).1 - (q c).2)) (f f') (_ : d = d'),
            HEq (f : {f : Fin (q c).1 → Fin (k + (q c).1 - (q c).2) //
                ∀ x y, x ≠ y → d.1.out.G.Adj (f x) (f y)})
              (f' : {f : Fin (q c).1 → Fin (k + (q c).1 - (q c).2) //
                ∀ x y, x ≠ y → d'.1.out.G.Adj (f x) (f y)}) → f.1 = f'.1 := by
          rintro d _ f f' rfl h
          rw [eq_of_heq h]
        exact DFunLike.coe_injective (this _ _ _ _ k3 k4)
      obtain ⟨e, he1, he2⟩ := (E c).cut.reconstruct E'.cut f1 f2
        (by rw [(E c).G₁, E'.G₁, k1]) (by rw [(E c).G₂, E'.G₂, k3])
        (fun x y => decide_eq_decide.1 (congrFun (congrFun h4 x) y))
      have hcol : ∀ v, c.1.out.col v = c'.1.out.col (e v) := by
        intro v
        rcases (E c).cut.cover v with ⟨a, rfl⟩ | ⟨b, rfl⟩
        · rw [he1, ← (E c).col₁, ← E'.col₁, k1]
        · by_cases hb : b ∈ Set.range (E c).cut.f₂
          · obtain ⟨x, rfl⟩ := hb
            rw [← (E c).cut.glue, he1, ← (E c).col₁, ← E'.col₁, k1]
          · rw [he2, ← (E c).col₂ _ hb, ← E'.col₂ _ (by rwa [← f2]), k3]
      apply Subtype.ext
      rw [← Quotient.out_eq c.1, ← Quotient.out_eq c'.1]
      exact Quotient.sound ⟨⟨e.toEquiv, fun _ _ => e.map_adj_iff.symm, fun _ x => x.elim0, hcol⟩⟩
    exact key (q c') (hq c') (E c') _ _ hcc
  have hwt : ∀ c, c.wt m r * r ^ (q c).1 = (E c).c₁.wt m r * (E c).c₂.wt m r := by
    intro c
    have h2 := (E c).cut.prod_eq (fun v => r ^ m (c.1.out.col v))
      (fun b => r ^ m ((E c).c₂.1.out.col b)) r (fun b hb => by rw [(E c).col₂ b hb])
      (fun x => by rw [(E c).col₂', he, pow_one])
    have h3 : ∀ {n : ℕ} (d : CBlk κ t n), d.wt m r = ∏ v, r ^ m (d.1.out.col v) := by
      intro n d
      conv_lhs => rw [CBlk.wt, ← Quotient.out_eq d.1]
      rfl
    rw [h3 c, h2, h3, h3]
    congr 1
    exact Finset.prod_congr rfl fun a _ => by rw [(E c).col₁]
  have hMB : ∀ s i, 1 ≤ s → ∑' x : MB κ t s i, x.1.wt m r ≤ L * (i * colWeight m t r i) := by
    intro s i hs
    rw [ENNReal.tsum_sigma' (fun x : MB κ t s i => x.1.wt m r), colWeight, ← ENNReal.tsum_mul_left,
      ← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun c => ?_
    rw [tsum_fintype]
    refine (Finset.sum_const (c.wt m r)).le.trans ?_
    rw [nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, ← mul_assoc]
    gcongr
    have := hL (Fin i) c.1.out.G c.out_spec.2 s hs
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  calc colWeight m t r k
      ≤ ∑' c, (fun z : T => r⁻¹ ^ (t + 1) * (z.2.1.1.1.wt m r * z.2.1.2.1.wt m r)) (F c) := by
        refine ENNReal.tsum_le_tsum fun c => ?_
        change c.wt m r ≤ r⁻¹ ^ (t + 1) * ((E c).c₁.wt m r * (E c).c₂.wt m r)
        rw [← hwt]
        have hs : (q c).1 ≤ t + 1 := (Finset.mem_Icc.1 (Finset.mem_sigma.1 (hq c)).1).2
        calc c.wt m r = r⁻¹ ^ (q c).1 * (c.wt m r * r ^ (q c).1) := by
              rw [mul_comm (c.wt m r), ← mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel h0 hrt,
                one_pow, one_mul]
          _ ≤ _ := by
              gcongr
              exact ENNReal.one_le_inv.2 h1
    _ ≤ ∑' z : T, r⁻¹ ^ (t + 1) * (z.2.1.1.1.wt m r * z.2.1.2.1.wt m r) :=
        ENNReal.tsum_comp_le_tsum_of_injective hF fun z : T =>
          r⁻¹ ^ (t + 1) * (z.2.1.1.1.wt m r * z.2.1.2.1.wt m r)
    _ = ∑ q ∈ cutRange t k, (2 : ℝ≥0∞) ^ (q.1 * q.1) * r⁻¹ ^ (t + 1) *
          ((∑' x : MB κ t q.1 q.2, x.1.wt m r) * ∑' x : MB κ t q.1 (k + q.1 - q.2), x.1.wt m r) := by
        rw [ENNReal.tsum_sigma' (fun z : T =>
          r⁻¹ ^ (t + 1) * (z.2.1.1.1.wt m r * z.2.1.2.1.wt m r)),
          ← Finset.tsum_subtype (cutRange t k) (fun q => (2 : ℝ≥0∞) ^ (q.1 * q.1) *
            r⁻¹ ^ (t + 1) * ((∑' x : MB κ t q.1 q.2, x.1.wt m r) *
              ∑' x : MB κ t q.1 (k + q.1 - q.2), x.1.wt m r))]
        refine tsum_congr fun q => ?_
        rw [ENNReal.tsum_prod', ENNReal.tsum_prod', ← ENNReal.tsum_mul_right,
          ← ENNReal.tsum_mul_left]
        refine tsum_congr fun m₁ => ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun m₂ => ?_
        rw [tsum_fintype]
        refine (Finset.sum_const (r⁻¹ ^ (t + 1) * (m₁.1.wt m r * m₂.1.wt m r))).trans ?_
        rw [nsmul_eq_mul, Finset.card_univ]
        simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
        rw [← pow_mul]
        push_cast
        ring
    _ ≤ ∑ q ∈ cutRange t k, C * ((q.2 * colWeight m t r q.2) *
          ((k + q.1 - q.2 : ℕ) * colWeight m t r (k + q.1 - q.2))) := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨hs2, hs⟩ := Finset.mem_Icc.1 (Finset.mem_sigma.1 hq).1
        have h2 : (2 : ℝ≥0∞) ^ (q.1 * q.1) ≤ 2 ^ ((t + 1) * (t + 1)) :=
          pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hs hs)
        calc _ ≤ 2 ^ ((t + 1) * (t + 1)) * r⁻¹ ^ (t + 1) *
              ((L * (q.2 * colWeight m t r q.2)) *
                (L * ((k + q.1 - q.2 : ℕ) * colWeight m t r (k + q.1 - q.2)))) := by
              gcongr
              · exact hMB _ _ (by omega)
              · exact hMB _ _ (by omega)
          _ = _ := by simp only [C]; ring
    _ = _ := by rw [Finset.mul_sum]

/-- Decorated blocks are blocks coloured by rooted connected graphs. (For `k = 0` the type `Blk`
has an empty piece, which is not a block and never matters.) -/
theorem blkWeight_eq (r : ℝ≥0∞) {k : ℕ} (hk : k ≠ 0) :
    blkWeight (widthClass t) r k = colWeight (Col.size (𝒢 := widthClass t)) t r k := by
  have : Nonempty (Fin k) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  refine (Equiv.subtypeEquivRight fun c => ?_ : Blk (widthClass t) k ≃ CBlk _ t k).tsum_eq
    (fun c : CBlk _ t k => c.wt Col.size r)
  exact ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, h.block, h.mem⟩,
    fun ⟨p, hp, h1, h2⟩ => ⟨p, hp, real_of_block h1 h2⟩⟩

theorem blkCut {r : ℝ≥0∞} (ht : 1 ≤ t) (h0 : r ≠ 0) (h1 : r ≤ 1) :
    CutUnlabelled t (widthClass t) r := by
  have h : (fun k : ℕ => (k : ℝ≥0∞) ^ 2 * blkWeight (widthClass t) r k) =
      fun k : ℕ => (k : ℝ≥0∞) ^ 2 * colWeight (Col.size (𝒢 := widthClass t)) t r k := by
    funext k
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · rw [blkWeight_eq r hk]
  unfold CutUnlabelled
  rw [h]
  exact colCut (Col.size_single (stars ht).single) h0 h1

end BTW

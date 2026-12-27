import BoundedTreewidth.Beyond
import BoundedTreewidth.LabCut

/-!
# The numbered steps of the paper

The lemmas and the proposition of `paper.tex` that Lean checks, in the form in which the paper
states them. The proofs combine results of the other files. Lemma 3(a) and 3(c) are `expCount` and
`balancedBag`.

Here `widthClass t` is the class of graphs of tree-width at most `t`, `Col` its rooted connected
graphs up to isomorphism (the colours), `crit` the radius of convergence `r` of their generating
function `Rgf`, and `Blk k` the decorated blocks of order `k` up to isomorphism.
-/

namespace BTW

open scoped ENNReal

variable {t : ℕ}

/-- [Lemma 3(b)] A graph of tree-width at most `t` with `k` vertices has at most `L * k` ordered
nonempty cliques. -/
theorem orderedCliques (t : ℕ) : ∃ L : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    WidthLE G t → Nat.card {l : List V // l ≠ [] ∧ l.Pairwise G.Adj} ≤ L * Fintype.card V := by
  classical
  obtain ⟨L, hL⟩ := linearCliques t
  refine ⟨(t + 1) * L, fun V _ G hG => ?_⟩
  have hget : ∀ l : List V, l.Pairwise G.Adj → ∀ i j, i ≠ j → G.Adj (l.get i) (l.get j) :=
    fun l hl i j hij => (lt_or_gt_of_ne hij).elim (fun h => List.pairwise_iff_get.1 hl i j h)
      fun h => (List.pairwise_iff_get.1 hl j i h).symm
  have hsize : ∀ l : List V, l.Pairwise G.Adj → l.length ≤ t + 1 := by
    intro l hl
    rcases Nat.eq_zero_or_pos l.length with h0 | h0
    · omega
    have : Nonempty (Fin l.length) := ⟨⟨0, h0⟩⟩
    obtain ⟨H, k, hle, hk, -⟩ := hG.exists_elim (l.get ⟨0, h0⟩)
    obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun i => k (l.get i)
    have hb : ∀ i, l.get i ∈ Elim.bag H k (l.get i₀) := fun i => by
      refine Elim.mem_bag.2 ?_
      by_cases h : i = i₀
      · exact .inl (by rw [h])
      · have hadj := hget l hl i₀ i (Ne.symm h)
        exact .inr ⟨hle hadj, lt_of_le_of_ne (hi₀ i) fun he => G.ne_of_adj hadj (hk.inj he)⟩
    have h1 : Function.Injective fun i => (⟨l.get i, hb i⟩ : Elim.bag H k (l.get i₀)) :=
      fun i j hij => by
        by_contra h
        exact G.ne_of_adj (hget l hl i j h) (congrArg Subtype.val hij)
    have := Fintype.card_le_of_injective _ h1
    rw [Fintype.card_fin, Fintype.card_coe] at this
    exact this.trans (hk.card_bag _)
  let F : (Σ s : Fin (t + 1), {f : Fin (s + 1) → V // ∀ i j, i ≠ j → G.Adj (f i) (f j)}) →
      {l : List V // l ≠ [] ∧ l.Pairwise G.Adj} := fun x =>
    ⟨List.ofFn x.2.1, by simp, List.pairwise_ofFn.2 fun i j h => x.2.2 i j h.ne⟩
  have hF : Function.Surjective F := by
    rintro ⟨l, h0, hl⟩
    have h1 : 0 < l.length := List.length_pos_iff.2 h0
    have h2 := hsize l hl
    have h3 : l.length - 1 + 1 = l.length := by omega
    refine ⟨⟨⟨l.length - 1, by omega⟩, fun i => l.get (i.cast h3), fun i j hij =>
      hget l hl _ _ fun h => hij (Fin.cast_injective h3 h)⟩, Subtype.ext ?_⟩
    refine List.ext_get (by simp [F, h3]) fun n h4 h5 => ?_
    simp only [F, List.get_eq_getElem, List.getElem_ofFn, Fin.val_cast]
  refine (Nat.card_le_card_of_surjective F hF).trans ?_
  rw [Nat.card_sigma]
  calc ∑ s : Fin (t + 1), Nat.card {f : Fin (s + 1) → V // ∀ i j, i ≠ j → G.Adj (f i) (f j)}
      ≤ ∑ _s : Fin (t + 1), L * Fintype.card V :=
        Finset.sum_le_sum fun s _ => hL V G hG _ (Nat.succ_pos _)
    _ = _ := by simp [mul_assoc]

/-- Remove the factor `k ^ 2` from a finite sum. -/
theorem drop_sq {b : ℕ → ℝ≥0∞} {z : ℝ≥0∞} (h0 : b 0 ≠ ⊤)
    (h : ∑' k : ℕ, (k : ℝ≥0∞) ^ 2 * b k * z ^ k ≠ ⊤) : ∑' k, b k * z ^ k ≠ ⊤ := by
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨h0, h⟩) ?_
  rw [← tsum_ite_eq 0 fun _ : ℕ => b 0, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun k => ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · refine le_trans (mul_le_mul' (le_mul_of_one_le_left zero_le ?_) le_rfl) le_add_self
    exact_mod_cast Nat.one_le_pow _ _ hk

/-- [Lemma 4(i)] Here `bLab t τ k = β_k τ ^ k / k!`, where `β_k` is the number of blocks of
tree-width at most `t` on `Fin k`. -/
theorem cutLabelled {τ : ℝ≥0∞} (h0 : 0 < τ) (hτ : τ < ⊤)
    (h : ∑' k : ℕ, (k : ℝ≥0∞) ^ 2 * bLab t τ k ≠ ⊤) :
    ∃ z : ℝ≥0∞, 1 < z ∧ ∑' k, bLab t τ k * z ^ k ≠ ⊤ := by
  obtain ⟨z, hz, hs⟩ := bootstrap t _ h (labCut h0.ne' hτ.ne)
  exact ⟨z, hz, drop_sq (by simp [bLab]) hs⟩

/-- [Lemma 4(ii)] The colours come from any set `κ`, the size of a colour is `m`, and some colour
`e` has size one. `colWeight m t r k` is the sum of `r ^ m(H)` over the blocks `H` of tree-width at
most `t` and order `k` with a colour on each vertex. For decorated blocks, `κ` is the set of rooted
connected graphs of the class (`blkWeight_eq`). -/
theorem cutDecorated {κ : Type} {m : κ → ℕ} {e : κ} (he : m e = 1) {r : ℝ≥0∞} (h0 : 0 < r)
    (h1 : r < 1) (h : ∑' k : ℕ, (k : ℝ≥0∞) ^ 2 * colWeight m t r k ≠ ⊤) :
    ∃ z : ℝ≥0∞, 1 < z ∧ ∑' k, colWeight m t r k * z ^ k ≠ ⊤ := by
  obtain ⟨z, hz, hs⟩ := bootstrap t _ h (colCut he h0.ne' h1.le)
  refine ⟨z, hz, drop_sq ?_ hs⟩
  have : IsEmpty (CBlk κ t 0) := ⟨fun c => by
    have := c.out_spec.1.1
    exact (exists_pair_ne (Fin 0)).elim fun a => a.elim0⟩
  simp [colWeight]

/-- [Lemma 5(a)] `R(r)` is finite, and the decorated blocks with an ordered pair of distinct
vertices weigh at most `R(r)`. -/
theorem pairsCritical (ht : 1 ≤ t) :
    Rgf (widthClass t) (crit (widthClass t)) ≠ ⊤ ∧
    ∑' d : Pairs (widthClass t), d.1.2.1.wt (crit (widthClass t)) ≤
      Rgf (widthClass t) (crit (widthClass t)) :=
  have hR := (blocksBeyond ht).2.2.1
  ⟨hR, pairMoment _ _ hR⟩

/-- [Lemma 5(b)] Second moment of the number of orbits, at the radius of convergence. -/
theorem orbitsCritical (ht : 1 ≤ t) :
    ∑' k, ∑' c : Blk (widthClass t) k,
        ((c.orbits * (c.orbits - 1) : ℕ) : ℝ≥0∞) * c.1.wt (crit (widthClass t)) ≤
      Rgf (widthClass t) (crit (widthClass t)) :=
  orbitMoment _ _ (blocksBeyond ht).2.2.1

/-- [Proposition 6] -/
theorem fewOrbitsCritical (ht : 1 ≤ t) : FewOrbits (widthClass t) (crit (widthClass t)) := by
  obtain ⟨h0, h1, hR, -⟩ := blocksBeyond ht
  exact fewOrbits h0 h1 hR (total_ne_top (stars ht) h0 hR)

/-- [Lemma 7] -/
theorem piecesCritical (ht : 1 ≤ t) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ N q : ℕ, 1 ≤ N → q ≤ b →
      ∑' c : {c : PCl (widthClass t) N q // c.Real}, c.1.wt (crit (widthClass t)) ≤
        C * ENNReal.ofReal (Real.exp (ε * N)) := by
  obtain ⟨h0, h1, hR, -⟩ := blocksBeyond ht
  exact pieces_weight _ h0 h1.le hR (total_ne_top (stars ht) h0 hR) b hε

/-- [Lemma 8] `p` is the graph `Q` with its colours and its edges to the named vertices, and
`Sel p` is the set of classes of unions of components of `Q`. -/
theorem selectComponents (t : ℕ) {a : ℝ} (ha : 0 < a) (q : ℕ) :
    ∃ α L : ℝ, α < 1 ∧ ∀ N n w : ℕ, 1 ≤ N → n ≤ N → w ≤ q →
      ∀ p : Piece (Col (widthClass t)) (Fin n) (Fin w), WidthLE p.G t →
        ∑' c : {c // Sel p c}, c.1.2.wt (ENNReal.ofReal (Real.exp (-a))) ≤
          ENNReal.ofReal (Real.exp (L * (N : ℝ) ^ α)) := by
  have hρ : ENNReal.ofReal (Real.exp (-a)) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (by rw [Real.exp_lt_one_iff]; linarith)
  obtain ⟨α, L, h0, h1, h2, h3⟩ := selection' (expCount t) hρ q
  refine ⟨α, L, h1, fun N n w _ hn hw p hp => (h3 w hw n p hp).trans ?_⟩
  gcongr

section split

variable {V : Type} [Finite V] {K : SimpleGraph V} {σ : K ≃g K} {U : Set V} {l : ℕ}

/-- [Lemma 9] A split of `U` with donor `P don`, receiver `P rcv` and separator `S`, with the sets
`F, Y, X, D, E` of the paper. The three bounds are those of (A.1) with `b = 8 * c + 8`. If there is
only one part, the receiver is empty. -/
theorem splitLemma (sp : Split K σ U l) {c : ℕ} (hS : sp.S.ncard ≤ c)
    (hT : ∀ i, (nbr K (sp.P i) ∩ nbr K U).ncard ≤ c + (8 * c + 8) / 8)
    (hσ : ∀ i, (sp.P i ∩ σ '' nbr K U).ncard ≤ (8 * c + 8) / 8) :
    (nbr K sp.Y ⊆ sp.F ∪ sp.D ∧
      ∀ i, nbr K (sp.child i) ⊆ sp.F ∪ sp.D ∧ (nbr K (sp.child i)).ncard ≤ 8 * c + 8) ∧
    (sp.X ⊆ sp.P sp.don \ sp.E ∧
      ∀ x ∈ sp.X, ∀ w ∈ sp.P sp.don \ sp.E, K.Adj x w → w ∈ sp.X) ∧
    ((∀ w ∈ sp.E ∪ sp.F, (∃ x ∈ sp.X, K.Adj x w) → σ w ∈ sp.F ∪ sp.D) ∧
      ∀ z ∈ sp.F ∪ sp.D, (∃ y ∈ sp.Y, K.Adj y z) → σ.symm z ∈ sp.E ∪ sp.F) := by
  have hXE : ∀ x ∈ sp.X, x ∉ sp.E ∧ x ∉ sp.F := fun x hx =>
    ⟨fun h => sp.part_not_F hx.2 h.2, sp.part_not_F hx.1⟩
  refine ⟨⟨?_, fun i => ⟨fun w hw => sp.child_nbr hw, ?_⟩⟩,
    ⟨fun x hx => ⟨hx.1, (hXE x hx).1⟩, fun x hx w hw h => sp.X_closed hx h hw.1 hw.2⟩, ?_, ?_⟩
  · rintro w ⟨hw, y, hy, h⟩
    exact (sp.Y_nbr hy h).resolve_left hw
  · have h1 : nbr K (sp.P i) ⊆ (nbr K (sp.P i) ∩ nbr K U) ∪ sp.S := by
      rintro w ⟨hw, u, hu, h⟩
      rcases (sp.part_nbr hu h).resolve_left hw with h' | h'
      · exact .inl ⟨⟨hw, u, hu, h⟩, h'⟩
      · exact .inr h'
    have h2 : sp.D ⊆ (sp.P sp.rcv ∩ σ '' nbr K U) ∪ σ '' sp.S := by
      rintro v ⟨hv, h | h⟩
      · exact .inl ⟨hv, _, h, by simp⟩
      · exact .inr ⟨_, h, by simp⟩
    have h3 := (Set.ncard_le_ncard h1 (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have h4 := (Set.ncard_le_ncard h2 (Set.toFinite _)).trans (Set.ncard_union_le _ _)
    have h5 : (σ '' sp.S).ncard ≤ sp.S.ncard := Set.ncard_image_le (Set.toFinite _)
    have h6 := (Set.ncard_le_ncard (sp.child_nbr_sub i) (Set.toFinite _)).trans
      (Set.ncard_union_le _ _)
    have h7 := hT i
    have h8 := hσ sp.rcv
    omega
  · rintro w hw ⟨x, hx, h⟩
    rcases sp.X_nbr hx h with h' | h'
    · exact (hw.elim (hXE w h').1 (hXE w h').2).elim
    · exact h'.2
  · rintro z hz ⟨y, hy, h⟩
    have hx : σ.symm y ∈ sp.X := sp.mem_X_iff.2 (by simpa using hy)
    rcases sp.X_nbr hx (σ.symm.map_adj_iff.2 h) with h' | h'
    · have hzY : z ∈ sp.Y := by simpa using sp.mem_X_iff.1 h'
      exact (hz.elim (sp.F_disj_Y hzY) (sp.D_disj_Y hzY)).elim
    · exact h'.1

end split

/-- [Lemma 10] Two pieces with the same description are isomorphic, and the weight of a piece is the
product `Desc.prod` of the weights in its description. The colours and their weights `w` are
arbitrary here. In the paper the weight of a colour `c` is `r ^ |c|`. -/
theorem decodeLemma {C : Type} {q : ℕ} {δ : Desc C q} {V : Type} {K : SimpleGraph V} {col : V → C}
    {σ : K ≃g K} (hσ : ∀ v, col (σ v) = col v) {U : Set V} {s : Fin q → V}
    (h : Describes K col σ δ U s) :
    (∀ {V' : Type} {K' : SimpleGraph V'} {col' : V' → C} {σ' : K' ≃g K'},
      (∀ v, col' (σ' v) = col' v) → ∀ {U' : Set V'} {s' : Fin q → V'},
        Describes K' col' σ' δ U' s' →
          Nonempty (Piece.Iso (pieceOn K col U s) (pieceOn K' col' U' s'))) ∧
    ∀ [Fintype V] [Fintype U] (w : C → ℝ≥0∞), (pieceOn K col U s).prod w = δ.prod w :=
  ⟨fun hσ' _ _ h' => decode_unique hσ hσ' h h', fun w => h.prod_eq hσ w inferInstance⟩

/-- [Lemma 11] `Rec K σ t K₀ U y` says that the recursive splitting of `U` along `σ`, in which only
sets with more than `K₀` vertices are split again and smaller ones at most once more, copies `y`
vertices in total. So `y` is the sum of `|Y|` over all splittings. -/
theorem manyCopied (t : ℕ) : ∃ lam : ℝ, 0 < lam ∧ ∃ K₁ : ℕ, ∀ K₀ ≥ K₁, ∃ δ : ℝ, 0 < δ ∧
    ∀ (V : Type) [Fintype V] (p : Piece (Col (widthClass t)) V (Fin 0)),
      WidthLE p.G t → IsBlock p.G → (p.orbits : ℝ) ≤ δ * Fintype.card V →
        ∃ (σ : p.G ≃g p.G) (y : ℕ), (∀ v, p.col (σ v) = p.col v) ∧ Rec p.G σ t K₀ Set.univ y ∧
          lam * Fintype.card V ≤ y := by
  have hL : (0 : ℝ) < cL := by
    have : 0 < cL := by unfold cL; positivity
    exact_mod_cast this
  refine ⟨(cL : ℝ)⁻¹, inv_pos.2 hL, 32 * cN t + 1, fun K₀ hK => ?_⟩
  have hD : (0 : ℝ) < ((128 * (t + 1) * K₀ : ℕ) : ℝ) := by
    have : 0 < 128 * (t + 1) * K₀ := Nat.mul_pos (by omega) (by omega)
    exact_mod_cast this
  refine ⟨_, inv_pos.2 hD, fun V _ p hw _ ho => ?_⟩
  rw [inv_mul_eq_div, le_div_iff₀ hD] at ho
  have ho' : 128 * (t + 1) * K₀ * p.orbits ≤ Fintype.card V := by
    rw [mul_comm]
    exact_mod_cast ho
  obtain ⟨σ, y, h1, h2, h3⟩ := exists_many (by omega) p rfl hw ho'
  refine ⟨σ, y, h1, h2, ?_⟩
  rw [inv_mul_eq_div, div_le_iff₀ hL, mul_comm]
  exact_mod_cast h3

end BTW

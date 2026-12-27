import BoundedTreewidth.Recover

/-!
# The weight of pieces with colours of bounded size
-/

namespace BTW

open scoped ENNReal

variable {𝒢 : GClass}

theorem exists_adj {V : Type} {K : SimpleGraph V} [Nontrivial V] (h : K.Connected) (v : V) :
    ∃ w, K.Adj v w := by
  obtain ⟨v', hv'⟩ := exists_ne v
  obtain ⟨p⟩ := h.preconnected v v'
  cases p with
  | nil => exact (hv' rfl).elim
  | cons h _ => exact ⟨_, h⟩

theorem IsBlock.avoid {V : Type} {K : SimpleGraph V} (h : IsBlock K) {w x y : V}
    (hx : x ≠ w) (hy : y ≠ w) : Avoid K w x y := by
  obtain ⟨p⟩ := h.2.2 w ⟨x, hx⟩ ⟨y, hy⟩
  have : ∀ (a b : ({w}ᶜ : Set V)) (_ : (K.induce {w}ᶜ).Walk a b), Avoid K w a.1 b.1 := by
    intro a b p
    induction p with
    | nil => exact .refl
    | cons h _ ih =>
      rename_i u v _ _
      exact Relation.ReflTransGen.head ⟨h, Set.mem_compl_singleton_iff.1 u.2,
        Set.mem_compl_singleton_iff.1 v.2⟩ ih
  exact this _ _ p

namespace Piece

variable {U τ : Type}

/-- The marks: all terminals and two further vertices. -/
def marks (m : Bool → U ⊕ τ) : τ ⊕ Bool → U ⊕ τ := Sum.elim Sum.inr m

theorem Real.nontrivial {C : Type} {p : Piece C U τ} (h : p.Real 𝒢) [Nonempty U] :
    Nontrivial (U ⊕ τ) := by
  obtain ⟨V, _, K, f, -, ⟨hn, hc, -⟩, -, -, hN⟩ := h
  obtain ⟨u⟩ := ‹Nonempty U›
  obtain ⟨w, hw⟩ := exists_adj hc (f (.inl u))
  obtain ⟨x, rfl⟩ := hN u w hw
  exact ⟨.inl u, x, fun h => K.ne_of_adj hw (by rw [h])⟩

/-- A block has no cut vertex, so no vertex of a piece is separated from all marks. -/
theorem Real.isCore {C : Type} {p : Piece C U τ} (h : p.Real 𝒢) {m : Bool → U ⊕ τ}
    (hm : m true ≠ m false) (a : U ⊕ τ) : IsCore p.graph (marks m) a := by
  intro w hw
  obtain ⟨V, _, K, f, -, hK, hG, hatt, hN⟩ := h
  obtain ⟨b, hb⟩ : ∃ b, m b ≠ w := by
    by_contra hcon
    push Not at hcon
    exact hm ((hcon true).trans (hcon false).symm)
  have hpath : Avoid K (f w) (f a) (f (m b)) := hK.avoid (f.injective.ne hw.symm)
    (f.injective.ne hb)
  have key : ∀ x, Avoid K (f w) x (f (m b)) → ∀ v, f v = x → v ≠ w →
      ∃ i, marks m i ≠ w ∧ Avoid p.graph w v (marks m i) := by
    intro x hx
    induction hx using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro v hv _
      have := f.injective hv
      subst this
      exact ⟨.inr b, hb, .refl⟩
    | head hstep _ ih =>
      rename_i x y _
      intro v hv hvw
      rcases v with u | t
      · obtain ⟨hadj, -, hyw⟩ := hstep
        subst hv
        obtain ⟨v', rfl⟩ := hN u _ hadj
        have hv'w : v' ≠ w := fun h => hyw (by rw [h])
        obtain ⟨i, h1, h2⟩ := ih v' rfl hv'w
        refine ⟨i, h1, Relation.ReflTransGen.head ⟨?_, hvw, hv'w⟩ h2⟩
        rcases v' with u' | t'
        · exact (hG _ _).2 hadj
        · exact (hatt _ _).2 hadj
      · exact ⟨.inl t, hvw, .refl⟩
  exact key _ hpath a rfl hw.symm

/-- Sizes (minus one) of the graphs attached to a piece: colours on the interior, nothing on the
terminals. -/
noncomputable def sz (p : Piece (Col 𝒢) U τ) : U ⊕ τ → ℕ
  | .inl u => (p.col u).out.n
  | .inr _ => 0

noncomputable def cg (p : Piece (Col 𝒢) U τ) : ∀ a, SimpleGraph (Fin (p.sz a + 1))
  | .inl u => (p.col u).out.G
  | .inr _ => ⊥

theorem cg_connected (p : Piece (Col 𝒢) U τ) (a : U ⊕ τ) : (p.cg a).Connected := by
  rcases a with u | x
  · exact (p.col u).out.conn
  · change (⊥ : SimpleGraph (Fin 1)).Connected
    exact ⟨fun a b => by rw [Subsingleton.elim a b]⟩

/-- The decorated graph of a piece. -/
noncomputable def big (p : Piece (Col 𝒢) U τ) : SimpleGraph (Σ a, Fin (p.sz a + 1)) :=
  attach p.graph p.sz p.cg

theorem Real.graph_mem {C : Type} [Finite U] [Finite τ] {p : Piece C U τ} (h : p.Real 𝒢) :
    𝒢.mem p.graph := by
  obtain ⟨V, _, K, f, hK, -, hG, hatt, -⟩ := h
  refine 𝒢.of_embed f ?_ hK
  rintro (u | x) (v | y) hab
  · exact (hG _ _).1 hab
  · exact (hatt _ _).1 hab
  · exact ((hatt _ _).1 hab).symm
  · exact hab.elim

theorem Real.big_mem [Finite U] [Finite τ] {p : Piece (Col 𝒢) U τ} (h : p.Real 𝒢) :
    𝒢.mem p.big := by
  refine 𝒢.attach_mem _ _ _ h.graph_mem fun a => ?_
  rcases a with u | x
  · exact (p.col u).out.mem
  · refine 𝒢.of_embed ⟨fun _ => .inr x, fun a b _ => Subsingleton.elim (α := Fin 1) a b⟩ ?_
      h.graph_mem
    intro a b hab
    exact hab.elim

end Piece

/-- Marked graphs: an isomorphism class of the class and `k` marked vertices in its chosen
representative. -/
abbrev Marked (𝒢 : GClass) (ι : Type) : Type := Σ x : (Σ n, GCl 𝒢 n), (ι → Fin x.1)

/-- `y` is a marked copy of the decorated graph of `p`. -/
def Codes {N q : ℕ} (p : Piece (Col 𝒢) (Fin N) (Fin q)) (y : Marked 𝒢 (Fin q ⊕ Bool)) : Prop :=
  ∃ m : Bool → Fin N ⊕ Fin q, m true ≠ m false ∧
    ∃ Φ : p.big ≃g (Quotient.out y.1.2).1, ∀ i, Φ (rt p.sz (Piece.marks m i)) = y.2 i

theorem exists_code {N q : ℕ} [NeZero N] {p : Piece (Col 𝒢) (Fin N) (Fin q)} (h : p.Real 𝒢) :
    ∃ y, Codes p y ∧ y.1.1 = q + ∑ u, (p.col u).size := by
  classical
  obtain ⟨a, b, hab⟩ := h.nontrivial
  let H := p.big
  let n := Fintype.card (Σ a, Fin (p.sz a + 1))
  let e : (Σ a, Fin (p.sz a + 1)) ≃ Fin n := Fintype.equivFin _
  let G' : SimpleGraph (Fin n) := H.comap e.symm
  have hG' : 𝒢.mem G' := 𝒢.of_embed e.symm.toEmbedding (fun _ _ h => h) h.big_mem
  let g : {G : SimpleGraph (Fin n) // 𝒢.mem G} := ⟨G', hG'⟩
  let cl : GCl 𝒢 n := Quotient.mk _ g
  obtain ⟨ψ⟩ : Nonempty (G' ≃g (Quotient.out cl).1) :=
    ⟨(Quotient.exact (Quotient.out_eq cl)).some.symm⟩
  let Φ : p.big ≃g (Quotient.out cl).1 := (SimpleGraph.Iso.comap e.symm H).symm.trans ψ
  let m : Bool → Fin N ⊕ Fin q := fun t => if t then a else b
  refine ⟨⟨⟨n, cl⟩, fun i => Φ (rt p.sz (Piece.marks m i))⟩, ⟨m, by simpa [m] using hab, Φ,
    fun _ => rfl⟩, ?_⟩
  change n = _
  simp only [n, Fintype.card_sigma, Fintype.card_fin, Fintype.sum_sum_type]
  rw [add_comm]
  congr 1
  · simp [Piece.sz]
  · exact Finset.sum_congr rfl fun u _ => Col.size_out _

theorem code_unique {N q : ℕ} [NeZero N] {p p' : Piece (Col 𝒢) (Fin N) (Fin q)}
    (h : p.Real 𝒢) (h' : p'.Real 𝒢) {y : Marked 𝒢 (Fin q ⊕ Bool)} (hy : Codes p y)
    (hy' : Codes p' y) : Nonempty (Piece.Iso p p') := by
  obtain ⟨m, hm, Φ, hΦ⟩ := hy
  obtain ⟨m', hm', Φ', hΦ'⟩ := hy'
  obtain ⟨e, he, hmk, hcol⟩ := recover (J := p.graph) (J' := p'.graph) (c := p.cg) (c' := p'.cg)
    (mk := Piece.marks m) (mk' := Piece.marks m')
    p.cg_connected (h.isCore hm) (h'.isCore hm') h.nontrivial h'.nontrivial
    (Φ.trans Φ'.symm) (fun i => by
      change Φ'.symm (Φ _) = _
      rw [hΦ, ← hΦ']; simp)
  have hr : ∀ x, e (.inr x) = .inr x := fun x => hmk (.inl x)
  have hl : ∀ u, ∃ v, e (.inl u) = .inl v := by
    intro u
    rcases hv : e (.inl u) with v | x
    · exact ⟨v, rfl⟩
    · rw [← hr x] at hv
      exact (Sum.inl_ne_inr (e.injective hv)).elim
  choose g hg using hl
  have hgi : Function.Injective g := fun u v huv => by
    have : e (.inl u) = e (.inl v) := by rw [hg, hg, huv]
    exact Sum.inl_injective (e.injective this)
  have key : ∀ u v b, b = Sum.inl v → (∃ φ : p.cg (.inl u) ≃g p'.cg b, φ 0 = 0) →
      p.col u = p'.col v := by
    rintro u v _ rfl ⟨φ, hφ⟩
    exact Quotient.out_equiv_out.1 ⟨φ, hφ⟩
  refine ⟨⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 hgi), ?_, ?_, ?_⟩⟩
  · intro u v
    have := he (.inl u) (.inl v)
    rw [hg, hg] at this
    exact this
  · intro u x
    have := he (.inl u) (.inr x)
    rw [hg, hr] at this
    exact this
  · intro u
    exact key u (g u) _ (hg u) (hcol _)

/-- Classes of pieces of blocks in which every colour has at most `L` vertices. -/
def PCl.Small {N q : ℕ} (L : ℕ) (c : PCl 𝒢 N q) : Prop :=
  ∃ p : Piece (Col 𝒢) (Fin N) (Fin q), (Quotient.mk _ p : PCl 𝒢 N q) = c ∧ p.Real 𝒢 ∧
    ∀ u, (p.col u).size ≤ L

/-- The sum of `r ^ n` over the isomorphism classes of all graphs of the class. -/
noncomputable def GClass.total (𝒢 : GClass) (r : ℝ≥0∞) : ℝ≥0∞ := ∑' x : (Σ n, GCl 𝒢 n), r ^ x.1

theorem small_weight (r : ℝ≥0∞) (N q L : ℕ) [NeZero N] :
    r ^ q * ∑' c : {c : PCl 𝒢 N q // c.Small L}, c.1.wt r
      ≤ ((q + N * L : ℕ) : ℝ≥0∞) ^ (q + 2) * 𝒢.total r := by
  classical
  choose p hp hreal hsize using fun c : {c : PCl 𝒢 N q // c.Small L} => c.2
  choose y hy hyn using fun c => exists_code (hreal c)
  have hinj : Function.Injective y := by
    intro c c' h
    have h2 := hy c'
    rw [← h] at h2
    obtain ⟨i⟩ := code_unique (hreal c) (hreal c') (hy c) h2
    exact Subtype.ext (by rw [← hp c, ← hp c']; exact Quotient.sound ⟨i⟩)
  set B := q + N * L
  let F : Marked 𝒢 (Fin q ⊕ Bool) → ℝ≥0∞ := fun z => if z.1.1 ≤ B then r ^ z.1.1 else 0
  have h1 : ∀ c, r ^ q * c.1.wt r = F (y c) := by
    intro c
    have hB : (y c).1.1 ≤ B := by
      rw [hyn]
      have : ∑ u, ((p c).col u).size ≤ ∑ _u : Fin N, L := Finset.sum_le_sum fun u _ => hsize c u
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
      omega
    simp only [F, ite_eq_left hB, hyn, pow_add]
    congr 1
    rw [← hp c]
    change ∏ u, r ^ ((p c).col u).size = _
    rw [Finset.prod_pow_eq_pow_sum]
  rw [← ENNReal.tsum_mul_left]
  calc ∑' c, r ^ q * c.1.wt r = ∑' c, F (y c) := tsum_congr h1
    _ ≤ ∑' z, F z := ENNReal.tsum_comp_le_tsum_of_injective hinj F
    _ = ∑' x : (Σ n, GCl 𝒢 n), ∑' _ : (Fin q ⊕ Bool → Fin x.1),
          (if x.1 ≤ B then r ^ x.1 else 0) := ENNReal.tsum_sigma' _
    _ ≤ ∑' x : (Σ n, GCl 𝒢 n), (B : ℝ≥0∞) ^ (q + 2) * r ^ x.1 := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        rw [tsum_fintype, Finset.sum_const, nsmul_eq_mul]
        simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_sum,
          Fintype.card_bool]
        split_ifs with hx
        · gcongr
          push_cast
          gcongr
        · simp
    _ = _ := ENNReal.tsum_mul_left

end BTW

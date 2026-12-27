import BoundedTreewidth.LabCut
import BoundedTreewidth.Step

/-!
# The second moment of the block size, labelled case

Take a labelled block with two distinct vertices `a` and `b`, attach a marked rooted graph at `a`
and rooted graphs at the other vertices. The union, rooted at `b`, with the mark, determines
everything up to the names of the vertices.
-/

namespace BTW

open scoped ENNReal

variable {𝒢 : GClass}

/-- The exponential weight of a labelled rooted graph with `n + 1` vertices, whose root is `0`. -/
noncomputable def lw (x : ℝ≥0∞) (n : ℕ) : ℝ≥0∞ := x ^ (n + 1) * (n.factorial : ℝ≥0∞)⁻¹

/-- The exponential generating function of the labelled rooted connected graphs. -/
noncomputable def Lgf (𝒢 : GClass) (x : ℝ≥0∞) : ℝ≥0∞ := ∑' y : RG 𝒢, lw x y.n

/-- A weighted form of counting fibres. -/
theorem tsum_fibre_le {α β : Type} (g : α → β) (u : α → ℝ≥0∞) (f : β → ℝ≥0∞)
    (h : ∀ a₀, ∃ (J : Type) (_ : Fintype J), Nonempty ({a // g a = g a₀} ↪ J) ∧
      ∀ a, g a = g a₀ → u a * Fintype.card J ≤ 1) :
    ∑' a, u a * f (g a) ≤ ∑' b, f b := by
  classical
  calc ∑' a, u a * f (g a)
      = ∑' y : Σ b, {a // g a = b}, u y.2.1 * f (g y.2.1) :=
        ((Equiv.sigmaFiberEquiv g).tsum_eq fun a => u a * f (g a)).symm
    _ = ∑' b, ∑' a : {a // g a = b}, u a.1 * f (g a.1) :=
        ENNReal.tsum_sigma' fun y : Σ b, {a // g a = b} => u y.2.1 * f (g y.2.1)
    _ ≤ ∑' b, f b := by
        refine ENNReal.tsum_le_tsum fun b => ?_
        rcases isEmpty_or_nonempty {a // g a = b} with h0 | ⟨⟨a₀, rfl⟩⟩
        · simp
        obtain ⟨J, _, ⟨j⟩, hJ⟩ := h a₀
        have : Finite {a // g a = g a₀} := Finite.of_injective j j.injective
        have : Fintype {a // g a = g a₀} := Fintype.ofFinite _
        rw [tsum_fintype]
        have hc : Fintype.card {a // g a = g a₀} ≤ Fintype.card J :=
          Fintype.card_le_of_injective j j.injective
        have hJ0 : (Fintype.card J : ℝ≥0∞) ≠ 0 := by
          have : 0 < Fintype.card J := Fintype.card_pos_iff.2 ⟨j ⟨a₀, rfl⟩⟩
          exact_mod_cast this.ne'
        calc ∑ a : {a // g a = g a₀}, u a.1 * f (g a.1)
            ≤ ∑ _a : {a // g a = g a₀}, (Fintype.card J : ℝ≥0∞)⁻¹ * f (g a₀) := by
              refine Finset.sum_le_sum fun a _ => ?_
              rw [a.2]
              gcongr
              rw [ENNReal.le_inv_iff_mul_le]
              exact hJ a.1 a.2
          _ = Fintype.card {a // g a = g a₀} * ((Fintype.card J : ℝ≥0∞)⁻¹ * f (g a₀)) := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          _ ≤ Fintype.card J * ((Fintype.card J : ℝ≥0∞)⁻¹ * f (g a₀)) := by gcongr
          _ = f (g a₀) := by
              rw [← mul_assoc, ENNReal.mul_inv_cancel hJ0 (ENNReal.natCast_ne_top _), one_mul]

/-- Permutations that fix the root. -/
abbrev RPerm (n : ℕ) : Type := {σ : Equiv.Perm (Fin (n + 1)) // σ 0 = 0}

theorem card_rperm (n : ℕ) : Fintype.card (RPerm n) = n.factorial := by
  have e : RPerm n ≃ Equiv.Perm (Fin n) :=
    { toFun := fun σ => (Equiv.Perm.decomposeFin σ.1).2
      invFun := fun π => ⟨Equiv.Perm.decomposeFin.symm (0, π),
        Equiv.Perm.decomposeFin_symm_apply_zero 0 π⟩
      left_inv := fun σ => by
        apply Subtype.ext
        change Equiv.Perm.decomposeFin.symm (0, (Equiv.Perm.decomposeFin σ.1).2) = σ.1
        rw [Equiv.symm_apply_eq]
        refine Prod.ext ?_ rfl
        have h := Equiv.Perm.decomposeFin_symm_apply_zero (Equiv.Perm.decomposeFin σ.1).1
          (Equiv.Perm.decomposeFin σ.1).2
        rw [Prod.mk.eta, Equiv.symm_apply_apply, σ.2] at h
        exact h
      right_inv := fun π => by
        change (Equiv.Perm.decomposeFin (Equiv.Perm.decomposeFin.symm (0, π))).2 = π
        rw [Equiv.apply_symm_apply] }
  rw [Fintype.card_congr e, Fintype.card_perm, Fintype.card_fin]

/-- Rename the vertices of a marked rooted graph, keeping the root. -/
def MRG.relabel (z : MRG 𝒢) (σ : RPerm z.n) : MRG 𝒢 :=
  ⟨⟨z.n, z.G.comap σ.1.symm, (SimpleGraph.Iso.comap σ.1.symm z.G).connected_iff.2 z.conn,
    𝒢.of_embed σ.1.symm.toEmbedding (fun _ _ h => h) z.mem⟩, σ.1 z.u⟩

def MRG.relabelIso (z : MRG 𝒢) (σ : RPerm z.n) : z.G ≃g (z.relabel σ).G :=
  (SimpleGraph.Iso.comap σ.1.symm z.G).symm

theorem MRG.ext_of_iso {n₀ : ℕ} {G₀ : SimpleGraph (Fin (n₀ + 1))} {u₀ : Fin (n₀ + 1)}
    {y y' : MRG 𝒢} (φ : G₀ ≃g y.G) (φ' : G₀ ≃g y'.G) (h : ∀ i, (φ i).val = (φ' i).val)
    (hu : φ u₀ = y.u) (hu' : φ' u₀ = y'.u) : y = y' := by
  obtain ⟨⟨n, G, hc, hm⟩, u⟩ := y
  obtain ⟨⟨n', G', hc', hm'⟩, u'⟩ := y'
  obtain rfl : n = n' := by
    have h1 := Fintype.card_congr φ.toEquiv
    have h2 := Fintype.card_congr φ'.toEquiv
    simp only [Fintype.card_fin] at h1 h2
    omega
  have h1 : ∀ i, φ i = φ' i := fun i => Fin.ext (h i)
  obtain rfl : G = G' := by
    ext a b
    obtain ⟨a, rfl⟩ := φ.surjective a
    obtain ⟨b, rfl⟩ := φ.surjective b
    have e1 : G.Adj (φ a) (φ b) ↔ G₀.Adj a b := φ.map_adj_iff
    have e2 : G'.Adj (φ' a) (φ' b) ↔ G₀.Adj a b := φ'.map_adj_iff
    rw [e1, h1, h1, e2]
  obtain rfl : u = u' := by
    have e1 : φ u₀ = u := hu
    have e2 : φ' u₀ = u' := hu'
    rw [← e1, ← e2, h1]
  rfl

/-! ### Blocks with two marked vertices and attached graphs -/

/-- A labelled block with an ordered pair of vertices. -/
abbrev LP (t : ℕ) : Type := Σ K : (Σ k, LB t k), {o : Fin K.1 × Fin K.1 // o.1 ≠ o.2}

/-- The attached graphs. -/
abbrev LY {t : ℕ} (d : LP t) : Type :=
  ({v : Fin d.1.1 // v ≠ d.2.1.1} → RG (widthClass t)) × MRG (widthClass t)

variable {t : ℕ}

open Classical in
noncomputable def fam {k : ℕ} (a : Fin k) (y : ({v : Fin k // v ≠ a} → RG 𝒢) × MRG 𝒢)
    (v : Fin k) : MRG 𝒢 :=
  if h : v = a then y.2 else ⟨y.1 ⟨v, h⟩, 0⟩

theorem fam_same {k : ℕ} (a : Fin k) (y : ({v : Fin k // v ≠ a} → RG 𝒢) × MRG 𝒢) :
    fam a y a = y.2 := by simp [fam]

theorem fam_ne {k : ℕ} (a : Fin k) (y : ({v : Fin k // v ≠ a} → RG 𝒢) × MRG 𝒢)
    (v : {v // v ≠ a}) : fam a y v = ⟨y.1 v, 0⟩ := by simp [fam, v.2]

theorem fam_u {k : ℕ} (a : Fin k) (y : ({v : Fin k // v ≠ a} → RG 𝒢) × MRG 𝒢)
    {v : Fin k} (h : v ≠ a) : (fam a y v).u = 0 := by rw [fam_ne a y ⟨v, h⟩]

noncomputable abbrev famG {k : ℕ} (K : SimpleGraph (Fin k)) (g : Fin k → MRG 𝒢) :
    SimpleGraph (Σ v, Fin ((g v).n + 1)) :=
  attach K (fun v => (g v).n) fun v => (g v).G

theorem fam_recover {k k' : ℕ} {K : SimpleGraph (Fin k)} {K' : SimpleGraph (Fin k')}
    (hK : IsBlock K) (hK' : IsBlock K') {g : Fin k → MRG 𝒢} {g' : Fin k' → MRG 𝒢}
    {a b : Fin k} {a' b' : Fin k'} (hab : a ≠ b) (hab' : a' ≠ b') (Φ : famG K g ≃g famG K' g')
    (hb : Φ (rt _ b) = rt _ b') (hu : Φ ⟨a, (g a).u⟩ = ⟨a', (g' a').u⟩) :
    ∃ e : Fin k ≃ Fin k', (∀ v w, K.Adj v w ↔ K'.Adj (e v) (e w)) ∧ e a = a' ∧ e b = b' ∧
      ∀ v, ∃ φ : (g v).G ≃g (g' (e v)).G, φ 0 = 0 ∧ ∀ i, Φ ⟨v, i⟩ = ⟨e v, φ i⟩ := by
  obtain ⟨e, he, hφ⟩ := recover_of_core (fun v => (g v).conn) Φ fun x => by
    rw [← core2_attach hK (fun v => (g v).conn) hab (g a).u,
      ← core2_attach hK' (fun v => (g' v).conn) hab' (g' a').u, ← hb, ← hu]
    refine ⟨Core2.map_iso Φ, fun h => ?_⟩
    have := Core2.map_iso Φ.symm h
    simpa using this
  refine ⟨e, he, ?_, ?_, hφ⟩
  · obtain ⟨φ, -, h1⟩ := hφ a
    exact congrArg Sigma.fst ((h1 _).symm.trans hu)
  · obtain ⟨φ, -, h1⟩ := hφ b
    exact congrArg Sigma.fst ((h1 _).symm.trans hb)

/-- The weight of the attached graphs, without the power of `x`. -/
noncomputable def lu (d : Σ d : LP t, LY d) : ℝ≥0∞ :=
  ((d.1.1.1).factorial : ℝ≥0∞)⁻¹ * ∏ v, (((fam d.1.2.1.1 d.2 v).n).factorial : ℝ≥0∞)⁻¹

theorem exists_union (d : Σ d : LP t, LY d) :
    ∃ y : MRG (widthClass t), y.n + 1 = ∑ v, ((fam d.1.2.1.1 d.2 v).n + 1) ∧
      ∃ Φ : famG d.1.1.2.1 (fam d.1.2.1.1 d.2) ≃g y.G, Φ (rt _ d.1.2.1.2) = 0 ∧
        Φ ⟨d.1.2.1.1, (fam d.1.2.1.1 d.2 d.1.2.1.1).u⟩ = y.u := by
  obtain ⟨y, hy, h⟩ := exists_mrg (𝒢 := widthClass t)
    ((widthClass t).attach_mem d.1.1.2.1 _ _ d.1.1.2.2.1 fun v => (fam d.1.2.1.1 d.2 v).mem)
    (attach_connected d.1.1.2.2.2.2.1 fun v => (fam d.1.2.1.1 d.2 v).conn) (rt _ d.1.2.1.2)
    ⟨d.1.2.1.1, (fam d.1.2.1.1 d.2 d.1.2.1.1).u⟩
  refine ⟨y, ?_, h⟩
  rw [hy, Nat.card_eq_fintype_card, Fintype.card_sigma]
  simp

theorem sigma_fin_ext {k : ℕ} {s : Fin k → ℕ} {v w : Fin k} {i : Fin (s v + 1)} {j : Fin (s w + 1)}
    (h : v.val = w.val) (h' : i.val = j.val) :
    (⟨v, i⟩ : Σ v, Fin (s v + 1)) = ⟨w, j⟩ := by
  obtain rfl := Fin.ext h
  rw [Fin.ext h']

/-- The block, its two vertices and the attached graphs are determined by the bijections. -/
theorem lab_inj {k₀ : ℕ} {K₀ : SimpleGraph (Fin k₀)} {g₀ : Fin k₀ → MRG (widthClass t)}
    {a₀ b₀ : Fin k₀} {d d' : Σ d : LP t, LY d} {e : Fin k₀ ≃ Fin d.1.1.1}
    {e' : Fin k₀ ≃ Fin d'.1.1.1}
    (he : ∀ v w, K₀.Adj v w ↔ d.1.1.2.1.Adj (e v) (e w))
    (he' : ∀ v w, K₀.Adj v w ↔ d'.1.1.2.1.Adj (e' v) (e' w))
    (hee : ∀ v, (e v).val = (e' v).val)
    (ha : e a₀ = d.1.2.1.1) (ha' : e' a₀ = d'.1.2.1.1)
    (hb : e b₀ = d.1.2.1.2) (hb' : e' b₀ = d'.1.2.1.2)
    (φ : ∀ v, (g₀ v).G ≃g (fam d.1.2.1.1 d.2 (e v)).G)
    (φ' : ∀ v, (g₀ v).G ≃g (fam d'.1.2.1.1 d'.2 (e' v)).G)
    (hφ : ∀ v i, (φ v i).val = (φ' v i).val)
    (hu : φ a₀ (g₀ a₀).u = (fam d.1.2.1.1 d.2 (e a₀)).u)
    (hu' : φ' a₀ (g₀ a₀).u = (fam d'.1.2.1.1 d'.2 (e' a₀)).u) : d = d' := by
  obtain ⟨⟨⟨k, K, hK⟩, ⟨a, b⟩, hab⟩, y, m⟩ := d
  obtain ⟨⟨⟨k', K', hK'⟩, ⟨a', b'⟩, hab'⟩, y', m'⟩ := d'
  obtain rfl : k = k' := by
    have h1 := Fintype.card_congr e
    have h2 := Fintype.card_congr e'
    simp only [Fintype.card_fin] at h1 h2
    omega
  obtain rfl : e = e' := Equiv.ext fun v => Fin.ext (hee v)
  obtain rfl : K = K' := by
    ext v w
    obtain ⟨v, rfl⟩ := e.surjective v
    obtain ⟨w, rfl⟩ := e.surjective w
    exact (he v w).symm.trans (he' v w)
  obtain rfl : a = a' := ha.symm.trans ha'
  obtain rfl : b = b' := hb.symm.trans hb'
  have hg : ∀ v, v ≠ a → fam a (y, m) v = fam a (y', m') v := by
    intro v hv
    obtain ⟨v, rfl⟩ := e.surjective v
    refine MRG.ext_of_iso (u₀ := (φ v).symm 0) (φ v) (φ' v) (hφ v) ?_ ?_
    · exact ((φ v).apply_symm_apply 0).trans (fam_u a (y, m) hv).symm
    · refine Eq.trans (b := (0 : Fin _)) ?_ ?_
      · refine Fin.ext ?_
        rw [← hφ]
        exact congrArg Fin.val ((φ v).apply_symm_apply 0)
      · exact (fam_u a (y', m') hv).symm
  have hga : fam a (y, m) a = fam a (y', m') a := by
    have h1 : fam a (y, m) (e a₀) = fam a (y', m') (e a₀) :=
      MRG.ext_of_iso (φ a₀) (φ' a₀) (hφ a₀) hu hu'
    rwa [show e a₀ = a from ha] at h1
  rw [fam_same, fam_same] at hga
  obtain rfl : m = m' := hga
  obtain rfl : y = y' := by
    funext v
    have := hg v v.2
    rw [fam_ne, fam_ne] at this
    exact congrArg MRG.toRG this
  rfl

theorem lab_pairs (x : ℝ≥0∞) :
    ∑' d : (Σ d : LP t, LY d), lu d * x ^ (∑ v, ((fam d.1.2.1.1 d.2 v).n + 1)) ≤
      ∑' z : MRG (widthClass t), lw x z.n := by
  classical
  choose z hz Φ hΦb hΦu using exists_union (t := t)
  let g : (Σ d : (Σ d : LP t, LY d), RPerm (z d).n) → MRG (widthClass t) :=
    fun p => (z p.1).relabel p.2
  have f0 : ∀ n : ℕ, (n.factorial : ℝ≥0∞) ≠ 0 := fun n => by exact_mod_cast n.factorial_ne_zero
  have ft : ∀ n : ℕ, (n.factorial : ℝ≥0∞) ≠ ⊤ := fun n => ENNReal.natCast_ne_top _
  have h1 : ∑' d : (Σ d : LP t, LY d), lu d * x ^ (∑ v, ((fam d.1.2.1.1 d.2 v).n + 1)) =
      ∑' p : (Σ d : (Σ d : LP t, LY d), RPerm (z d).n), lu p.1 * lw x (g p).n := by
    rw [ENNReal.tsum_sigma' fun p : (Σ d : (Σ d : LP t, LY d), RPerm (z d).n) =>
      lu p.1 * lw x (g p).n]
    refine tsum_congr fun d => ?_
    change _ = ∑' _p : RPerm (z d).n, lu d * lw x (z d).n
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, card_rperm, nsmul_eq_mul, lw, hz]
    calc _ = lu d * x ^ (∑ v, ((fam d.1.2.1.1 d.2 v).n + 1)) *
          (((z d).n.factorial : ℝ≥0∞) * ((z d).n.factorial : ℝ≥0∞)⁻¹) := by
          rw [ENNReal.mul_inv_cancel (f0 _) (ft _), mul_one]
      _ = _ := by ring
  rw [h1]
  refine tsum_fibre_le g (fun p => lu p.1) (fun z => lw x z.n) ?_
  -- the isomorphism onto a given graph
  have hΨ : ∀ (y : MRG (widthClass t)) (p) (_ : g p = y),
      ∃ Ψ : famG p.1.1.1.2.1 (fam p.1.1.2.1.1 p.1.2) ≃g y.G, Ψ (rt _ p.1.1.2.1.2) = 0 ∧
        Ψ ⟨p.1.1.2.1.1, (fam p.1.1.2.1.1 p.1.2 p.1.1.2.1.1).u⟩ = y.u ∧
        ∀ q, (Ψ q).val = (p.2.1 (Φ p.1 q)).val := by
    rintro _ p rfl
    refine ⟨(Φ p.1).trans ((z p.1).relabelIso p.2), ?_, ?_, fun q => rfl⟩
    · change p.2.1 (Φ p.1 _) = 0
      rw [hΦb, p.2.2]
    · change p.2.1 (Φ p.1 _) = p.2.1 (z p.1).u
      rw [hΦu]
  intro p₀
  obtain ⟨Ψ₀, h₀b, h₀u, -⟩ := hΨ (g p₀) p₀ rfl
  let k₀ := p₀.1.1.1.1
  let g₀ := fam p₀.1.1.2.1.1 p₀.1.2
  have hE : ∀ p : {p // g p = g p₀}, ∃ (E : (Σ v, Fin ((g₀ v).n + 1)) → ℕ × ℕ)
      (e : Fin k₀ ≃ Fin p.1.1.1.1.1) (φ : ∀ v, (g₀ v).G ≃g (fam p.1.1.1.2.1.1 p.1.1.2 (e v)).G),
      (∀ v w, p₀.1.1.1.2.1.Adj v w ↔ p.1.1.1.1.2.1.Adj (e v) (e w)) ∧
      e p₀.1.1.2.1.1 = p.1.1.1.2.1.1 ∧ e p₀.1.1.2.1.2 = p.1.1.1.2.1.2 ∧
      (∀ v, φ v 0 = 0) ∧
      φ p₀.1.1.2.1.1 (g₀ p₀.1.1.2.1.1).u = (fam p.1.1.1.2.1.1 p.1.1.2 (e p₀.1.1.2.1.1)).u ∧
      (∀ v i, E ⟨v, i⟩ = ((e v).val, (φ v i).val)) ∧
      ∀ v i, (p.1.2.1 (Φ p.1.1 ⟨e v, φ v i⟩)).val = (Ψ₀ ⟨v, i⟩).val := by
    rintro ⟨p, hp⟩
    obtain ⟨Ψ, hb, hu, hv⟩ := hΨ _ p hp
    obtain ⟨e, he, hea, heb, hφ⟩ := fam_recover p₀.1.1.1.2.2.2 p.1.1.1.2.2.2 p₀.1.1.2.2 p.1.1.2.2
      (Ψ₀.trans Ψ.symm)
      (by
        change Ψ.symm (Ψ₀ _) = _
        rw [h₀b, ← hb]; exact Ψ.symm_apply_apply _)
      (by
        change Ψ.symm (Ψ₀ _) = _
        rw [h₀u, ← hu]; exact Ψ.symm_apply_apply _)
    choose φ h0 hφ using hφ
    refine ⟨fun q => ((e q.1).val, (φ q.1 q.2).val), e, φ, he, hea, heb, h0, ?_, fun _ _ => rfl,
      fun v i => ?_⟩
    · have h2 := (hφ p₀.1.1.2.1.1 (g₀ p₀.1.1.2.1.1).u).symm.trans
        ((congrArg Ψ.symm (h₀u.trans hu.symm)).trans (Ψ.symm_apply_apply _))
      have key : ∀ (a : Fin p.1.1.1.1) (i : Fin ((fam p.1.1.2.1.1 p.1.2 a).n + 1)),
          a = p.1.1.2.1.1 →
          (⟨a, i⟩ : Σ v, Fin ((fam p.1.1.2.1.1 p.1.2 v).n + 1)) =
            ⟨p.1.1.2.1.1, (fam p.1.1.2.1.1 p.1.2 p.1.1.2.1.1).u⟩ →
          i = (fam p.1.1.2.1.1 p.1.2 a).u := by
        rintro a i rfl h
        exact eq_of_heq (Sigma.mk.inj h).2
      exact key _ _ hea h2
    · rw [← hv, ← hφ]
      exact congrArg Fin.val (Ψ.apply_symm_apply _)
  have sig_inj : ∀ (d : Σ d : LP t, LY d) (σ σ' : RPerm (z d).n) (ep ep' : Fin k₀ ≃ Fin d.1.1.1)
      (φp : ∀ v, (g₀ v).G ≃g (fam d.1.2.1.1 d.2 (ep v)).G)
      (φp' : ∀ v, (g₀ v).G ≃g (fam d.1.2.1.1 d.2 (ep' v)).G),
      (∀ v i, (σ.1 (Φ d ⟨ep v, φp v i⟩)).val = (Ψ₀ ⟨v, i⟩).val) →
      (∀ v i, (σ'.1 (Φ d ⟨ep' v, φp' v i⟩)).val = (Ψ₀ ⟨v, i⟩).val) →
      (∀ v, (ep v).val = (ep' v).val) → (∀ v i, (φp v i).val = (φp' v i).val) → σ = σ' := by
    intro d σ σ' ep ep' φp φp' h3 h4 h5 h6
    apply Subtype.ext
    ext j
    obtain ⟨⟨v, i⟩, rfl⟩ := (Φ d).surjective j
    obtain ⟨v, rfl⟩ := ep.surjective v
    obtain ⟨i, rfl⟩ := (φp v).surjective i
    have h7 : (⟨ep v, φp v i⟩ : Σ v, Fin ((fam d.1.2.1.1 d.2 v).n + 1)) = ⟨ep' v, φp' v i⟩ :=
      sigma_fin_ext (s := fun v => (fam d.1.2.1.1 d.2 v).n) (h5 v) (h6 v i)
    refine (h3 v i).trans ((h4 v i).symm.trans ?_)
    rw [h7]
  choose E e φ he hea heb h0 hu hE hΨE using hE
  -- the sizes of the attached graphs agree
  have hn : ∀ p v, (g₀ v).n = (fam p.1.1.1.2.1.1 p.1.1.2 (e p v)).n := fun p v => by
    simpa using Fintype.card_congr (φ p v).toEquiv
  have hk : ∀ p : {p // g p = g p₀}, p.1.1.1.1.1 = k₀ := fun p => by
    simpa using (Fintype.card_congr (e p)).symm
  refine ⟨Equiv.Perm (Fin k₀) × ∀ v, RPerm (g₀ v).n, inferInstance, ⟨⟨fun p =>
    ((e p).trans (finCongr (hk p)), fun v => ⟨(φ p v).toEquiv.trans
      (finCongr (congrArg (· + 1) (hn p v).symm)), by
        refine Fin.ext ?_
        change (φ p v 0).val = 0
        rw [h0]; rfl⟩), ?_⟩⟩, ?_⟩
  · intro p p' h
    have h1 : ∀ v, (e p v).val = (e p' v).val := fun v =>
      congrArg Fin.val (DFunLike.congr_fun (congrArg Prod.fst h) v)
    have h2 : ∀ v i, (φ p v i).val = (φ p' v i).val := fun v i =>
      congrArg Fin.val (DFunLike.congr_fun (congrArg Subtype.val
        (congrFun (congrArg Prod.snd h) v)) i)
    have hd : p.1.1 = p'.1.1 := lab_inj (he p) (he p') h1 (hea p) (hea p') (heb p) (heb p')
      (φ p) (φ p') h2 (hu p) (hu p')
    have h3 := hΨE p
    have h4 := hΨE p'
    clear hE hn h hea heb hu h0 he hk hΨE
    obtain ⟨⟨d, σ⟩, hp⟩ := p
    obtain ⟨⟨d', σ'⟩, hp'⟩ := p'
    obtain rfl : d = d' := hd
    have := sig_inj d σ σ' _ _ _ _ h3 h4 h1 h2
    subst this
    rfl
  · intro p hp
    have e1 := e ⟨p, hp⟩
    have h1 : ∏ v, (((fam p.1.1.2.1.1 p.1.2 v).n).factorial : ℝ≥0∞)⁻¹ =
        ∏ v, (((g₀ v).n).factorial : ℝ≥0∞)⁻¹ :=
      (Fintype.prod_equiv (e ⟨p, hp⟩) _ _ fun v => by rw [hn ⟨p, hp⟩ v]).symm
    rw [lu, h1, hk ⟨p, hp⟩, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin,
      Fintype.card_pi]
    simp only [card_rperm]
    push_cast
    rw [mul_mul_mul_comm, ENNReal.inv_mul_cancel (f0 _) (ft _), one_mul, ← Finset.prod_mul_distrib]
    exact (Finset.prod_eq_one fun v _ => ENNReal.inv_mul_cancel (f0 _) (ft _)).le

end BTW

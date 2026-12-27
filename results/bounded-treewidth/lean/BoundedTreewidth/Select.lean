import BoundedTreewidth.Moment
import BoundedTreewidth.Statements

/-!
# Unions of components of a coloured graph
-/

namespace BTW

open scoped ENNReal

variable {𝒢 : GClass}

/-! ### Isomorphism classes of pieces on arbitrary finite sets -/

namespace Piece
variable {C W W' τ : Type}

/-- Rename the interior. -/
def re (p : Piece C W τ) (e : W' ≃ W) : Piece C W' τ :=
  ⟨p.G.comap e, fun u x => p.att (e u) x, fun u => p.col (e u)⟩

def reIso (p : Piece C W τ) (e : W' ≃ W) : Iso (p.re e) p :=
  ⟨e, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ => rfl⟩

/-- The piece on a part of the interior. -/
def on (p : Piece C W τ) (A : Set W) : Piece C A τ :=
  ⟨p.G.induce A, fun u x => p.att u x, fun u => p.col u⟩

end Piece

/-- The class of a piece on a finite set. -/
noncomputable def cls {W : Type} [Finite W] {q : ℕ} (p : Piece (Col 𝒢) W (Fin q)) :
    Σ n, PCl 𝒢 n q :=
  ⟨Nat.card W, Quotient.mk _ (p.re (Finite.equivFin W).symm)⟩

theorem cls_eq {W W' : Type} [Finite W] [Finite W'] {q : ℕ} {p : Piece (Col 𝒢) W (Fin q)}
    {p' : Piece (Col 𝒢) W' (Fin q)} : cls p = cls p' ↔ Nonempty (Piece.Iso p p') := by
  constructor
  · intro h
    have key : ∀ (n n' : ℕ) (x : Piece (Col 𝒢) (Fin n) (Fin q)) (x' : Piece (Col 𝒢) (Fin n') (Fin q)),
        (⟨n, Quotient.mk _ x⟩ : Σ n, PCl 𝒢 n q) = ⟨n', Quotient.mk _ x'⟩ →
        Nonempty (Piece.Iso x x') := by
      intro n n' x x' h
      obtain ⟨rfl, h⟩ := Sigma.mk.inj h
      exact Quotient.exact (eq_of_heq h)
    obtain ⟨i⟩ := key _ _ _ _ h
    exact ⟨(p.reIso _).symm.trans (i.trans (p'.reIso _))⟩
  · rintro ⟨i⟩
    have key : ∀ (n n' : ℕ) (x : Piece (Col 𝒢) (Fin n) (Fin q)) (x' : Piece (Col 𝒢) (Fin n') (Fin q)),
        n = n' → Nonempty (Piece.Iso x x') →
        (⟨n, Quotient.mk _ x⟩ : Σ n, PCl 𝒢 n q) = ⟨n', Quotient.mk _ x'⟩ := by
      rintro n _ x x' rfl h
      rw [show (Quotient.mk _ x : PCl 𝒢 n q) = Quotient.mk _ x' from Quotient.sound h]
    exact key _ _ _ _ (Nat.card_congr i.e) ⟨(p.reIso _).trans (i.trans (p'.reIso _).symm)⟩

theorem cls_out {n q : ℕ} (c : PCl 𝒢 n q) : cls c.out = ⟨n, c⟩ := by
  have key : ∀ (n' : ℕ) (x : Piece (Col 𝒢) (Fin n') (Fin q)), n' = n →
      Nonempty (Piece.Iso x c.out) → (⟨n', Quotient.mk _ x⟩ : Σ n, PCl 𝒢 n q) = ⟨n, c⟩ := by
    rintro n' x rfl h
    rw [show (Quotient.mk _ x : PCl 𝒢 n' q) = c from
      (Quotient.sound h).trans (Quotient.out_eq c)]
  exact key _ _ (by simp) ⟨Piece.reIso _ _⟩

theorem cls_total {W : Type} [Fintype W] {q : ℕ} (p : Piece (Col 𝒢) W (Fin q)) :
    (cls p).2.total = ∑ u, (p.col u).size :=
  Fintype.sum_equiv (Finite.equivFin W).symm _ _ fun _ => rfl

theorem cls_wt {W : Type} [Fintype W] {q : ℕ} (p : Piece (Col 𝒢) W (Fin q)) (r : ℝ≥0∞) :
    (cls p).2.wt r = p.wt r :=
  (p.reIso (Finite.equivFin W).symm).wt_eq r

theorem Col.one_le_size (c : Col 𝒢) : 1 ≤ c.size := by rw [← Col.size_out]; omega

/-! ### The number of classes of bounded weight -/

theorem small_classes {𝒢 : GClass} (h : ExpCount 𝒢) (Q : ℕ) : ∃ Λ : ℕ, 2 ≤ Λ ∧ ∀ q ≤ Q, ∀ J : ℕ,
    ∀ S : Finset (Σ n, PCl 𝒢 n q), (∀ c ∈ S, c.2.total ≤ J ∧ 𝒢.mem c.2.out.G) →
      S.card ≤ Λ ^ J := by
  classical
  obtain ⟨L, hL⟩ := h
  refine ⟨2 * ((L + 1) * (2 * 2 ^ Q)), ?_, fun q hq J S hS => ?_⟩
  · have : 1 ≤ (L + 1) * (2 * 2 ^ Q) := Nat.mul_pos (by omega) (by positivity)
    omega
  -- the decorated graph with the vertices of the piece and their terminals marked
  let H : ∀ c : S, SimpleGraph (Σ v, Fin (((c.1.2.out.col v).out).n + 1)) := fun c =>
    attach c.1.2.out.G (fun v => (c.1.2.out.col v).out.n) fun v => (c.1.2.out.col v).out.G
  have hH : ∀ c, 𝒢.mem (H c) := fun c => 𝒢.attach_mem _ _ _ (hS _ c.2).2 fun v =>
    (c.1.2.out.col v).out.mem
  have hcard : ∀ c : S, Fintype.card (Σ v, Fin (((c.1.2.out.col v).out).n + 1)) = c.1.2.total := by
    intro c
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    conv_rhs => rw [← Quotient.out_eq c.1.2]
    exact Finset.sum_congr rfl fun v _ => Col.size_out _
  have hc : ∀ c : S, ∃ (x : GCl 𝒢 c.1.2.total), Nonempty (H c ≃g x.out.1) := by
    intro c
    let e : (Σ v, Fin (((c.1.2.out.col v).out).n + 1)) ≃ Fin c.1.2.total :=
      Fintype.equivFinOfCardEq (hcard c)
    let x : GCl 𝒢 c.1.2.total := Quotient.mk _ ⟨(H c).comap e.symm,
      𝒢.of_embed e.symm.toEmbedding (fun _ _ h => h) (hH c)⟩
    exact ⟨x, ⟨(SimpleGraph.Iso.comap e.symm (H c)).symm.trans
      (Quotient.exact (Quotient.out_eq x)).some.symm⟩⟩
  choose x hx using hc
  let Φ := fun c => (hx c).some
  let F : S → Σ j : Fin (J + 1), GCl 𝒢 j × (Fin j → Bool × (Fin q → Bool)) := fun c =>
    ⟨⟨c.1.2.total, by have := (hS _ c.2).1; omega⟩, x c, fun a =>
      (decide (((Φ c).symm a).2 = 0), fun z => decide (c.1.2.out.att ((Φ c).symm a).1 z))⟩
  have hF : Function.Injective F := by
    intro c c' hcc
    have key : ∀ (j : Fin (J + 1)) (y : GCl 𝒢 j) (Ψ : H c' ≃g y.out.1),
        F c = ⟨j, y, fun a => (decide ((Ψ.symm a).2 = 0),
          fun z => decide (c'.1.2.out.att (Ψ.symm a).1 z))⟩ → c = c' := by
      rintro j y Ψ h
      obtain ⟨rfl, h2⟩ := Sigma.mk.inj h
      have h2 := eq_of_heq h2
      obtain rfl : x c = y := congrArg Prod.fst h2
      have h3 := congrArg Prod.snd h2
      let Θ : H c ≃g H c' := (Φ c).trans Ψ.symm
      have h4 : ∀ w, (w.2 = 0 ↔ (Θ w).2 = 0) ∧
          ∀ z, c.1.2.out.att w.1 z ↔ c'.1.2.out.att (Θ w).1 z := by
        intro w
        have h5 := congrFun h3 (Φ c w)
        have h6 : (Φ c).symm (Φ c w) = w := (Φ c).symm_apply_apply w
        have h7 : decide (((Φ c).symm (Φ c w)).2 = 0) = decide ((Θ w).2 = 0) :=
          congrArg Prod.fst h5
        have h8 : ∀ z, decide (c.1.2.out.att ((Φ c).symm (Φ c w)).1 z) =
            decide (c'.1.2.out.att (Θ w).1 z) := fun z => congrFun (congrArg Prod.snd h5) z
        rw [h6] at h7
        rw [h6] at h8
        exact ⟨decide_eq_decide.1 h7, fun z => decide_eq_decide.1 (h8 z)⟩
      obtain ⟨e, he, hφ⟩ := recover_of_core (fun v => (c.1.2.out.col v).out.conn) Θ
        fun w => (h4 w).1
      have hfst : ∀ v, (Θ ⟨v, 0⟩).1 = e v := fun v => by
        obtain ⟨φ, -, h5⟩ := hφ v
        rw [h5]
      have hiso : Nonempty (Piece.Iso c.1.2.out c'.1.2.out) := by
        refine ⟨⟨e, he, fun v z => ?_, fun v => ?_⟩⟩
        · rw [← hfst]; exact (h4 ⟨v, 0⟩).2 z
        · obtain ⟨φ, h0, -⟩ := hφ v
          exact Quotient.out_equiv_out.1 ⟨φ, h0⟩
      apply Subtype.ext
      have := cls_eq.2 hiso
      rwa [cls_out, cls_out] at this
    exact key ⟨c'.1.2.total, by have := (hS _ c'.2).1; omega⟩ (x c') (Φ c') hcc
  have hfin : ∀ j, Finite (GCl 𝒢 j) := fun j => (hL j).1
  have := fun j => Fintype.ofFinite (GCl 𝒢 j)
  have h1 := Fintype.card_le_of_injective F hF
  rw [Fintype.card_coe] at h1
  refine h1.trans ?_
  rw [Fintype.card_sigma]
  set B := (L + 1) * (2 * 2 ^ Q)
  have hB : 1 ≤ B := Nat.mul_pos (by omega) (by positivity)
  calc ∑ j : Fin (J + 1), Fintype.card (GCl 𝒢 j × (Fin j → Bool × (Fin q → Bool)))
      ≤ ∑ _j : Fin (J + 1), B ^ J := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Fintype.card_prod, ← Nat.card_eq_fintype_card]
        simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
        calc Nat.card (GCl 𝒢 j) * (2 * 2 ^ q) ^ (j : ℕ) ≤ (L + 1) ^ (j : ℕ) * (2 * 2 ^ Q) ^ (j : ℕ) := by
              gcongr
              · exact (hL j).2.trans (Nat.pow_le_pow_left (by omega) _)
          _ = B ^ (j : ℕ) := (mul_pow _ _ _).symm
          _ ≤ B ^ J := Nat.pow_le_pow_right hB (by omega)
    _ = (J + 1) * B ^ J := by simp
    _ ≤ 2 ^ J * B ^ J := Nat.mul_le_mul_right _ J.lt_two_pow_self
    _ = (2 * B) ^ J := (mul_pow _ _ _).symm

/-! ### Unions of components are determined by multiplicities -/

section comps
variable {N q : ℕ} (p : Piece (Col 𝒢) (Fin N) (Fin q))

/-- The class of a component. -/
noncomputable def ty (θ : p.G.ConnectedComponent) : Σ n, PCl 𝒢 n q :=
  cls (p.on {u | p.G.connectedComponentMk u = θ})

/-- The union of the components in `𝒳`. -/
def un (𝒳 : Set p.G.ConnectedComponent) : Set (Fin N) := {u | p.G.connectedComponentMk u ∈ 𝒳}

theorem un_iso {𝒳 𝒳' : Set p.G.ConnectedComponent} (e : 𝒳 ≃ 𝒳')
    (he : ∀ θ, ty p (e θ).1 = ty p θ.1) : Nonempty (Piece.Iso (p.on (un p 𝒳)) (p.on (un p 𝒳'))) := by
  have ψ := fun θ : 𝒳 => (cls_eq.1 (he θ).symm).some
  let E : ∀ 𝒴 : Set p.G.ConnectedComponent,
      (Σ θ : 𝒴, {u | p.G.connectedComponentMk u = θ.1}) ≃ un p 𝒴 := fun 𝒴 =>
    { toFun := fun x => ⟨x.2.1, by
        have : p.G.connectedComponentMk x.2.1 = x.1.1 := x.2.2
        change _ ∈ 𝒴
        rw [this]; exact x.1.2⟩
      invFun := fun u => ⟨⟨_, u.2⟩, u.1, rfl⟩
      left_inv := by
        rintro ⟨⟨θ, hθ⟩, u, hu⟩
        have hu' : p.G.connectedComponentMk u = θ := hu
        subst hu'
        rfl
      right_inv := fun u => rfl }
  let f : un p 𝒳 ≃ un p 𝒳' := (E 𝒳).symm.trans ((Equiv.sigmaCongr e fun θ => (ψ θ).e).trans (E 𝒳'))
  have hf : ∀ (u : un p 𝒳) (θ : 𝒳) (h : p.G.connectedComponentMk u.1 = θ.1),
      (f u).1 = ((ψ θ).e ⟨u.1, h⟩).1 := by
    rintro ⟨u, hu⟩ ⟨θ, hθ⟩ h
    have h' : p.G.connectedComponentMk u = θ := h
    subst h'
    rfl
  have hc : ∀ u : un p 𝒳, p.G.connectedComponentMk (f u).1 = (e ⟨_, u.2⟩).1 := fun u => by
    rw [hf u ⟨_, u.2⟩ rfl]; exact ((ψ ⟨_, u.2⟩).e ⟨u.1, rfl⟩).2
  refine ⟨⟨f, fun u v => ?_, fun u x => ?_, fun u => ?_⟩⟩
  · change p.G.Adj u.1 v.1 ↔ p.G.Adj (f u).1 (f v).1
    by_cases h : p.G.connectedComponentMk u.1 = p.G.connectedComponentMk v.1
    · rw [hf u ⟨_, v.2⟩ h, hf v ⟨_, v.2⟩ rfl]
      exact (ψ ⟨_, v.2⟩).adj ⟨u.1, h⟩ ⟨v.1, rfl⟩
    · constructor
      · exact fun h' => (h (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h')).elim
      · intro h'
        have := SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj h'
        rw [hc, hc] at this
        exact (h (congrArg Subtype.val (e.injective (Subtype.ext this)))).elim
  · change p.att u.1 x ↔ p.att (f u).1 x
    rw [hf u ⟨_, u.2⟩ rfl]
    exact (ψ ⟨_, u.2⟩).att ⟨u.1, rfl⟩ x
  · change p.col u.1 = p.col (f u).1
    rw [hf u ⟨_, u.2⟩ rfl]
    exact (ψ ⟨_, u.2⟩).col ⟨u.1, rfl⟩

theorem closed_eq_un {X : Set (Fin N)} (hX : ∀ u ∈ X, ∀ v, p.G.Adj u v → v ∈ X) :
    ∃ 𝒳, X = un p 𝒳 := by
  refine ⟨p.G.connectedComponentMk '' X, Set.ext fun u => ⟨fun h => ⟨u, h, rfl⟩, ?_⟩⟩
  rintro ⟨v, hv, h⟩
  obtain ⟨w⟩ := SimpleGraph.ConnectedComponent.eq.1 h
  induction w with
  | nil => exact hv
  | cons h' _ ih => exact ih (hX _ hv _ h') (SimpleGraph.ConnectedComponent.eq.2 ⟨by assumption⟩)

/-- The classes of unions of components. -/
def Sel (c : Σ n, PCl 𝒢 n q) : Prop :=
  ∃ X : Set (Fin N), (∀ u ∈ X, ∀ v, p.G.Adj u v → v ∈ X) ∧ cls (p.on X) = c

theorem sel_le (ρ : ℝ≥0∞) : ∃ 𝒯 : Finset (Σ n, PCl 𝒢 n q), 𝒯.card ≤ N ∧
    (∀ c ∈ 𝒯, 1 ≤ c.2.total ∧ ∀ 𝒢' : GClass, 𝒢'.mem p.G → 𝒢'.mem c.2.out.G) ∧
    ∑' c : {c // Sel p c}, c.1.2.wt ρ ≤
      ∏ c ∈ 𝒯, ∑ j ∈ Finset.range (N + 1), (ρ ^ c.2.total) ^ j := by
  classical
  have hft : Fintype p.G.ConnectedComponent := Fintype.ofFinite _
  let 𝒯 : Finset (Σ n, PCl 𝒢 n q) := Finset.univ.image (ty p)
  have hN : Fintype.card p.G.ConnectedComponent ≤ N := by
    have := Fintype.card_le_of_surjective p.G.connectedComponentMk Quot.mk_surjective
    rwa [Fintype.card_fin] at this
  refine ⟨𝒯, Finset.card_image_le.trans hN, ?_, ?_⟩
  · intro c hc
    obtain ⟨θ, -, rfl⟩ := Finset.mem_image.1 hc
    constructor
    · rw [ty, cls_total]
      obtain ⟨u, hu⟩ := Quot.mk_surjective θ
      exact (Col.one_le_size _).trans (Finset.single_le_sum
        (f := fun v => ((p.on {u | p.G.connectedComponentMk u = θ}).col v).size)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨u, hu⟩))
    · intro 𝒢' h
      obtain ⟨i⟩ := cls_eq.1 (cls_out (ty p θ).2)
      exact 𝒢'.of_embed (i.e.toEmbedding.trans (Function.Embedding.subtype _))
        (fun a b h => (i.adj a b).1 h) h
  · have hsel : ∀ c : {c // Sel p c}, ∃ 𝒳, cls (p.on (un p 𝒳)) = c.1 := by
      rintro ⟨c, X, hX, rfl⟩
      obtain ⟨𝒳, rfl⟩ := closed_eq_un p hX
      exact ⟨𝒳, rfl⟩
    choose 𝒳 h𝒳 using hsel
    -- multiplicities
    let m : {c // Sel p c} → 𝒯 → Fin (N + 1) := fun c τ =>
      ⟨Fintype.card {θ : 𝒳 c // ty p θ.1 = τ.1}, by
        have h1 := Fintype.card_subtype_le fun θ : 𝒳 c => ty p θ.1 = τ.1
        have h2 := Fintype.card_subtype_le fun θ => θ ∈ 𝒳 c
        have : Fintype.card (𝒳 c) = Fintype.card {θ // θ ∈ 𝒳 c} := Fintype.card_congr (.refl _)
        omega⟩
    have hm : Function.Injective m := by
      intro c c' h
      have h1 : ∀ τ, Nonempty ({θ : 𝒳 c // ty p θ.1 = τ} ≃ {θ : 𝒳 c' // ty p θ.1 = τ}) := by
        intro τ
        by_cases hτ : τ ∈ 𝒯
        · exact ⟨Fintype.equivOfCardEq (congrArg Fin.val (congrFun h ⟨τ, hτ⟩))⟩
        · have h2 : ∀ θ, ty p θ ≠ τ := fun θ hθ =>
            hτ (Finset.mem_image.2 ⟨θ, Finset.mem_univ _, hθ⟩)
          have : IsEmpty {θ : 𝒳 c // ty p θ.1 = τ} := ⟨fun θ => h2 _ θ.2⟩
          have : IsEmpty {θ : 𝒳 c' // ty p θ.1 = τ} := ⟨fun θ => h2 _ θ.2⟩
          exact ⟨Equiv.equivOfIsEmpty _ _⟩
      let e := Equiv.ofFiberEquiv (f := fun θ : 𝒳 c => ty p θ.1) (g := fun θ : 𝒳 c' => ty p θ.1)
        fun τ => (h1 τ).some
      apply Subtype.ext
      rw [← h𝒳 c, ← h𝒳 c', cls_eq]
      exact un_iso p e fun θ => Equiv.ofFiberEquiv_map (f := fun θ : 𝒳 c => ty p θ.1)
        (g := fun θ : 𝒳 c' => ty p θ.1) (fun τ => (h1 τ).some) θ
    have hw : ∀ c, c.1.2.wt ρ = ∏ τ : 𝒯, (ρ ^ τ.1.2.total) ^ (m c τ : ℕ) := by
      intro c
      have h1 : c.1.2.total = ∑ θ : 𝒳 c, (ty p θ.1).2.total := by
        rw [← h𝒳 c, cls_total]
        have h2 : ∀ θ : 𝒳 c, (ty p θ.1).2.total =
            ∑ u : {u | p.G.connectedComponentMk u = θ.1}, (p.col u.1).size := fun θ => cls_total _
        simp only [h2]
        rw [← Fintype.sum_sigma']
        refine (Fintype.sum_bijective (fun x : (Σ θ : 𝒳 c,
          {u | p.G.connectedComponentMk u = θ.1}) => (⟨x.2.1, by
            have : p.G.connectedComponentMk x.2.1 = x.1.1 := x.2.2
            change _ ∈ 𝒳 c
            rw [this]; exact x.1.2⟩ : un p (𝒳 c))) ⟨?_, ?_⟩ _ _ fun _ => rfl).symm
        · rintro ⟨⟨θ, hθ⟩, u, hu⟩ ⟨⟨θ', hθ'⟩, u', hu'⟩ h
          have h3 : u = u' := congrArg Subtype.val h
          subst h3
          have h4 : p.G.connectedComponentMk u = θ := hu
          have h5 : p.G.connectedComponentMk u = θ' := hu'
          subst h4
          subst h5
          rfl
        · rintro ⟨u, hu⟩
          exact ⟨⟨⟨_, hu⟩, u, rfl⟩, rfl⟩
      rw [PCl.wt_eq, h1, ← Finset.prod_pow_eq_pow_sum]
      have h2 : ∀ θ : 𝒳 c, ty p θ.1 ∈ 𝒯 := fun θ => Finset.mem_image_of_mem _ (Finset.mem_univ _)
      rw [← Finset.prod_fiberwise (s := Finset.univ) (g := fun θ : 𝒳 c => (⟨ty p θ.1, h2 θ⟩ : 𝒯))]
      refine Finset.prod_congr rfl fun τ _ => ?_
      rw [Finset.prod_congr rfl (g := fun _ => ρ ^ τ.1.2.total) fun θ hθ => by
        rw [← (Finset.mem_filter.1 hθ).2], Finset.prod_const]
      congr 1
      change _ = Fintype.card {θ : 𝒳 c // ty p θ.1 = τ.1}
      rw [Fintype.card_subtype]
      congr 1
      ext θ
      simp [Subtype.ext_iff]
    calc ∑' c : {c // Sel p c}, c.1.2.wt ρ
        = ∑' c, (fun μ : 𝒯 → Fin (N + 1) => ∏ τ : 𝒯, (ρ ^ τ.1.2.total) ^ (μ τ : ℕ)) (m c) :=
          tsum_congr hw
      _ ≤ ∑' μ : 𝒯 → Fin (N + 1), ∏ τ : 𝒯, (ρ ^ τ.1.2.total) ^ (μ τ : ℕ) :=
          ENNReal.tsum_comp_le_tsum_of_injective hm fun μ : 𝒯 → Fin (N + 1) =>
            ∏ τ : 𝒯, (ρ ^ τ.1.2.total) ^ (μ τ : ℕ)
      _ = ∏ τ : 𝒯, ∑ j : Fin (N + 1), (ρ ^ τ.1.2.total) ^ (j : ℕ) := by
          rw [tsum_fintype, Finset.prod_univ_sum, Fintype.piFinset_univ]
      _ = _ := by
          rw [← Finset.prod_coe_sort 𝒯 fun c =>
            ∑ j ∈ Finset.range (N + 1), (ρ ^ c.2.total) ^ j]
          exact Finset.prod_congr rfl fun τ _ =>
            Fin.sum_univ_eq_sum_range (fun j => (ρ ^ τ.1.2.total) ^ j) (N + 1)

end comps

/-- **[Lemma 8, bound (6)]** -/
theorem selection {𝒢 : GClass} (h : ExpCount 𝒢) {ρ : ℝ≥0∞} (hρ : ρ < 1) (Q : ℕ) :
    ∃ α L : ℝ, 0 < α ∧ α < 1 ∧ 0 ≤ L ∧ ∀ q ≤ Q, ∀ N : ℕ, 1 ≤ N →
      ∀ p : Piece (Col 𝒢) (Fin N) (Fin q), 𝒢.mem p.G →
        ∑' c : {c // Sel p c}, c.1.2.wt ρ ≤ ENNReal.ofReal (Real.exp (L * (N : ℝ) ^ α)) := by
  classical
  obtain ⟨Λ, hΛ2, hΛ⟩ := small_classes h Q
  let s : ℝ := max ρ.toReal (1 / 2)
  have hs1 : s < 1 := max_lt (by
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal hρ.ne_top ENNReal.one_ne_top).2 hρ) (by norm_num)
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hρs : ρ ≤ ENNReal.ofReal s := by
    rw [← ENNReal.ofReal_toReal hρ.ne_top]
    exact ENNReal.ofReal_le_ofReal (le_max_left _ _)
  let B : ℕ := Λ ^ 2
  have hB : 1 < B := by simp only [B]; nlinarith
  have hBr : (1 : ℝ) < B := by exact_mod_cast hB
  have hlB : 0 < Real.log B := Real.log_pos hBr
  let θ : ℝ := -Real.log s / Real.log B
  have hθ : 0 < θ := div_pos (neg_pos.2 (Real.log_neg hs0 hs1)) hlB
  have hsθ : s = (B : ℝ) ^ (-θ) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    have : Real.log B * -θ = Real.log s := by simp only [θ]; field_simp
    rw [this, Real.exp_log hs0]
  let α : ℝ := max (3 / 4) (1 - θ)
  have h1s : 0 < 1 - s := by linarith
  refine ⟨α, 8 + 1 / (1 - s), lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    max_lt (by norm_num) (by linarith), by positivity, fun q hq N hN p hp => ?_⟩
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  let J := Nat.log B N
  have hJ1 : B ^ J ≤ N := Nat.pow_log_le_self _ (by omega)
  have hJ2 : N < B ^ (J + 1) := Nat.lt_pow_succ_log_self hB _
  let y : ℝ := s ^ (J + 1)
  have hy0 : 0 < y := by positivity
  have hys : y ≤ s := by
    calc y ≤ s ^ 1 := pow_le_pow_of_le_one hs0.le hs1.le (by omega)
      _ = s := pow_one _
  have hyN : y ≤ (N : ℝ) ^ (-θ) := by
    have h1 : y = ((B : ℝ) ^ (J + 1)) ^ (-θ) := by
      simp only [y]
      conv_lhs => rw [hsθ]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), mul_comm]
    rw [h1]
    exact Real.rpow_le_rpow_of_nonpos hN0 (by exact_mod_cast hJ2.le) (by linarith)
  let E : ℝ≥0∞ := ENNReal.ofReal (Real.exp (y / (1 - s)))
  have hE1 : 1 ≤ E := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (by positivity))
  obtain ⟨𝒯, h𝒯, hprop, hsum⟩ := sel_le p (ENNReal.ofReal s)
  have hfac : ∀ c ∈ 𝒯, ∑ j ∈ Finset.range (N + 1), (ENNReal.ofReal s ^ c.2.total) ^ j ≤
      if c.2.total ≤ J then ((N + 1 : ℕ) : ℝ≥0∞) else E := by
    intro c hc
    split_ifs with hcJ
    · calc _ ≤ ∑ _j ∈ Finset.range (N + 1), (1 : ℝ≥0∞) := by
            refine Finset.sum_le_sum fun j _ => ?_
            refine pow_le_one' (pow_le_one' ?_ _) _
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal hs1.le
        _ = _ := by simp
    · have h1 : ENNReal.ofReal s ^ c.2.total ≤ ENNReal.ofReal y := by
        rw [← ENNReal.ofReal_pow hs0.le]
        exact ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one hs0.le hs1.le (by omega))
      calc _ ≤ ∑ j ∈ Finset.range (N + 1), ENNReal.ofReal y ^ j := by gcongr
        _ ≤ ∑' j : ℕ, ENNReal.ofReal y ^ j := ENNReal.sum_le_tsum _
        _ = ENNReal.ofReal (1 - y)⁻¹ := by
            rw [ENNReal.tsum_geometric, ENNReal.ofReal_inv_of_pos (by linarith),
              ENNReal.ofReal_sub _ hy0.le, ENNReal.ofReal_one]
        _ ≤ E := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h2 : 0 < 1 - y := by linarith
            calc (1 - y)⁻¹ = y / (1 - y) + 1 := by field_simp; ring
              _ ≤ Real.exp (y / (1 - y)) := Real.add_one_le_exp _
              _ ≤ _ := by gcongr
  have hsmall : ((𝒯.filter fun c => c.2.total ≤ J).card : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h1 := hΛ q hq J (𝒯.filter fun c => c.2.total ≤ J) fun c hc =>
      ⟨(Finset.mem_filter.1 hc).2, (hprop c (Finset.mem_filter.1 hc).1).2 𝒢 hp⟩
    have h2 : ((𝒯.filter fun c => c.2.total ≤ J).card) ^ 2 ≤ N := by
      calc _ ≤ (Λ ^ J) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = B ^ J := by simp only [B]; rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ N := hJ1
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by exact_mod_cast h2)
  have hlog : Real.log (N + 1) ≤ 8 * (N : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 := Real.log_le_rpow_div (x := (N : ℝ) + 1) (ε := 1 / 4) (by positivity) (by norm_num)
    have h2 : ((N : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) := by
      calc ((N : ℝ) + 1) ^ (1 / 4 : ℝ) ≤ (2 * N) ^ (1 / 4 : ℝ) :=
            Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
        _ = 2 ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := Real.mul_rpow (by norm_num) hN0.le
        _ ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) := by
            gcongr
            calc (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one _
    calc _ ≤ _ := h1
      _ ≤ 2 * (N : ℝ) ^ (1 / 4 : ℝ) / (1 / 4) := by gcongr
      _ = _ := by ring
  calc ∑' c : {c // Sel p c}, c.1.2.wt ρ
      ≤ ∑' c : {c // Sel p c}, c.1.2.wt (ENNReal.ofReal s) := by
        refine ENNReal.tsum_le_tsum fun c => ?_
        rw [PCl.wt_eq, PCl.wt_eq]
        gcongr
    _ ≤ _ := hsum
    _ ≤ ∏ c ∈ 𝒯, if c.2.total ≤ J then ((N + 1 : ℕ) : ℝ≥0∞) else E := Finset.prod_le_prod hfac
    _ = ((N + 1 : ℕ) : ℝ≥0∞) ^ (𝒯.filter fun c => c.2.total ≤ J).card *
          E ^ (𝒯.filter fun c => ¬ c.2.total ≤ J).card := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    _ ≤ ENNReal.ofReal (Real.exp (8 * (N : ℝ) ^ (3 / 4 : ℝ))) *
          ENNReal.ofReal (Real.exp (1 / (1 - s) * (N : ℝ) ^ (1 - θ))) := by
        refine mul_le_mul' ?_ ?_
        · rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          push_cast
          rw [← Real.exp_log (show (0 : ℝ) < N + 1 by positivity), ← Real.exp_nat_mul]
          refine Real.exp_le_exp.2 ?_
          have h0 : 0 ≤ Real.log (N + 1) := Real.log_nonneg (by linarith)
          calc _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (8 * (N : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
            _ = 8 * ((N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) := by ring
            _ = _ := by rw [← Real.rpow_add hN0]; norm_num
        · calc _ ≤ E ^ N := pow_le_pow_right₀ hE1 ((Finset.card_filter_le _ _).trans h𝒯)
            _ = ENNReal.ofReal (Real.exp (N * (y / (1 - s)))) := by
                rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_nat_mul]
            _ ≤ _ := by
                refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
                have h2 : (N : ℝ) * (N : ℝ) ^ (-θ) = (N : ℝ) ^ (1 - θ) := by
                  rw [sub_eq_add_neg, Real.rpow_add hN0, Real.rpow_one]
                rw [← h2]
                calc (N : ℝ) * (y / (1 - s)) = 1 / (1 - s) * (N * y) := by ring
                  _ ≤ _ := by gcongr
    _ = ENNReal.ofReal (Real.exp (8 * (N : ℝ) ^ (3 / 4 : ℝ) +
          1 / (1 - s) * (N : ℝ) ^ (1 - θ))) := by
        rw [Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        rw [add_mul]
        have e1 : (N : ℝ) ^ (3 / 4 : ℝ) ≤ (N : ℝ) ^ α :=
          Real.rpow_le_rpow_of_exponent_le hNr (le_max_left _ _)
        have e2 : (N : ℝ) ^ (1 - θ) ≤ (N : ℝ) ^ α :=
          Real.rpow_le_rpow_of_exponent_le hNr (le_max_right _ _)
        gcongr

end BTW

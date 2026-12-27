import BoundedTreewidth.Centre
import BoundedTreewidth.Radius

/-!
# Condition (b): automorphisms without fixed vertices
-/

namespace BTW

open Published
open scoped ENNReal

variable {t : ℕ}

/-- The union of a graph with the representatives of colours. -/
noncomputable abbrev colG {k : ℕ} (J : SimpleGraph (Fin k)) (κ : Fin k → Col (widthClass t)) :
    SimpleGraph (Σ v, Fin ((κ v).out.n + 1)) :=
  attach J (fun v => (κ v).out.n) fun v => (κ v).out.G

/-- A graph written as a decorated block, compatible with the automorphisms that have no fixed
vertex. -/
structure Ctr (t : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) where
  k : ℕ
  J : SimpleGraph (Fin k)
  width : WidthLE J t
  block : IsBlock J
  κ : Fin k → Col (widthClass t)
  Φ : colG J κ ≃g G
  act : ∀ σ : Equiv.Perm (Fin n), Fixes σ G → (∀ v, σ v ≠ v) → ∃ τ : Equiv.Perm (Fin k),
    Fixes τ J ∧ (∀ v, τ v ≠ v) ∧ (∀ v, κ (τ v) = κ v) ∧ ∀ v, Φ (rt _ (τ v)) = σ (Φ (rt _ v))

theorem exists_ctr {n : ℕ} {G : SimpleGraph (Fin n)} (hw : WidthLE G t) (hc : G.Connected)
    (hσ : ∃ σ : Equiv.Perm (Fin n), Fixes σ G ∧ ∀ v, σ v ≠ v) : Nonempty (Ctr t G) := by
  classical
  obtain ⟨σ₀, h1, h2⟩ := hσ
  have hb := hasBig hc h1 h2
  let S : Set (Fin n) := {x | Ker G x}
  have hbl : IsBlock (G.induce S) := ker_block hc h1 h2
  let e : Fin (Nat.card S) ≃ S := (Finite.equivFin S).symm
  have hy := fun v => exists_mrg (𝒢 := widthClass t) (G := G.induce {x | Pend G x (e v)})
    (hw.of_embed (Function.Embedding.subtype _) fun _ _ h => h) (pend_connected hc (e v).2)
    ⟨e v, (e v).2.pend⟩ ⟨e v, (e v).2.pend⟩
  choose y _ Ψ hΨ _ using hy
  let κ : Fin (Nat.card S) → Col (widthClass t) := fun v => Quotient.mk _ (y v).toRG
  have hψ : ∀ v, ∃ ψ : (y v).G ≃g (κ v).out.G, ψ 0 = 0 := fun v =>
    Quotient.exact (Quotient.out_eq (κ v)).symm
  choose ψ hψ using hψ
  let θ : ∀ v, G.induce {x | Pend G x (e v)} ≃g (κ v).out.G := fun v => (Ψ v).trans (ψ v)
  have hθ : ∀ v, θ v ⟨e v, (e v).2.pend⟩ = 0 := fun v => by
    change ψ v (Ψ v _) = 0
    rw [hΨ, hψ]
  have hθ' : ∀ v, ((θ v).symm 0).1 = e v := fun v => by
    rw [← hθ v]; exact congrArg Subtype.val ((θ v).symm_apply_apply _)
  let F : (Σ v, Fin ((κ v).out.n + 1)) → Fin n := fun p => ((θ p.1).symm p.2).1
  have hFp : ∀ p, Pend G (F p) (e p.1) := fun p => ((θ p.1).symm p.2).2
  have hF0 : ∀ v, F (rt _ v) = e v := hθ'
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨v, i⟩ ⟨v', i'⟩ h
      have h3 := hFp ⟨v, i⟩
      rw [h] at h3
      obtain rfl : v = v' := e.injective (Subtype.ext (h3.unique hc (hFp ⟨v', i'⟩)))
      exact congrArg (Sigma.mk v) ((θ v).symm.injective (Subtype.ext h))
    · intro x
      obtain ⟨w, hw⟩ := exists_pend hc hb x
      obtain ⟨v, hv⟩ := e.surjective ⟨w, hw.1⟩
      have hx : Pend G x (e v) := by rw [hv]; exact hw
      exact ⟨⟨v, θ v ⟨x, hx⟩⟩, congrArg Subtype.val ((θ v).symm_apply_apply _)⟩
  let J : SimpleGraph (Fin (Nat.card S)) := (G.induce S).comap e
  let φJ : J ≃g G.induce S := SimpleGraph.Iso.comap e _
  have hadj' : ∀ p q, (colG J κ).Adj p q → G.Adj (F p) (F q) := by
    rintro _ _ (h | h)
    · exact (θ _).symm.map_adj_iff.2 h
    · rename_i a b
      change G.Adj (F (rt _ a)) (F (rt _ b))
      rw [hF0, hF0]; exact h
  have hadj : ∀ p q, G.Adj (F p) (F q) ↔ (colG J κ).Adj p q := by
    rintro ⟨v, i⟩ ⟨v', i'⟩
    constructor
    · intro h
      by_cases hv : v = v'
      · subst hv
        refine attach_fiber.2 ?_
        exact (θ v).symm.map_adj_iff.1 h
      · rcases pend_edge hc h (hFp _) (hFp _) with h3 | ⟨h3, h4⟩
        · exact (hv (e.injective (Subtype.ext h3))).elim
        · have e1 : (⟨v, i⟩ : Σ v, Fin ((κ v).out.n + 1)) = rt _ v :=
            hF.1 (h3.trans (hF0 v).symm)
          have e2 : (⟨v', i'⟩ : Σ v, Fin ((κ v).out.n + 1)) = rt _ v' :=
            hF.1 (h4.trans (hF0 v').symm)
          rw [e1, e2] at h ⊢
          rw [hF0, hF0] at h
          exact attach_rt.2 h
    · exact hadj' _ _
  refine ⟨⟨_, J, (hw.of_embed (φJ.toEquiv.toEmbedding.trans (Function.Embedding.subtype _))
    fun _ _ h => h), isBlock_iso φJ.symm hbl, κ, ⟨Equiv.ofBijective F hF, fun {p q} => hadj p q⟩, ?_⟩⟩
  intro σ hσ hf
  let σS : Equiv.Perm S := σ.subtypeEquiv fun x => (ker_perm hσ).symm
  let τ : Equiv.Perm (Fin (Nat.card S)) := e.trans (σS.trans e.symm)
  have hτ : ∀ v, (e (τ v)).1 = σ (e v) := fun v => by
    change (e (e.symm (σS (e v)))).1 = _
    rw [e.apply_symm_apply]; rfl
  refine ⟨τ, fun x y => ?_, fun v h => ?_, fun v => ?_, fun v => ?_⟩
  · change G.Adj (e (τ x)).1 (e (τ y)).1 ↔ G.Adj (e x) (e y)
    rw [hτ, hτ]; exact hσ _ _
  · exact hf _ ((hτ v).symm.trans (by rw [h]))
  · -- the hanging parts are isomorphic
    let E : {x | Pend G x (e v)} ≃ {x | Pend G x (e (τ v))} := σ.subtypeEquiv fun x => by
      change Pend G x (e v) ↔ Pend G (σ x) (e (τ v))
      rw [hτ, pend_perm hσ]
    let ε : G.induce {x | Pend G x (e v)} ≃g G.induce {x | Pend G x (e (τ v))} :=
      ⟨E, fun {a b} => hσ a.1 b.1⟩
    have h0 : ((Ψ v).symm.trans (ε.trans (Ψ (τ v)))) 0 = 0 := by
      change Ψ (τ v) (ε ((Ψ v).symm 0)) = 0
      rw [← hΨ (τ v)]
      congr 1
      refine Subtype.ext ?_
      change σ ((Ψ v).symm 0).1 = (e (τ v)).1
      rw [hτ, ← hΨ v]
      congr 1
      exact congrArg Subtype.val ((Ψ v).symm_apply_apply _)
    have h1 : (y v).toRG ≈ (y (τ v)).toRG := ⟨_, h0⟩
    exact (Quotient.sound h1).symm
  · change F (rt _ (τ v)) = σ (F (rt _ v))
    rw [hF0, hF0, hτ]

/-- Connected graphs with an automorphism without fixed vertices. -/
abbrev FG (t : ℕ) : Type := Σ n, {p : Equiv.Perm (Fin n) × SimpleGraph (Fin n) //
  widthG t _ p.2 ∧ p.2.Connected ∧ Fixes p.1 p.2 ∧ ∀ v, p.1 v ≠ v}

noncomputable def ctr (a : FG t) : Ctr t a.2.1.2 :=
  (exists_ctr a.2.2.1 a.2.2.2.1 ⟨a.2.1.1, a.2.2.2.2⟩).some

noncomputable def ctrτ (a : FG t) : Equiv.Perm (Fin (ctr a).k) :=
  ((ctr a).act a.2.1.1 a.2.2.2.2.1 a.2.2.2.2.2).choose

theorem ctrτ_spec (a : FG t) : Fixes (ctrτ a) (ctr a).J ∧ (∀ v, ctrτ a v ≠ v) ∧
    (∀ v, (ctr a).κ (ctrτ a v) = (ctr a).κ v) ∧
    ∀ v, (ctr a).Φ (rt _ (ctrτ a v)) = a.2.1.1 ((ctr a).Φ (rt _ v)) :=
  ((ctr a).act a.2.1.1 a.2.2.2.2.1 a.2.2.2.2.2).choose_spec

/-- The decorated block with its vertices renamed. -/
noncomputable def toCB (a : FG t) (π : Equiv.Perm (Fin (ctr a).k)) : CB t (ctr a).k :=
  ⟨⟨(π.symm.trans ((ctrτ a).trans π), (ctr a).J.comap π.symm),
    (ctr a).width.of_embed π.symm.toEmbedding (fun _ _ h => h),
    isBlock_iso (SimpleGraph.Iso.comap π.symm (ctr a).J).symm (ctr a).block, fun x y => by
      change (ctr a).J.Adj (π.symm (π _)) (π.symm (π _)) ↔ _
      rw [π.symm_apply_apply, π.symm_apply_apply]
      exact (ctrτ_spec a).1 _ _⟩,
    fun v => (ctr a).κ (π.symm v), fun v => by
      change (ctr a).κ (π.symm (π _)) = _
      rw [π.symm_apply_apply]
      exact (ctrτ_spec a).2.2.1 _⟩

theorem ctr_card (a : FG t) : ∑ v, ((ctr a).κ v).size = a.1 := by
  have h := Fintype.card_congr (ctr a).Φ.toEquiv
  rw [Fintype.card_sigma, Fintype.card_fin] at h
  simp only [Fintype.card_fin] at h
  exact (Finset.sum_congr rfl fun v _ => (Col.size_out _).symm).trans h

abbrev FP (t : ℕ) : Type := Σ a : FG t, Equiv.Perm (Fin (ctr a).k)

theorem colG_comap {k : ℕ} (J : SimpleGraph (Fin k)) (κ : Fin k → Col (widthClass t))
    (π : Equiv.Perm (Fin k)) (v w : Fin k) (i : Fin ((κ (π.symm v)).out.n + 1))
    (j : Fin ((κ (π.symm w)).out.n + 1)) :
    (colG J κ).Adj ⟨π.symm v, i⟩ ⟨π.symm w, j⟩ ↔
      (colG (J.comap π.symm) fun v => κ (π.symm v)).Adj ⟨v, i⟩ ⟨w, j⟩ := by
  by_cases hvw : v = w
  · subst hvw
    exact (attach_fiber (J := J) (s := fun v => (κ v).out.n) (c := fun v => (κ v).out.G)).trans
      (attach_fiber (J := J.comap π.symm) (s := fun v => (κ (π.symm v)).out.n)
        (c := fun v => (κ (π.symm v)).out.G)).symm
  have key : ∀ (_ : i = 0) (_ : j = 0), (colG J κ).Adj ⟨π.symm v, i⟩ ⟨π.symm w, j⟩ ↔
      (colG (J.comap π.symm) fun v => κ (π.symm v)).Adj ⟨v, i⟩ ⟨w, j⟩ := by
    rintro rfl rfl
    exact (attach_rt (J := J) (s := fun v => (κ v).out.n) (c := fun v => (κ v).out.G)).trans
      (attach_rt (J := J.comap π.symm) (s := fun v => (κ (π.symm v)).out.n)
        (c := fun v => (κ (π.symm v)).out.G)).symm
  constructor
  · intro h
    rcases attach_adj_cases h with h1 | ⟨h1, h2⟩
    · exact (hvw (π.symm.injective h1)).elim
    · exact (key h1 h2).1 h
  · intro h
    rcases attach_adj_cases h with h1 | ⟨h1, h2⟩
    · exact (hvw h1).elim
    · exact (key h1 h2).2 h

/-- What an element of `FP t` and its decorated block have to do with each other. -/
structure Rel (a : FP t) (c : Σ k, CB t k) where
  h : (Σ v, Fin ((c.2.2.1 v).out.n + 1)) ≃ Fin a.1.1
  R : (Σ v, Fin ((c.2.2.1 v).out.n + 1)) → Σ v, Fin (((ctr a.1).κ v).out.n + 1)
  π' : Fin c.1 → Fin (ctr a.1).k
  adj : ∀ p q, a.1.2.1.2.Adj (h p) (h q) ↔ (colG c.2.1.1.2 c.2.2.1).Adj p q
  hR : ∀ p, h p = a.1.2.1.1 ((ctr a.1).Φ (R p))
  hτ : ∀ v, (ctr a.1).Φ (rt _ (π' (c.2.1.1.1 v))) = h (rt _ v)
  R1 : ∀ p, (R p).1 = π' p.1
  R2 : ∀ p, (R p).2.val = p.2.val
  Rs : Function.Surjective R
  hπ : ∀ v, (a.2 (π' v)).val = v.val

theorem exists_rel (a : FP t) (c : Σ k, CB t k) (hc : (⟨_, toCB a.1 a.2⟩ : Σ k, CB t k) = c) :
    Nonempty (Rel a c) := by
  subst hc
  obtain ⟨a, π⟩ := a
  let R : (Σ v, Fin (((ctr a).κ (π.symm v)).out.n + 1)) ≃
      Σ v, Fin (((ctr a).κ v).out.n + 1) :=
    Equiv.sigmaCongrLeft (β := fun v => Fin (((ctr a).κ v).out.n + 1)) π.symm
  have hR : ∀ v i, R ⟨v, i⟩ = ⟨π.symm v, i⟩ := fun v i => rfl
  refine ⟨⟨R.trans ((ctr a).Φ.toEquiv.trans a.2.1.1), R, π.symm, ?_, fun _ => rfl, ?_, fun _ => rfl,
    fun _ => rfl, R.surjective, fun v => congrArg Fin.val (π.apply_symm_apply v)⟩⟩
  · intro p q
    refine (a.2.2.2.2.1 _ _).trans ((ctr a).Φ.map_adj_iff.trans ?_)
    obtain ⟨v, i⟩ := p
    obtain ⟨w, j⟩ := q
    exact colG_comap (ctr a).J (ctr a).κ π v w i j
  · intro v
    change (ctr a).Φ (rt _ (π.symm (π (ctrτ a (π.symm v))))) = a.2.1.1 ((ctr a).Φ (rt _ (π.symm v)))
    rw [π.symm_apply_apply]
    exact (ctrτ_spec a).2.2.2 _

theorem rel_inj {a a' : FP t} {c : Σ k, CB t k} (r : Rel a c) (r' : Rel a' c)
    (h : ∀ p, (r.h p).val = (r'.h p).val) : a = a' := by
  obtain ⟨⟨n, ⟨⟨σ, G⟩, H⟩⟩, π⟩ := a
  obtain ⟨⟨n', ⟨⟨σ', G'⟩, H'⟩⟩, π'⟩ := a'
  obtain rfl : n = n' := by
    have h1 := Fintype.card_congr r.h
    have h2 := Fintype.card_congr r'.h
    rw [Fintype.card_fin] at h1 h2
    exact h1.symm.trans h2
  have h1 : ∀ p, r.h p = r'.h p := fun p => Fin.ext (h p)
  obtain rfl : G = G' := by
    ext x y
    obtain ⟨p, rfl⟩ := r.h.surjective x
    obtain ⟨q, rfl⟩ := r.h.surjective y
    have e1 := r.adj p q
    have e2 := r'.adj p q
    rw [← h1, ← h1] at e2
    exact e1.trans e2.symm
  have h2 : ∀ v, r.π' v = r'.π' v := by
    intro v
    obtain ⟨v, rfl⟩ := (c.2.1.1.1).surjective v
    have e1 := r.hτ v
    have e2 := r'.hτ v
    rw [← h1] at e2
    exact rt_injective ((ctr ⟨n, ⟨(σ, G), H⟩⟩).Φ.injective (e1.trans e2.symm))
  have h3 : ∀ p, r.R p = r'.R p := fun p => by
    have e1 := (r.R1 p).trans ((h2 p.1).trans (r'.R1 p).symm)
    exact sigma_fin_ext (s := fun v => ((ctr ⟨n, ⟨(σ, G), H⟩⟩).κ v).out.n) (congrArg Fin.val e1)
      ((r.R2 p).trans (r'.R2 p).symm)
  obtain rfl : σ = σ' := by
    ext x
    obtain ⟨q, rfl⟩ := (ctr ⟨n, ⟨(σ, G), H⟩⟩).Φ.surjective x
    obtain ⟨p, rfl⟩ := r.Rs q
    have e1 := r.hR p
    have e2 := r'.hR p
    rw [← h1, ← h3] at e2
    exact congrArg Fin.val (e1.symm.trans e2)
  obtain rfl : π = π' := by
    have hs : Function.Surjective r.π' := fun v => by
      obtain ⟨p, hp⟩ := r.Rs (rt _ v)
      exact ⟨p.1, by rw [← r.R1, hp]; rfl⟩
    ext x
    obtain ⟨v, rfl⟩ := hs x
    have e1 := r.hπ v
    have e2 := r'.hπ v
    rw [← h2] at e2
    exact e1.trans e2.symm
  rfl

/-- The series `q` is bounded by the cycle index sum of the blocks with the first variable `0`. -/
theorem q_le (x : ℝ≥0∞) : q (widthG t) x ≤ ∑' k : ℕ, (k.factorial : ℝ≥0∞)⁻¹ *
    ZBk t k fun j => if j = 1 then 0 else Rgf (widthClass t) (x ^ j) := by
  classical
  have f0 : ∀ n : ℕ, (n.factorial : ℝ≥0∞) ≠ 0 := fun n => by exact_mod_cast n.factorial_ne_zero
  have ft : ∀ n : ℕ, (n.factorial : ℝ≥0∞) ≠ ⊤ := fun n => ENNReal.natCast_ne_top _
  -- a fixed vertex gives the factor `0`
  have hzero : ∀ {k : ℕ} (σ : Equiv.Perm (Fin k)) (s : ℕ → ℝ≥0∞) (v : Fin k), σ v = v → s 1 = 0 →
      cyc σ s = 0 := by
    intro k σ s v hv hs
    have : Fintype (Cyc σ) := Fintype.ofFinite _
    rw [cyc_eq]
    refine Finset.prod_eq_zero (Finset.mem_univ (Quotient.mk _ v)) ?_
    have : Nat.card {w : Fin k // (Quotient.mk _ w : Cyc σ) = Quotient.mk _ v} = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨v, rfl⟩⟩⟩
      have key : ∀ w, σ.SameCycle w v → w = v := fun w hw => by
        obtain ⟨i, hi⟩ := hw.symm
        rw [← hi]; exact (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hv i)
      rw [key _ (cyc_mk_eq.1 a.2), key _ (cyc_mk_eq.1 b.2)]
    rw [this, hs]
  let g : FP t → Σ k, CB t k := fun a => ⟨_, toCB a.1 a.2⟩
  let w : (Σ k, CB t k) → ℝ≥0∞ := fun c => if ∀ v, c.2.1.1.1 v ≠ v then
    (c.1.factorial : ℝ≥0∞)⁻¹ * ∏ v, x ^ (c.2.2.1 v).size else 0
  have hw : ∀ a, w (g a) = ((ctr a.1).k.factorial : ℝ≥0∞)⁻¹ * x ^ a.1.1 := by
    rintro ⟨a, π⟩
    have h1 : ∀ v, (g ⟨a, π⟩).2.1.1.1 v ≠ v := fun v h => by
      have h2 : π (ctrτ a (π.symm v)) = v := h
      have h3 : ctrτ a (π.symm v) = π.symm v := by rw [Equiv.eq_symm_apply]; exact h2
      exact (ctrτ_spec a).2.1 _ h3
    refine (ite_eq_left h1).trans ?_
    congr 1
    change ∏ v, x ^ ((ctr a).κ (π.symm v)).size = _
    rw [Equiv.prod_comp π.symm fun v => x ^ ((ctr a).κ v).size, Finset.prod_pow_eq_pow_sum, ctr_card]
  -- the left side
  have hL : q (widthG t) x ≤ ∑' a : FP t, (a.1.1.factorial : ℝ≥0∞)⁻¹ * w (g a) := by
    have e1 : ∑' a : FP t, (a.1.1.factorial : ℝ≥0∞)⁻¹ * w (g a) =
        ∑' a : FG t, (a.1.factorial : ℝ≥0∞)⁻¹ * x ^ a.1 := by
      rw [tsum_congr fun a => by rw [hw a]]
      refine (ENNReal.tsum_sigma' _).trans (tsum_congr fun a => ?_)
      change ∑' _π : Equiv.Perm (Fin (ctr a).k), (a.1.factorial : ℝ≥0∞)⁻¹ *
        (((ctr a).k.factorial : ℝ≥0∞)⁻¹ * x ^ a.1) = _
      rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul]
      calc _ = ((ctr a).k.factorial * ((ctr a).k.factorial : ℝ≥0∞)⁻¹) *
            ((a.1.factorial : ℝ≥0∞)⁻¹ * x ^ a.1) := by ring
        _ = _ := by rw [ENNReal.mul_inv_cancel (f0 _) (ft _), one_mul]
    rw [e1]
    refine le_trans ?_ (ENNReal.tsum_sigma' fun a : FG t => (a.1.factorial : ℝ≥0∞)⁻¹ * x ^ a.1).ge
    refine ENNReal.tsum_le_tsum fun n => ?_
    change _ ≤ ∑' _a : {p : Equiv.Perm (Fin n) × SimpleGraph (Fin n) //
      widthG t _ p.2 ∧ p.2.Connected ∧ Fixes p.1 p.2 ∧ ∀ v, p.1 v ≠ v},
        (n.factorial : ℝ≥0∞)⁻¹ * x ^ n
    rw [ENNReal.tsum_mul_left]
    refine mul_le_mul' le_rfl ?_
    let P := {p : Equiv.Perm (Fin n) × SimpleGraph (Fin n) //
      widthG t _ p.2 ∧ p.2.Connected ∧ Fixes p.1 p.2}
    calc _ ≤ ∑' p : P, (if ∀ v, p.1.1 v ≠ v then x ^ n else 0) := by
          refine ENNReal.tsum_le_tsum fun p => ?_
          split
          · have h1 := cyc_mono p.1.1 (s := fun j => if j = 1 then 0 else x ^ j) (s' := fun _ => 1)
              x (fun j _ => by split <;> simp)
            have h2 : cyc p.1.1 (fun _ => (1 : ℝ≥0∞)) = 1 := finprod_one
            rwa [h2, mul_one, Fintype.card_fin] at h1
          · rename_i h
            push Not at h
            obtain ⟨v, hv⟩ := h
            exact (hzero _ _ v hv (by simp)).le
      _ ≤ _ := by
          rw [← tsum_subtype_eq_of_support_subset (s := {p : P | ∀ v, p.1.1 v ≠ v})]
          · let E : {p : P | ∀ v, p.1.1 v ≠ v} → {p : Equiv.Perm (Fin n) × SimpleGraph (Fin n) //
              widthG t _ p.2 ∧ p.2.Connected ∧ Fixes p.1 p.2 ∧ ∀ v, p.1 v ≠ v} := fun p =>
              ⟨p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2⟩
            have hE : Function.Injective E := fun p p' h =>
              Subtype.ext (Subtype.ext (congrArg Subtype.val h : (E p).1 = (E p').1))
            refine le_trans (ENNReal.tsum_le_tsum fun p => ?_)
              (ENNReal.tsum_comp_le_tsum_of_injective hE fun _ => x ^ n)
            split
            · exact le_rfl
            · exact zero_le
          · intro p hp
            by_contra h
            exact hp (ite_eq_right h)
  refine hL.trans ((tsum_fibre_le g (fun a => (a.1.1.factorial : ℝ≥0∞)⁻¹) w fun a₀ => ?_).trans ?_)
  · -- the fibres
    have hrel : ∀ a : {a // g a = g a₀}, Nonempty (Rel a.1 (g a₀)) := fun a => exists_rel _ _ a.2
    let r := fun a => (hrel a).some
    let r₀ := (exists_rel a₀ (g a₀) rfl).some
    have hn : ∀ a : {a // g a = g a₀}, a.1.1.1 = a₀.1.1 := fun a => by
      have h1 := Fintype.card_congr (r a).h
      have h2 := Fintype.card_congr r₀.h
      rw [Fintype.card_fin] at h1 h2
      exact h1.symm.trans h2
    refine ⟨Equiv.Perm (Fin a₀.1.1), inferInstance, ⟨⟨fun a => r₀.h.symm.trans ((r a).h.trans
      (finCongr (hn a))), fun a a' h => ?_⟩⟩, fun a ha => ?_⟩
    · refine Subtype.ext (rel_inj (r a) (r a') fun p => ?_)
      have := congrArg Fin.val (DFunLike.congr_fun h (r₀.h p))
      simpa using this
    · rw [Fintype.card_perm, Fintype.card_fin, ← hn ⟨a, ha⟩]
      exact (ENNReal.inv_mul_cancel (f0 _) (ft _)).le
  · -- the right side
    refine (ENNReal.tsum_sigma' w).trans_le (ENNReal.tsum_le_tsum fun k => ?_)
    rw [ZBk, ← ENNReal.tsum_mul_left]
    refine (ENNReal.tsum_sigma' fun c : CB t k => w ⟨k, c⟩).trans_le
      (ENNReal.tsum_le_tsum fun p => ?_)
    by_cases hp : ∀ v, p.1.1 v ≠ v
    · have h1 : ∀ κ, w ⟨k, ⟨p, κ⟩⟩ = (k.factorial : ℝ≥0∞)⁻¹ * ∏ v, x ^ (κ.1 v).size := fun κ =>
        ite_eq_left hp
      rw [tsum_congr h1, ENNReal.tsum_mul_left, sum_colour p.1.1 Col.size x]
      refine mul_le_mul' le_rfl (le_of_eq ?_)
      have : Fintype (Cyc p.1.1) := Fintype.ofFinite _
      rw [cyc_eq, cyc_eq]
      refine Finset.prod_congr rfl fun o _ => ?_
      have hne : Nat.card {v : Fin k // (Quotient.mk _ v : Cyc p.1.1) = o} ≠ 1 := by
        intro h
        obtain ⟨v, rfl⟩ := Quotient.exists_rep o
        rw [Nat.card_eq_one_iff_unique] at h
        have h2 : p.1.1.SameCycle (p.1.1 v) v := Equiv.Perm.SameCycle.symm ⟨1, by simp⟩
        exact hp v (congrArg Subtype.val (h.1.elim ⟨p.1.1 v, cyc_mk_eq.2 h2⟩ ⟨v, rfl⟩))
      rw [ite_eq_right hne]; rfl
    · have h1 : ∀ κ, w ⟨k, ⟨p, κ⟩⟩ = 0 := fun κ => ite_eq_right hp
      rw [tsum_congr h1]; simp

end BTW

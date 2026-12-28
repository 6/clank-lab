import MannCounts.Jennings
import MannCounts.FreeDim

/-! # The exact identity for the layers of the dimension series of a free group -/

namespace Mann

open Submodule

section count
variable {k : Type} [Field k] {R : Type} [Ring R] [Algebra k R] {F : Type} [Group F]
variable {ψ : F →* R} (h : Spans k ψ)

/-- Once the adapted family has the right size, it counts the codimension of the filtration. -/
theorem count_filt [Module.Finite k R] {ι : Type} [Fintype ι] {b : ι → R} {wt : ι → ℕ}
    (ad : Adapted h ⊤ b wt) (hc : Fintype.card ι = Module.finrank k R) (n : ℕ) :
    Module.finrank k (R ⧸ filt k ψ n) = Fintype.card {i // wt i < n} := by
  classical
  have h0 : level k b wt 0 = ⊤ := by
    rw [eq_top_iff, ← h, span_le]
    rintro _ ⟨g, rfl⟩
    have := add_mem (ad.grp 0 g trivial (by rw [dimS_zero]; trivial)) ad.one
    rwa [sub_add_cancel] at this
  have hli : LinearIndependent k b := by
    refine linearIndependent_of_top_le_span_of_card_eq_finrank (h0.symm.le.trans ?_) hc
    exact span_mono (Set.image_subset_range _ _)
  have hE : ∀ n, filt k ψ n = level k b wt n := by
    intro n
    refine le_antisymm ?_ ?_
    · induction n with
      | zero => rw [h0]; exact le_top
      | succ n ih =>
        change filt k ψ n * aug k ψ ≤ _
        rw [mul_le]
        intro x hx y hy
        refine ad.mul n 1 x (ih hx) y ?_
        have : aug k ψ ≤ level k b wt 1 := by
          rw [aug, span_le]
          rintro _ ⟨g, rfl⟩
          exact ad.grp 1 g trivial (by rw [dimS_one]; trivial)
        exact this hy
    · rw [level, span_le]
      rintro _ ⟨i, hi, rfl⟩
      exact filt_anti h hi (ad.sub i)
  have h1 : Module.finrank k (level k b wt n) = Fintype.card {i // n ≤ wt i} := by
    have : level k b wt n = span k (Set.range fun i : {i // n ≤ wt i} => b i) := by
      rw [level]; congr 1; ext x; simp
    rw [this]
    exact finrank_span_eq_card (hli.comp _ Subtype.val_injective)
  have h2 := Submodule.finrank_quotient_add_finrank (filt k ψ n)
  rw [hE n, h1, ← hc] at h2
  have h3 := Fintype.card_subtype_compl (fun i => wt i < n)
  have h4 : Fintype.card {i // ¬ wt i < n} = Fintype.card {i // n ≤ wt i} :=
    Fintype.card_congr (Equiv.subtypeEquivRight fun i => not_lt)
  have h5 := Fintype.card_subtype_le (fun i => wt i < n)
  rw [hE n]; omega

end count

variable (p : ℕ) [Fact p.Prime] (d : ℕ)

/-- The dimension series of the free group. -/
noncomputable def D (n : ℕ) : Subgroup (FreeGroup (Fin d)) := dimS (spansF (ZMod p) d) n

instance : CharP (Alg (ZMod p) d) p := charP_of_injective_algebraMap
  (FaithfulSMul.algebraMap_injective (ZMod p) (Alg (ZMod p) d)) p

instance D_normal (n : ℕ) : (D p d n).Normal := dimS_normal _ n

theorem D_index (n : ℕ) : ∃ s, (D p d n).index = p ^ s := by
  have hp : p.Prime := Fact.out
  have hfin : Finite (FreeGroup (Fin d) ⧸ D p d n) := by
    have : Finite (Alg (ZMod p) d ⧸ filt (ZMod p) (psiF (ZMod p) d) n) :=
      Module.finite_of_finite (ZMod p)
    refine Finite.of_injective (β := Alg (ZMod p) d ⧸ filt (ZMod p) (psiF (ZMod p) d) n)
      (fun q => Submodule.Quotient.mk (psiF (ZMod p) d q.out)) ?_
    intro q q' hq
    have h1 := (Submodule.Quotient.eq _).1 hq
    rw [← Quotient.out_eq' q, ← Quotient.out_eq' q']
    refine Quotient.sound' (QuotientGroup.leftRel_apply.2 ?_)
    have h2 := mul_mem_left' (spansF (ZMod p) d) (psiF (ZMod p) d (q.out)⁻¹) (neg_mem h1)
    have e : psiF (ZMod p) d (q.out)⁻¹ * -(psiF (ZMod p) d q.out - psiF (ZMod p) d q'.out) =
        psiF (ZMod p) d ((q.out)⁻¹ * q'.out) - 1 := by
      rw [neg_sub, mul_sub, ← map_mul, ← map_mul]; simp
    rw [e] at h2
    exact h2
  have hP : IsPGroup p (FreeGroup (Fin d) ⧸ D p d n) := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have key : ∀ j, g ^ p ^ j ∈ D p d (p ^ j) := by
      intro j
      induction j with
      | zero => rw [pow_zero, D, dimS_one]; trivial
      | succ j ih => rw [pow_succ, pow_mul, mul_comm]; exact dimS_pow _ p ih
    refine ⟨n, (QuotientGroup.eq_one_iff (g ^ p ^ n)).2 ?_⟩
    exact dimS_anti _ (Nat.lt_pow_self hp.one_lt).le (key n)
  exact hP.exists_card_eq

/-- `log_p |F : D_n|`. -/
noncomputable def S (n : ℕ) : ℕ := (D_index p d n).choose

theorem S_spec (n : ℕ) : (D p d n).index = p ^ S p d n := (D_index p d n).choose_spec

theorem S_mono : Monotone (S p d) := by
  intro m n hmn
  have hp : p.Prime := Fact.out
  have := Subgroup.index_dvd_of_le (dimS_anti (spansF (ZMod p) d) hmn)
  change (D p d m).index ∣ (D p d n).index at this
  rw [S_spec, S_spec] at this
  exact (Nat.pow_dvd_pow_iff_le_right hp.one_lt).1 this

theorem S_one : S p d 1 = 0 := by
  have hp : p.Prime := Fact.out
  have := S_spec p d 1
  rw [D, dimS_one, Subgroup.index_top] at this
  exact Nat.pow_right_injective hp.two_le (by simpa using this.symm)

theorem D_relIndex (n : ℕ) :
    (D p d (n + 1)).relIndex (D p d n) = p ^ (S p d (n + 1) - S p d n) := by
  have hp : p.Prime := Fact.out
  have := Subgroup.relIndex_mul_index (dimS_anti (spansF (ZMod p) d) (Nat.le_succ n))
  change (D p d (n+1)).relIndex (D p d n) * (D p d n).index = (D p d (n+1)).index at this
  rw [S_spec, S_spec] at this
  refine Nat.eq_of_mul_eq_mul_right (pow_pos hp.pos (S p d n)) (this.trans ?_)
  rw [← pow_add, Nat.sub_add_cancel (S_mono p d (Nat.le_succ n))]

/-- **Jennings' identity for the free group**: the enumerator of the layers up to `N` agrees with
`∑ d^n X^n` up to degree `N`. -/
theorem jennings (N n : ℕ) (hn : n ≤ N) :
    (∏ w ∈ Finset.Ico 1 (N + 1), cyc p w ^ (S p d (w + 1) - S p d w)).coeff n = (d : ℤ) ^ n := by
  classical
  have hp : p.Prime := Fact.out
  let K := ZMod p
  let ψ := psiF K d
  have hs : Spans K ψ := spansF K d
  let Q := FreeGroup (Fin d) ⧸ D p d (N + 1)
  have hcQ : Nat.card Q = p ^ S p d (N + 1) := S_spec p d (N + 1)
  have hQ : Finite Q := Nat.finite_of_card_ne_zero (hcQ.trans_ne (pow_ne_zero _ hp.ne_zero))
  let R := MonoidAlgebra K Q
  let π : Alg K d →ₐ[K] R := MonoidAlgebra.mapDomainAlgHom K K (QuotientGroup.mk' (D p d (N + 1)))
  let ψ' : FreeGroup (Fin d) →* R := (π : Alg K d →* R).comp ψ
  have hψ' : ∀ g, ψ' g = MonoidAlgebra.of K Q (g : Q) := by
    intro g
    simp [ψ', π, ψ, psiF, MonoidAlgebra.mapDomainAlgHom]
    rfl
  have hrange : Set.range ψ' = Set.range (MonoidAlgebra.of K Q) := by
    ext x; constructor
    · rintro ⟨g, rfl⟩; exact ⟨g, (hψ' g).symm⟩
    · rintro ⟨q, rfl⟩
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      exact ⟨g, hψ' g⟩
  have hs' : Spans K ψ' := by rw [Spans, hrange]; exact spans_of K Q
  have hπ : Function.Surjective π := by
    rw [← AlgHom.coe_toLinearMap, ← LinearMap.range_eq_top, eq_top_iff, ← hs', span_le]
    rintro _ ⟨g, rfl⟩; exact ⟨ψ g, rfl⟩
  have hker : LinearMap.ker π.toLinearMap ≤ filt K ψ (N + 1) := by
    let s : R →ₗ[K] (Alg K d ⧸ filt K ψ (N + 1)) :=
      (MonoidAlgebra.basis Q K).constr K fun q : Q => (filt K ψ (N + 1)).mkQ (ψ q.out)
    have hcomp : s.comp π.toLinearMap = (filt K ψ (N + 1)).mkQ := by
      apply LinearMap.ext_on_range (v := ψ) hs
      intro g
      have h1 : s (ψ' g) = (filt K ψ (N + 1)).mkQ (ψ (g : Q).out) := by
        have h2 : ψ' g = MonoidAlgebra.basis Q K (g : Q) := by
          rw [hψ', MonoidAlgebra.basis_apply]; rfl
        rw [h2]
        exact (MonoidAlgebra.basis Q K).constr_basis K _ _
      change s (ψ' g) = _
      rw [h1, ← sub_eq_zero, ← map_sub, mkQ_apply, Quotient.mk_eq_zero]
      have h2 : g⁻¹ * (g : Q).out ∈ D p d (N + 1) :=
        QuotientGroup.eq.1 (QuotientGroup.out_eq' (g : Q)).symm
      have h3 : ψ (g : Q).out - ψ g = ψ g * (ψ (g⁻¹ * (g : Q).out) - 1) := by
        rw [mul_sub, ← map_mul]; simp
      rw [h3]
      exact mul_mem_left' hs _ h2
    intro x hx
    rw [← ker_mkQ (filt K ψ (N + 1)), ← hcomp, LinearMap.mem_ker, LinearMap.comp_apply,
      LinearMap.mem_ker.1 hx, map_zero]
  have hmap : ∀ m, filt K ψ' m = (filt K ψ m).map π.toLinearMap := filt_map π hπ
  have hcomap : ∀ m ≤ N + 1, (filt K ψ' m).comap π.toLinearMap = filt K ψ m := by
    intro m hm
    rw [hmap, comap_map_eq, sup_eq_left]
    exact hker.trans (filt_anti hs hm)
  have hD : ∀ m ≤ N + 1, dimS hs' m = D p d m := by
    intro m hm
    ext g
    change ψ' g - 1 ∈ filt K ψ' m ↔ ψ g - 1 ∈ filt K ψ m
    rw [← hcomap m hm, mem_comap]
    simp [ψ']
  have hcodim : ∀ m ≤ N + 1, Module.finrank K (R ⧸ filt K ψ' m) = ∑ j ∈ Finset.range m, d ^ j := by
    intro m hm
    rw [← finrank_filt K d m]
    let f := (filt K ψ' m).mkQ.comp π.toLinearMap
    have hf : Function.Surjective f := (mkQ_surjective _).comp hπ
    have hk : LinearMap.ker f = filt K ψ m := by
      rw [LinearMap.ker_comp, ker_mkQ, hcomap m hm]
    exact ((quotEquivOfEq _ _ hk.symm).trans (f.quotKerEquivOfSurjective hf)).finrank_eq.symm
  have : CharP R p := charP_of_injective_algebraMap (FaithfulSMul.algebraMap_injective K R) p
  have hbot : ∀ x ∈ dimS hs' (N + 1), ψ' x = 1 := by
    intro x hx
    rw [hD _ le_rfl] at hx
    rw [hψ', (QuotientGroup.eq_one_iff x).2 hx, map_one]
  obtain ⟨ι, _, b, wt, ad, hgf⟩ := hasGF_dimS hs' (p := p) (N := N) hbot
    (fun w => S p d (w + 1) - S p d w) (fun w _ hw => by
      rw [hD _ (by omega), hD _ (by omega)]; exact D_relIndex p d w) N le_rfl
  rw [show N + 1 - N = 1 by omega] at hgf ad
  rw [dimS_one] at ad
  have hcard : Fintype.card ι = Module.finrank K R := by
    have h1 := congrArg (Polynomial.eval 1) hgf
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
      Polynomial.eval_prod, cyc, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at h1
    rw [Finset.prod_pow_eq_pow_sum, Finset.sum_Ico_eq_sum_range] at h1
    have h2 : ∀ N, ∑ i ∈ Finset.range (N + 1 - 1), (S p d (1 + i + 1) - S p d (1 + i)) =
        S p d (N + 1) := by
      intro N
      rw [Nat.add_sub_cancel]
      induction N with
      | zero => simp [S_one]
      | succ N ih =>
        rw [Finset.sum_range_succ, ih, show 1 + N + 1 = N + 1 + 1 by ring, add_comm 1 N]
        have := S_mono p d (Nat.le_succ (N + 1))
        simp only [Nat.succ_eq_add_one] at this
        omega
    rw [h2] at h1
    have h3 : Module.finrank K R = Nat.card Q := by
      have := Fintype.ofFinite Q
      rw [(MonoidAlgebra.coeffLinearEquiv K : R ≃ₗ[K] _).finrank_eq, Module.finrank_finsupp_self,
        Nat.card_eq_fintype_card]
    rw [h3, hcQ]
    have h4 : ((Fintype.card ι : ℕ) : ℤ) = ((p ^ S p d (N + 1) : ℕ) : ℤ) := by
      push_cast; simpa using h1
    exact_mod_cast h4
  have : Module.Finite K R := Module.finite_of_finrank_pos (by
    rw [← hcard, Fintype.card_pos_iff]
    by_contra he
    rw [not_nonempty_iff] at he
    have h1 := ad.one
    rw [level, Set.image_eq_empty.2 (Set.eq_empty_of_isEmpty _), span_empty, mem_bot] at h1
    exact one_ne_zero h1)
  have hcount := count_filt hs' ad hcard
  have e1 := (hcount n).symm.trans (hcodim n (by omega))
  have e2 := (hcount (n + 1)).symm.trans (hcodim (n + 1) (by omega))
  rw [Finset.sum_range_succ, ← e1] at e2
  rw [← hgf, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow, Finset.sum_boole]
  simp only [Fintype.card_subtype] at e2
  have e3 : (Finset.univ.filter fun i => wt i < n + 1) =
      (Finset.univ.filter fun i => wt i < n) ∪ (Finset.univ.filter fun i => n = wt i) := by
    ext i; simp; omega
  rw [e3, Finset.card_union_of_disjoint] at e2
  · have : (Finset.univ.filter fun i => n = wt i).card = d ^ n := by omega
    rw [this]; push_cast; rfl
  · rw [Finset.disjoint_filter]; intro i _ h1 h2; omega

end Mann

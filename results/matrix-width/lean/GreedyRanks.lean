import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Greedy rank drops

For every complex `n × n` matrix `A` there is a finite list `ξ` of complex
numbers such that the prefix products `P k = ∏_{i<k} (A - ξ i • 1)` have
ranks `r k` with `r 0 = n`, `r (length) = 0`, strictly positive, weakly
decreasing drops `r k - r (k+1)`, each drop is the largest dimension of an
eigenspace of `A` inside `range (P k)` (attained at `ξ k`), and
`trace A = ∑ ξ k * (r k - r (k+1))`.  A nonscalar `A` needs length ≥ 2.

No Jordan form: greedy choice of the eigenvalue of `A` restricted to the
invariant subspace `range (P k)` with the largest eigenspace, and the trace
step uses `trace (ι ∘ G) = trace (G ∘ ι)` for `G = (A - ξ)|W : W → W'`.
-/

namespace GreedyRanks
open Module

set_option linter.unusedSectionVars false

section Core

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The shifted map `f - z`. -/
noncomputable abbrev sh (f : End ℂ V) (z : ℂ) : End ℂ V := f - z • 1

/-- `W` is `f`-invariant. -/
abbrev Inv (f : End ℂ V) (W : Submodule ℂ V) : Prop := ∀ x ∈ W, f x ∈ W

/-- Dimension of the `z`-eigenspace of `f` inside `W`. -/
noncomputable def g (f : End ℂ V) (W : Submodule ℂ V) (z : ℂ) : ℕ :=
  finrank ℂ (W ⊓ LinearMap.ker (sh f z) : Submodule ℂ V)

theorem sh_apply (f : End ℂ V) (z : ℂ) (x : V) : sh f z x = f x - z • x := by
  simp [sh]

@[simp] theorem restrict_val {f : End ℂ V} {W : Submodule ℂ V} (hW : Inv f W) (x : W) :
    ((f.restrict hW) x : V) = f x := rfl

theorem drop_eq (f : End ℂ V) (W : Submodule ℂ V) (z : ℂ) :
    finrank ℂ W = g f W z + finrank ℂ (W.map (sh f z)) := by
  have h := LinearMap.finrank_range_add_finrank_ker ((sh f z).domRestrict W)
  rw [LinearMap.range_domRestrict, LinearMap.ker_domRestrict] at h
  have hk : finrank ℂ ((LinearMap.ker (sh f z)).comap W.subtype) =
      g f W z := by
    rw [g, ← Submodule.map_comap_subtype, Submodule.finrank_map_subtype_eq]
  omega

theorem inv_map {f : End ℂ V} {W : Submodule ℂ V} (hW : Inv f W) (z : ℂ) :
    Inv f (W.map (sh f z)) := by
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨f y, hW y hy, ?_⟩
  simp [map_sub, map_smul]

theorem map_le {f : End ℂ V} {W : Submodule ℂ V} (hW : Inv f W) (z : ℂ) :
    W.map (sh f z) ≤ W := by
  rintro _ ⟨y, hy, rfl⟩
  rw [sh_apply]
  exact W.sub_mem (hW y hy) (W.smul_mem z hy)

theorem g_mono (f : End ℂ V) {W W' : Submodule ℂ V} (h : W' ≤ W) (z : ℂ) :
    g f W' z ≤ g f W z :=
  Submodule.finrank_mono (inf_le_inf_right _ h)

theorem exists_max (f : End ℂ V) (W : Submodule ℂ V) :
    ∃ z, ∀ η, g f W η ≤ g f W z := by
  have hb : BddAbove (Set.range (g f W)) :=
    ⟨finrank ℂ V, by rintro _ ⟨η, rfl⟩; exact Submodule.finrank_le _⟩
  obtain ⟨z, hz⟩ := Nat.sSup_mem (Set.range_nonempty (g f W)) hb
  exact ⟨z, fun η => hz ▸ le_csSup hb ⟨η, rfl⟩⟩

theorem g_pos {f : End ℂ V} {W : Submodule ℂ V} (hW : Inv f W) (h0 : W ≠ ⊥) :
    ∃ c, 0 < g f W c := by
  have : Nontrivial W := (Submodule.nontrivial_iff_ne_bot).2 h0
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (f.restrict hW)
  obtain ⟨v, hv, hv0⟩ := hc.exists_hasEigenvector
  refine ⟨c, Nat.pos_of_ne_zero fun h => ?_⟩
  rw [g, Submodule.finrank_eq_zero] at h
  have hv' : (v : V) ∈ W ⊓ LinearMap.ker (sh f c) := by
    refine ⟨v.2, ?_⟩
    rw [Module.End.mem_eigenspace_iff] at hv
    have := congrArg Subtype.val hv
    rw [restrict_val, Submodule.coe_smul] at this
    show (v : V) ∈ LinearMap.ker (sh f c)
    rw [LinearMap.mem_ker, sh_apply, this, sub_self]
  rw [h] at hv'
  exact hv0 (Subtype.ext ((Submodule.mem_bot ℂ).1 hv'))

theorem trace_step {f : End ℂ V} {W W' : Submodule ℂ V} (hW : Inv f W)
    (hW' : Inv f W') (hle : W' ≤ W) (z : ℂ) (hm : ∀ x ∈ W, sh f z x ∈ W') :
    LinearMap.trace ℂ W (f.restrict hW) =
      z * finrank ℂ W - z * finrank ℂ W' + LinearMap.trace ℂ W' (f.restrict hW') := by
  let G : W →ₗ[ℂ] W' := (sh f z).restrict hm
  let I : W' →ₗ[ℂ] W := Submodule.inclusion hle
  have h1 : I ∘ₗ G = f.restrict hW - z • LinearMap.id := by
    ext x; simp [G, I]
  have h2 : G ∘ₗ I = f.restrict hW' - z • LinearMap.id := by
    ext x; simp [G, I]
  have h := LinearMap.trace_comp_comm' G I
  rw [h1, h2, map_sub, map_sub, map_smul, map_smul, LinearMap.trace_id,
    LinearMap.trace_id, smul_eq_mul, smul_eq_mul] at h
  linear_combination h

theorem trace_bot {f : End ℂ V} {W : Submodule ℂ V} (hW : Inv f W) (h : W = ⊥) :
    LinearMap.trace ℂ W (f.restrict hW) = 0 := by
  have : f.restrict hW = 0 := by
    ext x
    have hx : (x : V) = 0 := by
      have hx2 : (x : V) ∈ W := x.2
      subst h; exact (Submodule.mem_bot ℂ).1 hx2
    simp [hx]
  rw [this, map_zero]

end Core

section Iter

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
variable (f : End ℂ V)

/-- Image of `W` under the first `k` shifts `f - ξ i`, applied in list order. -/
noncomputable def Wk (W : Submodule ℂ V) (ξ : List ℂ) (k : ℕ) : Submodule ℂ V :=
  (ξ.take k).foldl (fun U z => U.map (sh f z)) W

variable {f}

@[simp] theorem Wk_zero (W : Submodule ℂ V) (ξ : List ℂ) : Wk f W ξ 0 = W := by simp [Wk]
@[simp] theorem Wk_nil (W : Submodule ℂ V) (k : ℕ) : Wk f W [] k = W := by simp [Wk]
@[simp] theorem Wk_cons_succ (W : Submodule ℂ V) (z : ℂ) (ξ : List ℂ) (k : ℕ) :
    Wk f W (z :: ξ) (k + 1) = Wk f (W.map (sh f z)) ξ k := by simp [Wk]

theorem Wk_succ (W : Submodule ℂ V) (ξ : List ℂ) (k : ℕ) (h : k < ξ.length) :
    Wk f W ξ (k + 1) = (Wk f W ξ k).map (sh f ξ[k]) := by
  rw [Wk, Wk, List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem Wk_of_le (W : Submodule ℂ V) (ξ : List ℂ) (k : ℕ) (h : ξ.length ≤ k) :
    Wk f W ξ k = Wk f W ξ ξ.length := by
  simp [Wk, List.take_of_length_le h]

theorem Wk_inv : ∀ {W : Submodule ℂ V}, Inv f W → ∀ (ξ : List ℂ) (k : ℕ), Inv f (Wk f W ξ k)
  | _, hW, [], k => by simpa using hW
  | _, hW, _ :: _, 0 => by simpa using hW
  | _, hW, z :: ξ, k + 1 => by rw [Wk_cons_succ]; exact Wk_inv (inv_map hW z) ξ k

variable (f) in
/-- Greedy data: each step takes an eigenvalue with largest eigenspace in the current
subspace, ending at `⊥`. -/
def Good : Submodule ℂ V → List ℂ → Prop
  | W, [] => W = ⊥
  | W, z :: ξ => W ≠ ⊥ ∧ (∀ η, g f W η ≤ g f W z) ∧ Good (W.map (sh f z)) ξ

theorem exists_good : ∀ (m : ℕ) (W : Submodule ℂ V), finrank ℂ W = m → Inv f W →
    ∃ ξ, Good f W ξ := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro W hm hW
  by_cases h0 : W = ⊥
  · exact ⟨[], h0⟩
  obtain ⟨z, hz⟩ := exists_max f W
  obtain ⟨c, hc⟩ := g_pos hW h0
  have hd := drop_eq f W z
  have hlt : finrank ℂ (W.map (sh f z)) < m := by have := hz c; omega
  obtain ⟨ξ, hξ⟩ := ih _ hlt _ rfl (inv_map hW z)
  exact ⟨z :: ξ, h0, hz, hξ⟩

theorem good_last : ∀ {W : Submodule ℂ V} {ξ : List ℂ}, Good f W ξ → Wk f W ξ ξ.length = ⊥
  | _, [], h => by simpa [Good] using h
  | _, _ :: _, h => by
      rw [List.length_cons, Wk_cons_succ]; exact good_last h.2.2

theorem good_step : ∀ {W : Submodule ℂ V} {ξ : List ℂ}, Good f W ξ → ∀ k (hk : k < ξ.length),
    Wk f W ξ k ≠ ⊥ ∧ ∀ η, g f (Wk f W ξ k) η ≤ g f (Wk f W ξ k) ξ[k]
  | _, [], _, k, hk => absurd hk (by simp)
  | _, _ :: _, h, 0, _ => by simpa using And.intro h.1 h.2.1
  | _, _ :: ξ, h, k + 1, hk => by
      simp only [Wk_cons_succ, List.getElem_cons_succ]
      exact good_step h.2.2 k (by simpa using hk)

variable (f) in
/-- `finrank` of `Wk` (a plain `ℕ`-valued function, so `simp` can rewrite it). -/
noncomputable def dim (W : Submodule ℂ V) (ξ : List ℂ) (k : ℕ) : ℕ := finrank ℂ (Wk f W ξ k)

theorem dim_cons_succ (W : Submodule ℂ V) (z : ℂ) (ξ : List ℂ) (k : ℕ) :
    dim f W (z :: ξ) (k + 1) = dim f (W.map (sh f z)) ξ k := by
  rw [dim, dim, Wk_cons_succ]

theorem dim_zero (W : Submodule ℂ V) (ξ : List ℂ) : dim f W ξ 0 = finrank ℂ W := by
  rw [dim, Wk_zero]

theorem good_trace : ∀ {W : Submodule ℂ V} (hW : Inv f W) {ξ : List ℂ}, Good f W ξ →
    LinearMap.trace ℂ W (f.restrict hW) = ∑ k ∈ Finset.range ξ.length,
      ξ.getD k 0 * ((dim f W ξ k - dim f W ξ (k + 1) : ℕ) : ℂ)
  | _, hW, [], h => by simpa using trace_bot hW h
  | W, hW, z :: ξ, h => by
      rw [List.length_cons, Finset.sum_range_succ']
      simp only [dim_cons_succ, List.getD_cons_succ, List.getD_cons_zero, dim_zero]
      rw [← good_trace (inv_map hW z) h.2.2,
        trace_step hW (inv_map hW z) (map_le hW z) z (fun x hx => ⟨x, hx, rfl⟩)]
      have hd := drop_eq f W z
      rw [Nat.cast_sub (by omega)]
      ring

end Iter

section Matrix

variable {n : ℕ}

/-- Prefix product `∏_{i<k} (A - ξ i • 1)` (list order; the factors commute). -/
noncomputable def pre (A : Matrix (Fin n) (Fin n) ℂ) (ξ : List ℂ) (k : ℕ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ((ξ.take k).map fun z => A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).prod

/-- Rank of the `k`-th prefix product. -/
noncomputable def r (A : Matrix (Fin n) (Fin n) ℂ) (ξ : List ℂ) (k : ℕ) : ℕ :=
  (pre A ξ k).rank

/-- The step-5 rank-drop data for `A`. -/
structure Greedy (A : Matrix (Fin n) (Fin n) ℂ) (ξ : List ℂ) : Prop where
  start : r A ξ 0 = n
  stop : r A ξ ξ.length = 0
  drop_pos : ∀ k, k < ξ.length → r A ξ (k + 1) < r A ξ k
  drop_mono : ∀ k, k + 1 < ξ.length →
    r A ξ (k + 1) - r A ξ (k + 2) ≤ r A ξ k - r A ξ (k + 1)
  drop_eig : ∀ k (hk : k < ξ.length), r A ξ k - r A ξ (k + 1) =
    finrank ℂ ↥(LinearMap.range (pre A ξ k).mulVecLin ⊓
      LinearMap.ker (A - ξ[k] • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin)
  greedy : ∀ k, k < ξ.length → ∀ η : ℂ,
    finrank ℂ ↥(LinearMap.range (pre A ξ k).mulVecLin ⊓
      LinearMap.ker (A - η • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin) ≤
      r A ξ k - r A ξ (k + 1)
  trace : A.trace = ∑ k ∈ Finset.range ξ.length,
    ξ.getD k 0 * ((r A ξ k - r A ξ (k + 1) : ℕ) : ℂ)

theorem mulVecLin_shift (A : Matrix (Fin n) (Fin n) ℂ) (z : ℂ) :
    (A - z • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin = sh (Matrix.toLin' A) z := by
  rw [← Matrix.toLin'_apply', map_sub, map_smul, Matrix.toLin'_one]
  rfl

theorem shift_comm (A : Matrix (Fin n) (Fin n) ℂ) (z w : ℂ) :
    Commute (A - z • (1 : Matrix (Fin n) (Fin n) ℂ)) (A - w • 1) := by
  apply Commute.sub_left <;> apply Commute.sub_right
  · exact Commute.refl A
  · exact (Commute.one_right A).smul_right w
  · exact (Commute.one_left A).smul_left z
  · exact ((Commute.one_left (1 : Matrix (Fin n) (Fin n) ℂ)).smul_left z).smul_right w

theorem range_pre (A : Matrix (Fin n) (Fin n) ℂ) (ξ : List ℂ) (k : ℕ) :
    LinearMap.range (pre A ξ k).mulVecLin = Wk (Matrix.toLin' A) ⊤ ξ k := by
  induction k with
  | zero => simp [pre]
  | succ k ih =>
    by_cases h : k < ξ.length
    · have hp : pre A ξ (k + 1) = (A - ξ[k] • 1) * pre A ξ k := by
        rw [pre, List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some,
          List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
        exact (Commute.list_prod_left _ _ fun x hx => by
          obtain ⟨w, _, rfl⟩ := List.mem_map.1 hx
          exact shift_comm A w ξ[k]).eq
      rw [hp, Matrix.mulVecLin_mul, LinearMap.range_comp, ih, mulVecLin_shift,
        Wk_succ _ _ _ h]
    · have h1 : ξ.length ≤ k := by omega
      rw [pre, List.take_of_length_le (by omega), Wk_of_le _ _ _ (by omega),
        ← Wk_of_le _ _ _ h1, ← ih, pre, List.take_of_length_le h1]

theorem r_eq (A : Matrix (Fin n) (Fin n) ℂ) (ξ : List ℂ) (k : ℕ) :
    r A ξ k = finrank ℂ (Wk (Matrix.toLin' A) ⊤ ξ k) := by
  rw [r, Matrix.rank, range_pre]

theorem exists_greedy (A : Matrix (Fin n) (Fin n) ℂ) : ∃ ξ, Greedy A ξ := by
  set f := Matrix.toLin' A
  have hT : Inv f ⊤ := fun _ _ => Submodule.mem_top
  obtain ⟨ξ, hξ⟩ := exists_good (f := f) _ ⊤ rfl hT
  have hI := Wk_inv hT ξ
  have hd : ∀ k (hk : k < ξ.length), r A ξ k = g f (Wk f ⊤ ξ k) ξ[k] + r A ξ (k + 1) := by
    intro k hk
    rw [r_eq, r_eq, Wk_succ _ _ _ hk]
    exact drop_eq f _ _
  have hsp : ∀ k η, LinearMap.range (pre A ξ k).mulVecLin ⊓
      LinearMap.ker (A - η • (1 : Matrix (Fin n) (Fin n) ℂ)).mulVecLin =
      Wk f ⊤ ξ k ⊓ LinearMap.ker (sh f η) := by
    intro k η; rw [range_pre, mulVecLin_shift]
  refine ⟨ξ, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [r_eq, Wk_zero, finrank_top, Module.finrank_fin_fun]
  · rw [r_eq, good_last hξ, finrank_bot]
  · intro k hk
    obtain ⟨h0, hm⟩ := good_step hξ k hk
    obtain ⟨c, hc⟩ := g_pos (hI k) h0
    have := hd k hk; have := hm c; omega
  · intro k hk
    have h1 := hd k (by omega); have h2 := hd (k + 1) hk
    rw [show k + 1 + 1 = k + 2 from rfl] at h2
    have hle : Wk f ⊤ ξ (k + 1) ≤ Wk f ⊤ ξ k := by
      rw [Wk_succ _ _ _ (by omega)]; exact map_le (hI k) _
    have h3 := g_mono f hle ξ[k + 1]
    have h4 := (good_step hξ k (by omega)).2 ξ[k + 1]
    omega
  · intro k hk
    rw [hsp]; have := hd k hk; unfold g at this; omega
  · intro k hk η
    rw [hsp]; have := hd k hk; have := (good_step hξ k hk).2 η; unfold g at *; omega
  · have ht : LinearMap.trace ℂ _ (f.restrict hT) = LinearMap.trace ℂ _ f := by
      rw [← LinearMap.trace_conj' (f.restrict hT) (Submodule.topEquiv)]
      congr 1
    rw [← Matrix.trace_toLin'_eq, ← ht, good_trace hT hξ]
    simp only [r_eq, dim]
    rfl

/-- A nonscalar matrix needs at least two greedy steps. -/
theorem two_le_length {A : Matrix (Fin n) (Fin n) ℂ} {ξ : List ℂ} (h : Greedy A ξ)
    (hA : ¬ ∃ c : ℂ, A = c • (1 : Matrix (Fin n) (Fin n) ℂ)) : 2 ≤ ξ.length := by
  by_contra hl
  apply hA
  rcases (by omega : ξ.length = 0 ∨ ξ.length = 1) with h0 | h1
  · have hn : n = 0 := by have := h.start; have := h.stop; rw [h0] at *; omega
    subst hn
    exact ⟨0, Matrix.ext fun i => Fin.elim0 i⟩
  · obtain ⟨z, rfl⟩ : ∃ z, ξ = [z] := List.length_eq_one_iff.1 h1
    have hs := h.stop
    rw [r, Matrix.rank, Submodule.finrank_eq_zero, LinearMap.range_eq_bot] at hs
    refine ⟨z, sub_eq_zero.1 ?_⟩
    rw [← Matrix.toLin'_apply', LinearEquiv.map_eq_zero_iff] at hs
    simpa [pre] using hs

end Matrix

end GreedyRanks

#print axioms GreedyRanks.exists_greedy
#print axioms GreedyRanks.two_le_length

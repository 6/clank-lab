import Hurwitz.Count

/-! Lemma 3 of the paper and the correspondence between lines and factorizations, each in one
statement. A line `a` with `S.IsLab a u` has `n` roots with different real parts, and `u` is its
label. `A0` is the set of lines with roots `0, …, n - 1`. -/

open MvPolynomial Complex

namespace CaseFree

namespace Dat

variable {n : ℕ} (S : Dat n) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] (T : (Fin n → ℂ) ≃ₗ[ℂ] V) (hT : ∀ w ∈ S.W, ∀ x, ‖T (w x)‖ = ‖T x‖)
  {h : ℕ} (hh : coxeterNumber S.W = h) (hdh : ∀ i, S.d i ≤ h)
  (hsum : ∑ i, (S.d i - 1) + ∑ j, S.m j = n * h) {D : MvPolynomial (Fin n) ℂ}
  (hD : ∀ x, eval (fun i => eval x (S.f i)) D = eval x S.P)
  (hwt : ∀ (t : ℂ) a, eval (fun i => t ^ S.d i * a i) D =
    t ^ (∑ i, (S.d i - 1) + ∑ j, S.m j) * eval a D)

/-- **Lemma 3.** If the roots of a line have different real parts, its label is a factorization of
`c`: the entries are reflections in `W`, and their product is `c`. -/
theorem label_factorization {a : Fin n → ℂ} {u : List (V ≃ₗᵢ[ℂ] V)}
    (hu : (S.mkInv T hT hh hdh hsum hD hwt).IsLab a u) :
    ∃ σ : List S.W, σ.map (toIso T hT) = u ∧ IsFactorization S.W S.c (σ.map S.W.subtype) := by
  set I : Inv V := S.mkInv T hT hh hdh hsum hD hwt with hI
  obtain ⟨σ, hσ⟩ : ∃ σ : List S.W, σ.map (toIso T hT) = u := by
    have h2 : u ∈ Set.range (List.map (toIso T hT)) := by
      rw [Set.range_list_map]; exact hu.mem
    exact h2
  refine ⟨σ, hσ, ?_⟩
  have hσlen : (σ.map S.W.subtype).length = n := by
    have := hu.len; rw [← hσ, List.length_map] at this
    rw [List.length_map]; exact this
  have hσprod : (σ.map S.W.subtype).prod = S.c := by
    have h2 := hu.prod_eq
    rw [← hσ, ← map_list_prod] at h2
    have h3 : σ.prod = ⟨S.c, S.hc⟩ := toIso_injective T hT h2
    rw [← map_list_prod, h3]; rfl
  refine ⟨hσlen, fun s hs => ⟨by obtain ⟨w, -, rfl⟩ := List.mem_map.1 hs; exact w.2,
    refl_of_prod S hσlen (fun s hs => ?_) hσprod s hs⟩, hσprod⟩
  obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hs
  obtain ⟨l, hl, hwl⟩ := List.getElem_of_mem hw
  have hln : l < n := by have := hσlen; rw [List.length_map] at this; omega
  obtain ⟨e, he, hr, hlab⟩ := hu.ex
  have hinj : Function.Injective e := fun i j hij => by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · exact absurd (he _ _ h1) (by rw [hij]; exact lt_irrefl _)
    · exact absurd (he _ _ h1) (by rw [hij]; exact lt_irrefl _)
  obtain ⟨hU, -⟩ := I.mem_U_of_roots hinj fun i => (hr _).2 ⟨i, rfl⟩
  obtain ⟨y, hy, hfix⟩ := Inv.label_fix (S := I) he hr hu.take_mem hlab ⟨l, hln⟩
  have h4 : toIso T hT w y = y := by
    have h5 : (u.take (l + 1)).prod = (u.take l).prod * toIso T hT w := by
      have hl' : l < u.length := by rw [← hσ, List.length_map]; exact hl
      rw [List.prod_take_succ _ _ hl']
      congr 1
      simp only [← hσ, List.getElem_map, hwl]
    have h6 : (u.take l).prod y = (u.take (l + 1)).prod y := hfix
    rw [h5] at h6
    exact ((u.take l).prod.injective h6).symm
  have h5 : (w : GLn n) (T.symm y) = T.symm y := by
    rw [toIso_apply] at h4
    exact T.injective (by rw [h4, T.apply_symm_apply])
  refine S.fixed_of_simple hD (a := a) (b := I.b) (z₀ := e ⟨l, hln⟩) (p := I.pol a) (fun z => ?_) hU
    (y := T.symm y) (fun i => ?_) w.2 h5
  · exact I.eval_pol a z
  · exact congrFun hy i

/-- **Lines and factorizations.** Every line with roots `0, …, n - 1` has exactly one label, and it
is a factorization of `c`. Every factorization is the label of exactly one such line. -/
theorem lines_factorizations :
    (∀ a ∈ (S.mkInv T hT hh hdh hsum hD hwt).A0, ∃! σ : List S.W,
      (S.mkInv T hT hh hdh hsum hD hwt).IsLab a (σ.map (toIso T hT)) ∧
        IsFactorization S.W S.c (σ.map S.W.subtype)) ∧
    ∀ σ : List S.W, IsFactorization S.W S.c (σ.map S.W.subtype) →
      ∃! a, a ∈ (S.mkInv T hT hh hdh hsum hD hwt).A0 ∧
        (S.mkInv T hT hh hdh hsum hD hwt).IsLab a (σ.map (toIso T hT)) := by
  set I : Inv V := S.mkInv T hT hh hdh hsum hD hwt with hI
  have hinj : Function.Injective fun i : Fin I.n => (i.val : ℂ) := fun i j h =>
    Fin.ext (by exact_mod_cast (show (i.val : ℂ) = (j.val : ℂ) from h))
  have hroot : ∀ a ∈ I.A0, ∀ z, ¬ I.Reg (I.pt a z) ↔ ∃ i : Fin I.n, z = (i.val : ℂ) :=
    fun a ha z => ⟨(I.mem_U_of_roots hinj ha).2 z, by rintro ⟨i, rfl⟩; exact ha i⟩
  refine ⟨fun a ha => ?_, fun σ hσ => ?_⟩
  · obtain ⟨u, hu⟩ := Inv.exists_isLab (I.mem_U_of_roots hinj ha).1
      (fun i j hij => by simp only [natCast_re]; exact_mod_cast hij) (hroot a ha)
    obtain ⟨σ, hσ, hf⟩ := S.label_factorization T hT hh hdh hsum hD hwt hu
    refine ⟨σ, ⟨by rw [hσ]; exact hu, hf⟩, fun σ' h' => ?_⟩
    exact List.map_injective_iff.2 (toIso_injective T hT) (by rw [hσ]; exact h'.1.unique hu)
  · obtain ⟨a, -, hl, hr⟩ := Inv.fact_line (S := I) (u := σ.map (toIso T hT))
      (by have := hσ.length; rw [List.length_map] at this ⊢; exact this) (fun g hg => by
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hg
        exact ⟨⟨w, rfl⟩, S.refl_iso T hT (hσ.refl _ (List.mem_map.2 ⟨w, hw, rfl⟩)).2⟩) (by
        rw [← map_list_prod]
        change _ = toIso T hT ⟨S.c, S.hc⟩
        congr 1
        refine Subtype.ext ?_
        have h3 := hσ.prod
        rw [← map_list_prod] at h3
        exact h3)
    refine ⟨a, ⟨hr, hl⟩, fun a' h' => ?_⟩
    exact h'.2.inj hl fun z => not_iff_not.1 ((hroot a' h'.1 z).trans (hroot a hr z).symm)

end Dat

end CaseFree

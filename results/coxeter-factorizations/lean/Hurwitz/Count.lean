import Hurwitz.Main
import Hurwitz.Lines
import Hurwitz.Corank

/-! The number of reduced reflection factorizations of a Coxeter element. -/

open MvPolynomial Complex

namespace CaseFree

variable {n : ℕ}

/-- A product of reflections and identities. -/
lemma refl_of_prod (S : Dat n) {t : List (GLn n)} (hlen : t.length = n)
    (h : ∀ s ∈ t, n ≤ Module.finrank ℂ (fixedSpace s) + 1) (hp : t.prod = S.c) :
    ∀ s ∈ t, IsReflection s := by
  classical
  have key : ∀ s ∈ t, s ≠ 1 → IsReflection s := by
    intro s hs hs1
    have h1 := h s hs
    have h2 : Module.finrank ℂ (fixedSpace s) < n := by
      by_contra h3
      have h4 : fixedSpace s = ⊤ := Submodule.eq_top_of_finrank_eq (by
        rw [Module.finrank_fin_fun]
        refine le_antisymm ?_ (not_lt.1 h3)
        have := Submodule.finrank_le (fixedSpace s)
        rwa [Module.finrank_fin_fun] at this)
      refine hs1 (LinearEquiv.ext fun x => ?_)
      have h5 : x ∈ fixedSpace s := h4 ▸ Submodule.mem_top
      exact sub_eq_zero.1 h5
    change _ + 1 = n; omega
  have hf : (t.filter fun s => s ≠ 1).prod = S.c := by
    rw [← hp]
    clear hlen h key hp
    induction t with
    | nil => rfl
    | cons s t ih =>
      by_cases hs : s = 1
      · subst hs; simpa using ih
      · rw [List.filter_cons_of_pos (by simpa using hs), List.prod_cons, List.prod_cons, ih]
  have h1 := S.length_ge (t := t.filter fun s => s ≠ 1) (fun s hs => by
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hs
    exact key s h1 (by simpa using h2)) hf
  have h2 : (t.filter fun s => s ≠ 1) = t :=
    List.filter_sublist.eq_of_length_le (by omega)
  intro s hs
  rw [← h2] at hs
  exact key s (List.mem_filter.1 hs).1 (by simpa using (List.mem_filter.1 hs).2)

/-- **The number of factorizations**, for the data of one group. -/
theorem Dat.count (S : Dat n) : ∃ h : ℕ, coxeterNumber S.W = h ∧ 0 < h ∧
    Nat.card {t // IsFactorization S.W S.c t} * Nat.card S.W = n.factorial * h ^ n := by
  classical
  have := S.refl.finite
  obtain ⟨V, i1, i2, T, hT⟩ := exists_unitary S.W
  have i3 : FiniteDimensional ℂ V := T.finiteDimensional
  obtain ⟨h, hh, hdh, hsum⟩ := S.exists_h
  obtain ⟨D, hD, hwt⟩ := S.exists_disc
  let I : Inv V := S.mkInv T hT hh hdh hsum hD hwt
  refine ⟨h, hh, I.hpos, ?_⟩
  have hp : ∀ (x : Fin n → ℂ) (i : Fin n), I.f (T x) i = eval x (S.f i) := fun x i => by
    change eval (T.symm (T x)) (S.f i) = _
    rw [T.symm_apply_apply]
  have h1 : Nat.card I.A0 * Nat.card I.W = n.factorial * h ^ n :=
    I.card_lines (T := T) (p := S.f) hp S.hom
  have hW : Nat.card I.W = Nat.card S.W :=
    (Nat.card_congr (MonoidHom.ofInjective (toIso_injective T hT)).toEquiv).symm
  rw [hW] at h1
  rw [← h1]
  congr 1
  -- lists in the group, and their images
  have lift : ∀ t : List (GLn n), IsFactorization S.W S.c t →
      ∃ τ : List S.W, τ.map S.W.subtype = t := fun t ht =>
    ⟨t.attachWith _ fun s hs => (ht.refl s hs).1, by simp⟩
  choose! τ hτ using lift
  -- the line of a factorization
  have hline : ∀ t, IsFactorization S.W S.c t →
      ∃ a : Fin I.n → ℂ, a ∈ I.A0 ∧ I.IsLab a ((τ t).map (toIso T hT)) := by
    intro t ht
    have hlen : ((τ t).map (toIso T hT)).length = I.n := by
      have h2 := ht.length
      rw [← hτ t ht, List.length_map] at h2
      rw [List.length_map]; exact h2
    obtain ⟨a, -, hl, hr⟩ := Inv.fact_line (S := I) hlen (fun g hg => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hg
      have hr := ht.refl (w : GLn n) (by rw [← hτ t ht]; exact List.mem_map.2 ⟨w, hw, rfl⟩)
      exact ⟨⟨w, rfl⟩, S.refl_iso T hT hr.2⟩) (by
        rw [← map_list_prod]
        change _ = toIso T hT ⟨S.c, S.hc⟩
        congr 1
        refine Subtype.ext ?_
        have h3 := ht.prod
        rw [← hτ t ht, ← map_list_prod] at h3
        exact h3)
    exact ⟨a, hr, hl⟩
  choose! a ha hla using hline
  refine Nat.card_congr (Equiv.ofBijective (fun t : {t // IsFactorization S.W S.c t} =>
    (⟨a t.1, ha t.1 t.2⟩ : I.A0)) ⟨?_, ?_⟩)
  · rintro ⟨t, ht⟩ ⟨t', ht'⟩ heq
    have h2 : a t = a t' := congrArg Subtype.val heq
    have h3 := hla t ht
    rw [h2] at h3
    have h4 := List.map_injective_iff.2 (toIso_injective T hT) (h3.unique (hla t' ht'))
    exact Subtype.ext (by change t = t'; rw [← hτ t ht, ← hτ t' ht', h4])
  · rintro ⟨a₀, ha₀⟩
    -- the labels of the line
    have hinj : Function.Injective fun i : Fin I.n => (i.val : ℂ) := fun i j h =>
      Fin.ext (by exact_mod_cast (show (i.val : ℂ) = (j.val : ℂ) from h))
    obtain ⟨hU, hall⟩ := I.mem_U_of_roots hinj ha₀
    have hroot : ∀ z, ¬ I.Reg (I.pt a₀ z) ↔ ∃ i : Fin I.n, z = (i.val : ℂ) := fun z =>
      ⟨hall z, by rintro ⟨i, rfl⟩; exact ha₀ i⟩
    have hmono : ∀ i j : Fin I.n, i < j → ((i.val : ℂ)).re < ((j.val : ℂ)).re := fun i j hij => by
      simp only [natCast_re]; exact_mod_cast hij
    obtain ⟨u, hu⟩ := Inv.exists_isLab hU hmono hroot
    -- as a list in the group
    obtain ⟨σ, hσ⟩ : ∃ σ : List S.W, σ.map (toIso T hT) = u := by
      have h2 : u ∈ Set.range (List.map (toIso T hT)) := by
        rw [Set.range_list_map]; exact hu.mem
      exact h2
    have hσlen : (σ.map S.W.subtype).length = n := by
      have := hu.len; rw [← hσ, List.length_map] at this
      rw [List.length_map]; exact this
    have hσprod : (σ.map S.W.subtype).prod = S.c := by
      have h2 := hu.prod_eq
      rw [← hσ, ← map_list_prod] at h2
      have h3 : σ.prod = ⟨S.c, S.hc⟩ := toIso_injective T hT h2
      rw [← map_list_prod, h3]; rfl
    have hfact : IsFactorization S.W S.c (σ.map S.W.subtype) := by
      refine ⟨hσlen, fun s hs => ?_, hσprod⟩
      refine ⟨by obtain ⟨w, -, rfl⟩ := List.mem_map.1 hs; exact w.2,
        refl_of_prod S hσlen (fun s hs => ?_) hσprod s hs⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hs
      obtain ⟨l, hl, hwl⟩ := List.getElem_of_mem hw
      have hln : l < n := by have := hσlen; rw [List.length_map] at this; omega
      obtain ⟨e, he, hr, hlab⟩ := hu.ex
      obtain rfl : e = fun i : Fin I.n => (i.val : ℂ) :=
        Inv.sorted_eq he hmono fun z => (hr z).symm.trans (hroot z)
      obtain ⟨y, hy, hfix⟩ := Inv.label_fix (S := I) he hr hu.take_mem hlab ⟨l, hln⟩
      -- the label fixes `y`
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
      refine S.fixed_of_simple hD (a := a₀) (b := I.b) (z₀ := (l : ℂ)) (p := I.pol a₀) (fun z => ?_) hU
        (y := T.symm y) (fun i => ?_) w.2 h5
      · rw [I.eval_pol]; rfl
      · exact congrFun hy i
    refine ⟨⟨_, hfact⟩, Subtype.ext ?_⟩
    have h2 := hla _ hfact
    have h3 : τ (σ.map S.W.subtype) = σ :=
      List.map_injective_iff.2 Subtype.val_injective (hτ _ hfact)
    rw [h3, hσ] at h2
    refine h2.inj hu fun z => ?_
    have h4 : (∀ z, ¬ I.Reg (I.pt (a (σ.map S.W.subtype)) z) ↔ ∃ i : Fin I.n, z = (i.val : ℂ)) :=
      fun z => ⟨(I.mem_U_of_roots hinj (ha _ hfact)).2 z, by rintro ⟨i, rfl⟩; exact ha _ hfact i⟩
    exact not_iff_not.1 ((h4 z).trans (hroot z).symm)

/-- The count, with the existence of a factorization. -/
def CountStatement : Prop :=
  ∀ (n : ℕ) (W : Subgroup (GLn n)) (c : GLn n), 0 < n → IsReflectionGroup W → Irreducible W →
    W ≠ ⊥ → IsCoxeterElement W c →
    {t | IsFactorization W c t}.Finite ∧ {t | IsFactorization W c t}.Nonempty ∧
    ({t | IsFactorization W c t}.ncard : ℝ) = n.factorial * coxeterNumber W ^ n / Nat.card W

/-- **The count.** Given the two classical theorems, a Coxeter element has exactly
`n! hⁿ / |W|` factorizations into `n` reflections. -/
theorem count (h₁ : BasicInvariants) (h₂ : BasicFields) : CountStatement := by
  intro n W c hn hW hirr hne hc
  obtain ⟨f, d, hom, dpos, ai, gen, prodd, sumd, jac⟩ := h₁ n W hW
  obtain ⟨X, m, Xhom, Xeq, summ, detX⟩ := h₂ n W hW
  obtain ⟨hcW, v, reg, hcv⟩ := hc
  let S : Dat n :=
    { W := W, npos := hn, refl := hW, irr := hirr, ne := hne, f := f, d := d, hom := hom,
      dpos := dpos, ai := ai, gen := gen, prodd := prodd, sumd := sumd, jac := jac, X := X,
      m := m, Xhom := Xhom, Xeq := Xeq, summ := summ, detX := detX, c := c, hc := hcW, v := v,
      reg := reg, hcv := hcv }
  have := hW.finite
  obtain ⟨h, hh, hpos, hcard⟩ := S.count
  have hcard' : {t | IsFactorization W c t}.ncard * Nat.card W = n.factorial * h ^ n := hcard
  have h0 : 0 < {t | IsFactorization W c t}.ncard := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    rw [h0, zero_mul] at hcard'
    exact (Nat.mul_pos n.factorial_pos (pow_pos hpos n)).ne hcard'
  refine ⟨Set.finite_of_ncard_pos h0, Set.nonempty_of_ncard_ne_zero h0.ne', ?_⟩
  have hWpos : (0 : ℝ) < Nat.card W := by exact_mod_cast Nat.card_pos
  have hh' : coxeterNumber W = h := hh
  rw [eq_div_iff hWpos.ne', hh']
  exact_mod_cast hcard'

end CaseFree

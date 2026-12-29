import Et0l.Slots

/-! # Few disjoint wide factors of equal value -/

namespace Et0l

/-- a bound for the ranks in the tree of height `H` -/
def lmax (H : ℕ) : ℕ := 4 * 2 ^ H

theorem rk_le {H : ℕ} {v : Vtx} (hv : v.length ≤ H) : rk H v ≤ lmax H := by
  have h1 := (ipos_near (H := H) (v := []) (l := v) (by simpa using hv)).1
  have h3 : (0 : ℤ) < 2 ^ (H - (v ++ []).length) := by positivity
  simp only [List.append_nil, List.length_nil, ipos, Nat.sub_zero] at h1 h3
  have h4 : (ipos H v).toNat ≤ 2 * 2 ^ H := by
    rw [Int.toNat_le]; push_cast; linarith
  unfold rk lmax
  rw [ite_eq_left hv]; omega

theorem tail_le {H : ℕ} {c : Vtx} (hc : IsEdge H c) : c.tail.length ≤ H := by
  have := hc.2; simp; omega

theorem vtx_le {H : ℕ} {p : Port} (hp : IsEdge H p.1) : p.vtx.length ≤ H := by
  unfold Port.vtx; split_ifs
  exacts [hp.2, tail_le hp]

/-- Two different vertices are separated by an edge. -/
theorem exists_sep {H : ℕ} {v w : Vtx} (hv : v.length ≤ H) (hw : w.length ≤ H) (h : v ≠ w) :
    ∃ f, IsEdge H f ∧ ¬ (f <:+ v ↔ f <:+ w) := by
  by_cases h1 : v <:+ w
  · refine ⟨w, ⟨?_, hw⟩, fun h2 => ?_⟩
    · rintro rfl; exact h (List.suffix_nil.1 h1)
    · exact h (h1.eq_of_length_le (h2.2 List.suffix_rfl).length_le)
  · refine ⟨v, ⟨?_, hv⟩, fun h2 => h1 (h2.1 List.suffix_rfl)⟩
    rintro rfl; exact h1 List.nil_suffix

variable {A V G : Type*} [Group G] {φ : A → G} {H P : ℕ} {F : Families φ H P (rk H)}
  {n : ℕ} {x : Port → Fin (n ^ P)}

/-- a product of terms of the listed ports, with the bounds of stage `j` -/
structure Rep (F : Families φ H P (rk H)) (n j : ℕ) (c c' : Vtx) (ps : List Port) (z : G) :
    Prop where
  mem : ∀ p ∈ ps, IsEdge H p.1 ∧ rk H p.vtx ≤ j
  nodup : ps.Nodup
  ne : ps ≠ []
  len : ps.length ≤ 2
  edge : ∀ p ∈ ps, p.1 = c ∨ p.1 = c'
  prod : IsProd φ (fun p => {t | ∃ k, ∃ i ≤ n, ∃ i' ≤ n, t = (F.U p n k i)⁻¹ * F.U p n k i'})
    (2 * F.R j) ps z

theorem IsProd.mono {tm : Port → Set G} {ρ ρ' : ℕ} (h : ρ ≤ ρ') : ∀ {ps : List Port} {z : G},
    IsProd φ tm ρ ps z → IsProd φ tm ρ' ps z
  | [], _, h1 => h1
  | [_], _, ⟨b₀, b₁, t, h1, h2, h3⟩ => ⟨b₀, b₁, t, h1.trans h, h2.trans h, h3⟩
  | [_, _], _, ⟨b₀, b₁, b₂, t, t', h1, h2, h3, h4⟩ =>
      ⟨b₀, b₁, b₂, t, t', h1.trans h, h2.trans h, h3.trans h, h4⟩
  | _ :: _ :: _ :: _, _, h1 => h1

theorem Rep.mono {j j' : ℕ} (h : j ≤ j') {c c' : Vtx} {ps : List Port} {z : G}
    (hr : Rep F n j c c' ps z) : Rep F n j' c c' ps z :=
  ⟨fun p hp => ⟨(hr.mem p hp).1, (hr.mem p hp).2.trans h⟩, hr.nodup, hr.ne, hr.len, hr.edge,
    hr.prod.mono (Nat.mul_le_mul_left 2 (F.R_mono h))⟩

/-- Two described points at one vertex or on one edge give a product. -/
theorem rep_of_desc (hφ : IsSymmGen φ) {j : ℕ} {p q : Port} (hp : IsEdge H p.1) (hq : IsEdge H q.1)
    (hpj : rk H p.vtx ≤ j) (hqj : rk H q.vtx ≤ j) (h : p.vtx = q.vtx ∨ p.1 = q.1) {m m' : ℕ}
    (hm : m ≤ n) (hm' : m' ≤ n) {b b' : G} (hb : wlen φ b ≤ F.R j) (hb' : wlen φ b' ≤ F.R j) :
    ∃ ps, Rep F n j p.1 q.1 ps ((F.half n x p m b)⁻¹ * F.half n x q m' b') := by
  have hbi : wlen φ b⁻¹ ≤ 2 * F.R j := by rw [wlen_inv hφ]; omega
  have hb2 : wlen φ b' ≤ 2 * F.R j := by omega
  have hone : wlen φ (1 : G) ≤ 2 * F.R j := by rw [wlen_one]; omega
  by_cases e : p = q
  · subst e
    refine ⟨[p], by simp [hp, hpj], by simp, by simp, by simp, by simp, b⁻¹, b', _, hbi, hb2,
      ⟨x p, m, hm, m', hm', rfl⟩, ?_⟩
    unfold Families.half; group
  · by_cases hv : p.vtx = q.vtx
    · refine ⟨[p, q], ?_, by simpa using e, by simp, by simp, by simp, b⁻¹, (F.a p)⁻¹ * F.a q, b',
        _, _, hbi, ?_, hb2, ⟨x p, m, hm, 0, by omega, rfl⟩, ⟨x q, 0, by omega, m', hm', rfl⟩, ?_⟩
      · simp [hp, hpj, hq, hqj]
      · have h1 := wlen_mul hφ (F.a p)⁻¹ (F.a q)
        rw [wlen_inv hφ] at h1
        have h2 := (F.a_le p hp).trans (F.R_mono hpj)
        have h3 := (F.a_le q hq).trans (F.R_mono hqj)
        omega
      · unfold Families.half
        rw [hv, F.U_zero, F.U_zero]; group
    · have he : p.1 = q.1 := h.resolve_left hv
      obtain ⟨c, s⟩ := p
      obtain ⟨c', s'⟩ := q
      simp only at he; subst he
      obtain ⟨d, v, rfl⟩ := List.exists_cons_of_ne_nil hp.1
      refine ⟨[(d :: v, s), (d :: v, s')], ?_, by simpa using e, by simp, by simp, by simp,
        b⁻¹, 1, b', _, _, hbi, hone, hb2, ⟨x (d :: v, s), m, hm, n, le_rfl, rfl⟩,
        ⟨x (d :: v, s'), n, le_rfl, m', hm', rfl⟩, ?_⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false]
        rintro p (rfl | rfl)
        exacts [⟨hp, hpj⟩, ⟨hq, hqj⟩]
      · unfold Families.half
        cases s <;> cases s' <;>
          first
          | exact absurd rfl e
          | (simp only [Port.vtx, ite_true, Bool.false_eq_true, ite_false, List.tail_cons,
              Families.origin, Families.g]
             group)

section Main
variable {τ : Tour F n x} {t : ℕ}

/-- a finite set of disjoint wide factors with the value `z` -/
structure Fam (τ : Tour F n x) (z : G) (S : Finset (ℕ × ℕ)) : Prop where
  le : ∀ I ∈ S, I.2 ≤ τ.word.length
  wide : ∀ I ∈ S, τ.Wide I.1 I.2
  val : ∀ I ∈ S, (τ.PT I.1)⁻¹ * τ.PT I.2 = z
  disj : ∀ I ∈ S, ∀ J ∈ S, I ≠ J → I.2 ≤ J.1 ∨ J.2 ≤ I.1

/-- first slot -/
abbrev fs (τ : Tour F n x) (I : ℕ × ℕ) : ℕ := τ.so I.1
/-- last slot -/
abbrev ls (τ : Tour F n x) (I : ℕ × ℕ) : ℕ := τ.so (I.2 - 1)

variable {z : G} {S : Finset (ℕ × ℕ)}

theorem Fam.sep (hS : Fam τ z S) {I J : ℕ × ℕ} (hI : I ∈ S) (hJ : J ∈ S) (h : I ≠ J) :
    ls τ I ≤ fs τ J ∨ ls τ J ≤ fs τ I :=
  (hS.disj I hI J hJ h).imp Tour.so_disj Tour.so_disj

theorem Fam.two (hS : Fam τ z S) {I : ℕ × ℕ} (hI : I ∈ S) : fs τ I + 2 ≤ ls τ I := hS.wide I hI

theorem Fam.ls_lt (hS : Fam τ z S) {I : ℕ × ℕ} (hI : I ∈ S) : ls τ I < nn τ.o H := by
  have h1 := (hS.wide I hI).lt; have h2 := hS.le I hI
  exact τ.so_lt (by omega)

theorem Fam.fs_inj (hS : Fam τ z S) {I J : ℕ × ℕ} (hI : I ∈ S) (hJ : J ∈ S)
    (h : fs τ I = fs τ J) : I = J := by
  by_contra hne
  have := hS.sep hI hJ hne; have := hS.two hI; have := hS.two hJ; omega

theorem Fam.ls_inj (hS : Fam τ z S) {I J : ℕ × ℕ} (hI : I ∈ S) (hJ : J ∈ S)
    (h : ls τ I = ls τ J) : I = J := by
  by_contra hne
  have := hS.sep hI hJ hne; have := hS.two hI; have := hS.two hJ; omega

/-- Few members start on one of the given edges. -/
theorem Fam.card_fs (hS : Fam τ z S) {S' : Finset (ℕ × ℕ)} (hS' : S' ⊆ S) (E : Finset Vtx)
    (h : ∀ I ∈ S', (dt τ.o H (fs τ I)).1 ∈ E) : S'.card ≤ 2 * E.card := by
  have := Finset.card_le_card_of_injOn (s := S') (t := E ×ˢ Finset.univ)
    (fun I => dt τ.o H (fs τ I)) (fun I hI => by simpa using h I hI) (by
      intro I hI J hJ e
      have hI' := hS' hI; have hJ' := hS' hJ
      have h1 := hS.ls_lt hI'; have h2 := hS.two hI'
      have h3 := hS.ls_lt hJ'; have h4 := hS.two hJ'
      exact hS.fs_inj hI' hJ' (dt_inj (by omega) (by omega) e))
  rw [Finset.card_product] at this; simpa [mul_comm] using this

theorem Fam.card_ls (hS : Fam τ z S) {S' : Finset (ℕ × ℕ)} (hS' : S' ⊆ S) (E : Finset Vtx)
    (h : ∀ I ∈ S', (dt τ.o H (ls τ I)).1 ∈ E) : S'.card ≤ 2 * E.card := by
  have := Finset.card_le_card_of_injOn (s := S') (t := E ×ˢ Finset.univ)
    (fun I => dt τ.o H (ls τ I)) (fun I hI => by simpa using h I hI) (by
      intro I hI J hJ e
      have hI' := hS' hI; have hJ' := hS' hJ
      exact hS.ls_inj hI' hJ' (dt_inj (hS.ls_lt hI') (hS.ls_lt hJ') e))
  rw [Finset.card_product] at this; simpa [mul_comm] using this

/-- Among seven members one avoids a given edge. -/
theorem Fam.exists_miss (hS : Fam τ z S) (h7 : 7 ≤ S.card) (f : Vtx) :
    ∃ J ∈ S, ∀ s, fs τ J ≤ s → s ≤ ls τ J → (dt τ.o H s).1 ≠ f := by
  classical
  by_contra hno
  push Not at hno
  have h1 : (S.filter fun I => (dt τ.o H (fs τ I)).1 = f).card ≤ 2 := by
    simpa using hS.card_fs (Finset.filter_subset _ _) {f} (by simp)
  have h2 : (S.filter fun I => (dt τ.o H (ls τ I)).1 = f).card ≤ 2 := by
    simpa using hS.card_ls (Finset.filter_subset _ _) {f} (by simp)
  have h3 : (S.filter fun I => ∃ s, fs τ I < s ∧ s < ls τ I ∧ (dt τ.o H s).1 = f).card ≤ 2 := by
    let g : ℕ × ℕ → Bool := fun I =>
      if h : ∃ s, fs τ I < s ∧ s < ls τ I ∧ (dt τ.o H s).1 = f then (dt τ.o H h.choose).2 else true
    have := Finset.card_le_card_of_injOn (s := S.filter fun I =>
      ∃ s, fs τ I < s ∧ s < ls τ I ∧ (dt τ.o H s).1 = f) (t := (Finset.univ : Finset Bool)) g
      (fun _ _ => by simp) (by
        intro I hI J hJ e
        rw [Finset.mem_coe, Finset.mem_filter] at hI hJ
        obtain ⟨a1, a2, a3⟩ := hI.2.choose_spec
        obtain ⟨b1, b2, b3⟩ := hJ.2.choose_spec
        simp only [g, dite_eq_left hI.2, dite_eq_left hJ.2] at e
        have h4 := hS.ls_lt hI.1; have h5 := hS.ls_lt hJ.1
        have h6 := dt_inj (o := τ.o) (H := H) (by omega) (by omega)
          (Prod.ext (a3.trans b3.symm) e)
        by_contra hne
        rcases hS.sep hI.1 hJ.1 hne with h7 | h7 <;> omega)
    simpa using this
  have h4 : S ⊆ (S.filter fun I => (dt τ.o H (fs τ I)).1 = f) ∪
      ((S.filter fun I => (dt τ.o H (ls τ I)).1 = f) ∪
        S.filter fun I => ∃ s, fs τ I < s ∧ s < ls τ I ∧ (dt τ.o H s).1 = f) := by
    intro I hI
    obtain ⟨s, hs1, hs2, hs3⟩ := hno I hI
    simp only [Finset.mem_union, Finset.mem_filter, hI, true_and]
    rcases hs1.eq_or_lt with e | h5
    · left; rw [e]; exact hs3
    rcases hs2.eq_or_lt with e | h6
    · right; left; rw [← e]; exact hs3
    · right; right; exact ⟨s, h5, h6, hs3⟩
  have h5 := Finset.card_le_card h4
  have h6 := Finset.card_union_le (S.filter fun I => (dt τ.o H (fs τ I)).1 = f)
    ((S.filter fun I => (dt τ.o H (ls τ I)).1 = f) ∪
        S.filter fun I => ∃ s, fs τ I < s ∧ s < ls τ I ∧ (dt τ.o H s).1 = f)
  have h7 := Finset.card_union_le (S.filter fun I => (dt τ.o H (ls τ I)).1 = f)
        (S.filter fun I => ∃ s, fs τ I < s ∧ s < ls τ I ∧ (dt τ.o H s).1 = f)
  omega

/-- Members with products of stage `j` are few if the value is longer than the next width. -/
theorem Fam.card_level (hS : Fam τ z S) (hn : n ∈ F.scales) {S' : Finset (ℕ × ℕ)} (hS' : S' ⊆ S)
    {j : ℕ} (hz : F.T (j + 1) ≤ wlen φ z)
    (h : ∀ I ∈ S', ∃ ps, Rep F n j (dt τ.o H (fs τ I)).1 (dt τ.o H (ls τ I)).1 ps z) :
    S'.card ≤ 16 := by
  classical
  choose! ps hps using h
  let col : List Port → Bool := fun l => match l with
    | [p, q] => decide (F.idx p < F.idx q)
    | _ => true
  have hcol : ∀ l l', col l = col l' → SameSide F.idx l l' := by
    intro l l' e
    unfold SameSide
    split
    · simpa [col] using e
    · trivial
  have key : ∀ b : Bool, (S'.filter fun I => col (ps I) = b).card ≤ 8 := by
    intro b
    rcases (S'.filter fun I => col (ps I) = b).eq_empty_or_nonempty with e | ⟨I, hI⟩
    · rw [e]; simp
    rw [Finset.mem_filter] at hI
    let E : Finset Vtx := ((ps I).map Prod.fst).toFinset
    have hE : E.card ≤ 2 := (List.toFinset_card_le _).trans (by simpa using (hps I hI.1).len)
    have h1 := hS.card_fs (S' := (S'.filter fun I => col (ps I) = b).filter
      fun J => (dt τ.o H (fs τ J)).1 ∈ E)
      (((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans hS') E (by simp)
    have h2 := hS.card_ls (S' := (S'.filter fun I => col (ps I) = b).filter
      fun J => (dt τ.o H (ls τ J)).1 ∈ E)
      (((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)).trans hS') E (by simp)
    have h3 : (S'.filter fun I => col (ps I) = b) ⊆
        ((S'.filter fun I => col (ps I) = b).filter fun J => (dt τ.o H (fs τ J)).1 ∈ E) ∪
        ((S'.filter fun I => col (ps I) = b).filter fun J => (dt τ.o H (ls τ J)).1 ∈ E) := by
      intro J hJ
      have hJ' := Finset.mem_filter.1 hJ
      have r1 := hps I hI.1
      have r2 := hps J hJ'.1
      have h4 : ¬ (ps I ++ ps J).Nodup := by
        intro hnd
        have := F.inter j n hn (ps I) (ps J) z (fun p hp => (List.mem_append.1 hp).elim
          (r1.mem p) (r2.mem p)) hnd (hcol _ _ (hI.2.trans hJ'.2.symm)) r1.prod r2.prod
        omega
      obtain ⟨p, hp1, hp2⟩ : ∃ p, p ∈ ps I ∧ p ∈ ps J := by
        by_contra hno
        push Not at hno
        exact h4 (List.nodup_append.2 ⟨r1.nodup, r2.nodup, fun a ha b hb e => hno a ha (e ▸ hb)⟩)
      have hpE : p.1 ∈ E := List.mem_toFinset.2 (List.mem_map_of_mem hp1)
      rcases r2.edge p hp2 with e | e
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hJ, e ▸ hpE⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hJ, e ▸ hpE⟩)
    have h4 := (Finset.card_le_card h3).trans (Finset.card_union_le _ _)
    omega
  have h1 : S' = (S'.filter fun I => col (ps I) = true) ∪ S'.filter fun I => col (ps I) = false := by
    ext I; simp only [Finset.mem_union, Finset.mem_filter]
    cases col (ps I) <;> simp
  rw [h1]
  have := Finset.card_union_le (S'.filter fun I => col (ps I) = true)
    (S'.filter fun I => col (ps I) = false)
  have := key true; have := key false; omega

/-- The hypothesis that no equation holds, with the constants fixed. -/
def NoEq (Γ : System A V) (F : Families φ H P (rk H)) (x : Port → Fin (n ^ P)) (K : ℕ) : Prop :=
  ∀ (p : Port) (supp : Finset (A ⊕ V))
    (wit : A ⊕ V → Option (Dsc φ H n (2 * F.R (lmax H)) × Dsc φ H n (2 * F.R (lmax H))))
    (d : Dsc φ H n (2 * F.R (lmax H)) × Dsc φ H n (2 * F.R (lmax H)))
    (pre post : List (Factor V φ H n (2 * F.R (lmax H)))),
    IsEdge H p.1 → pre.length ≤ K → post.length ≤ K → ¬ Equation F Γ x p supp wit d pre post

/-- package a description -/
theorem exists_dsc {ρ : ℕ} {p : Port} (hp : IsEdge H p.1) {m : ℕ} (hm : m ≤ n) {b : G}
    (hb : wlen φ b ≤ ρ) : ∃ d : Dsc φ H n ρ, d.1.1 = p ∧ F.pnt x d = F.half n x p m b :=
  ⟨(⟨p, hp⟩, ⟨m, by omega⟩, ⟨b, hb⟩), rfl, rfl⟩

theorem R_edge {c : Vtx} (hc : IsEdge H c) :
    F.R (max (rk H c) (rk H c.tail)) ≤ F.R (lmax H) :=
  F.R_mono (max_le (rk_le hc.2) (rk_le (tail_le hc)))

/-- The two descriptions of a member are at one vertex or on one edge. -/
theorem Fam.local (hS : Fam τ z S) (h7 : 7 ≤ S.card) {Γ : System A V} {K : ℕ} (hK : 1 ≤ K)
    (hno : NoEq Γ F x K) (hτ : τ.Good t) {I : ℕ × ℕ} (hI : I ∈ S)
    {s s' : Bool} {m m' : ℕ} (hm : m ≤ n) (hm' : m' ≤ n) {b b' : G}
    (hb : wlen φ b ≤ F.R (lmax H)) (hb' : wlen φ b' ≤ F.R (lmax H))
    (e : τ.PT I.1 = F.half n x ((dt τ.o H (fs τ I)).1, s) m b)
    (e' : τ.PT I.2 = F.half n x ((dt τ.o H (ls τ I)).1, s') m' b') :
    Port.vtx ((dt τ.o H (fs τ I)).1, s) = Port.vtx ((dt τ.o H (ls τ I)).1, s') ∨
      (dt τ.o H (fs τ I)).1 = (dt τ.o H (ls τ I)).1 := by
  have hl := hS.ls_lt hI
  have h2 := hS.two hI
  have hc1 : IsEdge H (dt τ.o H (fs τ I)).1 := dt_edge (by omega)
  have hc2 : IsEdge H (dt τ.o H (ls τ I)).1 := dt_edge hl
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨f, hf, hsep⟩ := exists_sep (vtx_le (p := (_, s)) hc1) (vtx_le (p := (_, s')) hc2) hcon.1
  obtain ⟨J, hJ, hmiss⟩ := hS.exists_miss h7 f
  have hJl := hS.ls_lt hJ
  have hJ2 := hS.two hJ
  have hJ3 := (hS.wide J hJ).lt
  have hJ4 := hS.le J hJ
  obtain ⟨u, k, hk, β, hβ, g⟩ := Tour.desc_start hτ (r := J.1) (by omega)
  obtain ⟨u', k', hk', β', hβ', g'⟩ := Tour.desc_stop hτ (r := J.2) (by omega) hJ4
  have hd1 : IsEdge H (dt τ.o H (fs τ J)).1 := dt_edge (by omega)
  have hd2 : IsEdge H (dt τ.o H (ls τ J)).1 := dt_edge hJl
  have hR1 := hβ.trans (R_edge (F := F) hd1)
  have hR2 := hβ'.trans (R_edge (F := F) hd2)
  -- a half of `f` that is not used by the descriptions of `I`
  obtain ⟨σ, hσ1, hσ2⟩ : ∃ σ : Bool, ((dt τ.o H (fs τ I)).1, s) ≠ (f, σ) ∧
      ((dt τ.o H (ls τ I)).1, s') ≠ (f, σ) := by
    by_cases h3 : (dt τ.o H (fs τ I)).1 = f
    · refine ⟨!s, by simp, fun h4 => hcon.2 ?_⟩
      rw [h3, (Prod.mk.inj h4).1]
    · exact ⟨!s', fun h4 => h3 (Prod.mk.inj h4).1, by simp⟩
  obtain ⟨d1, p1, q1⟩ := exists_dsc (F := F) (x := x) (ρ := 2 * F.R (lmax H)) (p := (_, s)) hc1 hm
    (b := b) (by omega)
  obtain ⟨d2, p2, q2⟩ := exists_dsc (F := F) (x := x) (ρ := 2 * F.R (lmax H)) (p := (_, s')) hc2 hm'
    (b := b') (by omega)
  obtain ⟨d3, p3, q3⟩ := exists_dsc (F := F) (x := x) (ρ := 2 * F.R (lmax H)) (p := (_, u)) hd1 hk
    (b := β) (by omega)
  obtain ⟨d4, p4, q4⟩ := exists_dsc (F := F) (x := x) (ρ := 2 * F.R (lmax H)) (p := (_, u')) hd2 hk'
    (b := β') (by omega)
  refine hno (f, σ) ∅ (fun _ => none) (d1, d2) [] [Sum.inl (d4, d3)] hf (by simp) (by simpa) ?_
  refine ⟨⟨p1 ▸ hσ1, p2 ▸ hσ2, ?_⟩, by simp, by simp [Free], ?_, ?_⟩
  · simp only [Dsc.vtx, p1, p2]; exact hsep
  · intro d hd
    simp only [List.mem_singleton, Sum.inl.injEq] at hd
    subst hd
    have m1 := hmiss (fs τ J) le_rfl (by omega)
    have m2 := hmiss (ls τ J) (by omega) le_rfl
    refine ⟨?_, ?_, ?_⟩
    · simp only [p4]; exact fun h => m2 (Prod.mk.inj h).1
    · simp only [p3]; exact fun h => m1 (Prod.mk.inj h).1
    · simp only [Dsc.vtx, p4, p3]
      rw [(port_side hJl m2 u').1, (port_side (by omega) m1 u).1]
      exact (side_eq (by omega) hJl.le fun s h3 h4 => hmiss s h3 h4.le).symm
  · simp only [pval, List.map_nil, List.prod_nil, List.map_cons, Sum.elim_inl, List.prod_cons,
      mul_one, one_mul, Families.disp, q1, q2, q3, q4]
    rw [← e, ← e', ← g, ← g', hS.val I hI]
    have := hS.val J hJ
    rw [show (τ.PT J.2)⁻¹ * τ.PT J.1 = ((τ.PT J.1)⁻¹ * τ.PT J.2)⁻¹ by group, this]
    group

/-- At most 24 disjoint wide factors have the same value. -/
theorem Fam.card_le (hφ : IsSymmGen φ) (hS : Fam τ z S) (hn : n ∈ F.scales) {Γ : System A V} {K : ℕ}
    (hK : 1 ≤ K) (hno : NoEq Γ F x K) (hτ : τ.Good t)
    (ht : ∀ p q : Port, IsEdge H p.1 → IsEdge H q.1 → p.vtx = q.vtx → p ≠ q →
      ∀ k l, ∀ i ≤ n, ∀ i' ≤ n, ∀ b b', wlen φ b ≤ max (F.R (lmax H)) (F.T (lmax H + 1)) →
        wlen φ b' ≤ max (F.R (lmax H)) (F.T (lmax H + 1)) →
        wlen φ ((F.a p * F.U p n k i * b)⁻¹ * (F.a q * F.U q n l i' * b')) ≤
          max (F.R (lmax H)) (F.T (lmax H + 1)) →
        wlen φ (F.a p * F.U p n k i * b) ≤ t ∧ wlen φ (F.a q * F.U q n l i' * b') ≤ t) :
    S.card ≤ 24 := by
  classical
  by_cases h7 : 7 ≤ S.card
  swap
  · omega
  have edge1 : ∀ I ∈ S, IsEdge H (dt τ.o H (fs τ I)).1 := fun I hI => by
    have := hS.ls_lt hI; have := hS.two hI; exact dt_edge (by omega)
  have edge2 : ∀ I ∈ S, IsEdge H (dt τ.o H (ls τ I)).1 := fun I hI => dt_edge (hS.ls_lt hI)
  by_cases hz : F.T (lmax H + 1) ≤ wlen φ z
  · refine (hS.card_level hn subset_rfl hz fun I hI => ?_).trans (by norm_num)
    have h1 := (hS.wide I hI).lt; have h2 := hS.le I hI
    obtain ⟨s, m, hm, b, hb, e⟩ := Tour.desc_start hτ (r := I.1) (by omega)
    obtain ⟨s', m', hm', b', hb', e'⟩ := Tour.desc_stop hτ (r := I.2) (by omega) h2
    have hb1 := hb.trans (R_edge (edge1 I hI))
    have hb1' := hb'.trans (R_edge (edge2 I hI))
    have h3 := hS.local h7 hK hno hτ hI hm hm' hb1 hb1' e e'
    have h4 := rep_of_desc (x := x) hφ (p := (_, s)) (q := (_, s')) (edge1 I hI) (edge2 I hI)
      (rk_le (vtx_le (p := (_, s)) (edge1 I hI))) (rk_le (vtx_le (p := (_, s')) (edge2 I hI)))
      h3 hm hm' hb1 hb1'
    rw [← e, ← e', hS.val I hI] at h4
    exact h4
  push Not at hz
  -- the refined description of a member that does not start in the first slot
  have refined : ∀ I ∈ S, fs τ I ≠ 0 → ∃ j ps, j ≤ lmax H ∧
      Rep F n j (dt τ.o H (fs τ I)).1 (dt τ.o H (ls τ I)).1 ps z ∧
      ((∃ v : Vtx, v.length ≤ H ∧ rk H v = j ∧ F.T j < wlen φ z ∧
          ((dt τ.o H (fs τ I)).1 = v ∨ (dt τ.o H (fs τ I)).1.tail = v)) ∨
        ((dt τ.o H (fs τ I)).1 = (dt τ.o H (ls τ I)).1 ∧
          j = max (rk H (dt τ.o H (fs τ I)).1) (rk H (dt τ.o H (fs τ I)).1.tail) ∧
          F.T (min (rk H (dt τ.o H (fs τ I)).1) (rk H (dt τ.o H (fs τ I)).1.tail)) < wlen φ z)) := by
    intro I hI h0
    have h1 := (hS.wide I hI).lt; have h2 := hS.le I hI
    have hl := hS.ls_lt hI; have htwo := hS.two hI
    have E1 := edge1 I hI; have E2 := edge2 I hI
    have hval := hS.val I hI
    obtain ⟨s, m, hm, b, hb, e⟩ := Tour.desc_start hτ (r := I.1) (by omega)
    obtain ⟨s', m', hm', b', hb', e'⟩ := Tour.desc_stop hτ (r := I.2) (by omega) h2
    have hb1 := hb.trans (R_edge E1)
    have hb1' := hb'.trans (R_edge E2)
    have h3 := hS.local h7 hK hno hτ hI hm hm' hb1 hb1' e e'
    have hr1 : I.1 < τ.word.length := by omega
    have hr2 : I.2 - 1 < τ.word.length := by omega
    have pt1 := τ.PT_eq (τ.so_lt hr1) (τ.pos_so I.1) (τ.lt_pos hr1).le
    have pt2 := τ.PT_eq (r := I.2) (τ.so_lt hr2) (by have := τ.pos_so (I.2 - 1); omega)
      (by have := τ.lt_pos hr2; omega)
    by_cases he : (dt τ.o H (fs τ I)).1 = (dt τ.o H (ls τ I)).1
    · -- both ends on one edge
      set c := (dt τ.o H (fs τ I)).1 with hc
      have R1 : ∀ s : Bool, rk H (Port.vtx (c, s)) ≤ max (rk H c) (rk H c.tail) := by
        intro s; cases s <;> simp [Port.vtx]
      have h4 := rep_of_desc (x := x) hφ (p := (c, s)) (q := (_, s')) E1 E2
        (R1 s) (he ▸ R1 s') h3 hm hm' hb (he ▸ hb')
      rw [← e, ← e', hval] at h4
      obtain ⟨ps, h4⟩ := h4
      refine ⟨_, ps, max_le (rk_le E1.2) (rk_le (tail_le E1)), h4, Or.inr ⟨he, rfl, ?_⟩⟩
      have h5 := hτ.thick (fs τ I) (τ.so_lt hr1) (ls τ I) hl (by omega) he
      by_cases h6 : c.length = H
      swap
      · have h7 := h5 h6 (I.1 - τ.pos (fs τ I)) (I.2 - τ.pos (ls τ I))
        rw [← pt1, ← pt2, hval] at h7
        exact h7
      exfalso
      -- at a leaf the two slots are consecutive
      obtain ⟨i, hi, hi1, hi2⟩ := leaf_consecutive (o := τ.o) (H := H) E1.1 h6
      have uniq : ∀ a, a < nn τ.o H → (dt τ.o H a).1 = c → a = i ∨ a = i + 1 := by
        intro a ha hac
        cases hb : (dt τ.o H a).2
        · right; exact dt_inj ha hi (by rw [hi2]; exact Prod.ext hac hb)
        · left; exact dt_inj ha (by omega) (by rw [hi1]; exact Prod.ext hac hb)
      have u1 := uniq (fs τ I) (τ.so_lt hr1) rfl
      have u2 := uniq (ls τ I) hl he.symm
      omega
    · -- two edges at one vertex
      have hv := h3.resolve_right he
      set v := Port.vtx ((dt τ.o H (fs τ I)).1, s) with hvdef
      have hne : (((dt τ.o H (fs τ I)).1, s) : Port) ≠ ((dt τ.o H (ls τ I)).1, s') :=
        fun h => he (Prod.mk.inj h).1
      have loc1 : (F.origin n x v)⁻¹ * τ.PT I.1 = F.a ((dt τ.o H (fs τ I)).1, s) *
          F.U ((dt τ.o H (fs τ I)).1, s) n (x ((dt τ.o H (fs τ I)).1, s)) m * b := by
        rw [e]; unfold Families.half; rw [← hvdef]; group
      have loc2 : (F.origin n x v)⁻¹ * τ.PT I.2 = F.a ((dt τ.o H (ls τ I)).1, s') *
          F.U ((dt τ.o H (ls τ I)).1, s') n (x ((dt τ.o H (ls τ I)).1, s')) m' * b' := by
        rw [e']; unfold Families.half; rw [← hv]; group
      have near := ht ((dt τ.o H (fs τ I)).1, s) ((dt τ.o H (ls τ I)).1, s') E1 E2 hv hne
        (x _) (x _) m hm m' hm' b b' (hb1.trans (le_max_left _ _))
        (hb1'.trans (le_max_left _ _)) (by
          rw [← loc1, ← loc2]
          have : ((F.origin n x v)⁻¹ * τ.PT I.1)⁻¹ * ((F.origin n x v)⁻¹ * τ.PT I.2) = z := by
            rw [← hval]; group
          rw [this]; exact hz.le.trans (le_max_right _ _))
      rw [← loc1, ← loc2] at near
      obtain ⟨n1, n2⟩ := near
      have n3 := hτ.near (fs τ I) (τ.so_lt hr1) (I.1 - τ.pos (fs τ I)) s (by rw [← pt1]; exact n1)
      have n4 := hτ.near (ls τ I) hl (I.2 - τ.pos (ls τ I)) s' (by
        rw [← pt2]; change wlen φ ((F.origin n x (Port.vtx ((dt τ.o H (ls τ I)).1, s')))⁻¹ * _) ≤ t
        rw [← hv]; exact n2)
      rw [← pt1] at n3
      rw [← pt2] at n4
      obtain ⟨k, hk, β, hβ, g⟩ := n3
      obtain ⟨k', hk', β', hβ', g'⟩ := n4
      have hvl : v.length ≤ H := vtx_le (p := (_, s)) E1
      have hβ1 : wlen φ β' ≤ F.R (rk H v) := by rw [hv]; exact hβ'
      have h4 := rep_of_desc (x := x) hφ (j := rk H v) (p := ((dt τ.o H (fs τ I)).1, s))
        (q := ((dt τ.o H (ls τ I)).1, s')) E1 E2 le_rfl (by rw [← hv]) (Or.inl hv) hk hk' hβ hβ1
      have g1 : τ.PT I.1 = F.half n x ((dt τ.o H (fs τ I)).1, s) k β := g
      have g2 : τ.PT I.2 = F.half n x ((dt τ.o H (ls τ I)).1, s') k' β' := g'
      rw [← g1, ← g2, hval] at h4
      obtain ⟨ps, h4⟩ := h4
      have i1 := port_vtx (dt τ.o H (fs τ I)) s
      have i2 := port_vtx (dt τ.o H (ls τ I)) s'
      refine ⟨rk H v, ps, rk_le hvl, h4, Or.inl ⟨v, hvl, rfl, ?_, ?_⟩⟩
      · have h5 := hτ.apart (fs τ I) (τ.so_lt hr1) (ls τ I) hl (by omega) v
          (i1.imp Eq.symm Eq.symm) (by rw [hv]; exact i2.imp Eq.symm Eq.symm)
          (fun h => by
            rcases h.2.2 with h | h
            · omega
            · omega)
          (fun h => by
            rcases h.2.2 with h | h
            · omega
            · exact h0 h.2)
          (I.1 - τ.pos (fs τ I)) (I.2 - τ.pos (ls τ I))
          (by rw [← pt1]; exact n1) (by rw [← pt2]; exact n2)
        rw [← pt1, ← pt2, hval] at h5
        exact h5
      · rw [hvdef]; cases s <;> simp [Port.vtx]
  -- the last vertex whose width is below the length of `z`
  let S₁ := S.filter fun I => fs τ I ≠ 0
  have hS₁ : S.card ≤ S₁.card + 1 := by
    have h1 : (S.filter fun I => fs τ I = 0).card ≤ 1 := Finset.card_le_one.2 fun I hI J hJ => by
      rw [Finset.mem_filter] at hI hJ
      exact hS.fs_inj hI.1 hJ.1 (hI.2.trans hJ.2.symm)
    have h2 : S ⊆ S₁ ∪ S.filter fun I => fs τ I = 0 := by
      intro I hI
      simp only [S₁, Finset.mem_union, Finset.mem_filter, hI, true_and]
      exact (em _).symm
    have := (Finset.card_le_card h2).trans (Finset.card_union_le _ _)
    omega
  have verts : {v : Vtx | v.length ≤ H ∧ F.T (rk H v) < wlen φ z}.Finite :=
    (List.finite_length_le Bool H).subset fun v hv => hv.1
  obtain ⟨I₀, hI₀⟩ : S₁.Nonempty := Finset.card_pos.1 (by omega)
  have hne : verts.toFinset.Nonempty := by
    rw [Finset.mem_filter] at hI₀
    have E1 := edge1 _ hI₀.1
    obtain ⟨j, ps, -, -, ⟨v, h1, h2, h3, -⟩ | ⟨-, -, h3⟩⟩ := refined I₀ hI₀.1 hI₀.2
    · exact ⟨v, by simpa [h1, h2] using h3⟩
    · rcases min_choice (rk H (dt τ.o H (fs τ I₀)).1) (rk H (dt τ.o H (fs τ I₀)).1.tail) with h | h
      · rw [h] at h3; exact ⟨_, by rw [Set.Finite.mem_toFinset]; exact ⟨E1.2, h3⟩⟩
      · rw [h] at h3; exact ⟨_, by rw [Set.Finite.mem_toFinset]; exact ⟨tail_le E1, h3⟩⟩
  obtain ⟨w, hw, hmax⟩ := verts.toFinset.exists_max_image (rk H) hne
  rw [Set.Finite.mem_toFinset] at hw
  have hmax' : ∀ v : Vtx, v.length ≤ H → F.T (rk H v) < wlen φ z → rk H v ≤ rk H w :=
    fun v h1 h2 => hmax v (by rw [Set.Finite.mem_toFinset]; exact ⟨h1, h2⟩)
  choose! j ps hj hrep hcase using refined
  let Sa := S₁.filter fun I => j I < rk H w
  let Sb := S₁.filter fun I => (dt τ.o H (fs τ I)).1 ∈ ({w, true :: w, false :: w} : Finset Vtx)
  let Sc := S₁.filter fun I => (dt τ.o H (fs τ I)).1 = (dt τ.o H (ls τ I)).1 ∧
    (dt τ.o H (fs τ I)).1 <:+ w
  have ca : Sa.card ≤ 16 := by
    rcases Nat.eq_zero_or_pos (rk H w) with h0 | h0
    · simp [Sa, h0]
    · refine hS.card_level (j := rk H w - 1) hn
        ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)) ?_ fun I hI => ?_
      · rw [Nat.sub_add_cancel h0]; exact hw.2.le
      · simp only [Sa, S₁, Finset.mem_filter] at hI
        exact ⟨_, (hrep I hI.1.1 hI.1.2).mono (by omega)⟩
  have cb : Sb.card ≤ 6 := by
    have h1 := hS.card_fs (S' := Sb) ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))
      {w, true :: w, false :: w} (fun I hI => (Finset.mem_filter.1 hI).2)
    have h2 : ({w, true :: w, false :: w} : Finset Vtx).card ≤ 3 := Finset.card_le_three
    omega
  have cc : Sc.card ≤ 1 := by
    refine Finset.card_le_one.2 fun I hI J hJ => ?_
    simp only [Sc, S₁, Finset.mem_filter] at hI hJ
    obtain ⟨⟨hI1, -⟩, hI2, hI3⟩ := hI
    obtain ⟨⟨hJ1, -⟩, hJ2, hJ3⟩ := hJ
    have a1 := hS.two hI1; have a2 := hS.ls_lt hI1
    have b1 := hS.two hJ1; have b2 := hS.ls_lt hJ1
    by_contra hIJ
    have hs := hS.sep hI1 hJ1 hIJ
    by_cases hc : (dt τ.o H (fs τ I)).1 = (dt τ.o H (fs τ J)).1
    · have q1 : (dt τ.o H (fs τ I)).2 ≠ (dt τ.o H (ls τ I)).2 := fun h => by
        have := dt_inj (o := τ.o) (H := H) (by omega) a2 (Prod.ext hI2 h); omega
      have q2 : (dt τ.o H (fs τ J)).2 ≠ (dt τ.o H (ls τ J)).2 := fun h => by
        have := dt_inj (o := τ.o) (H := H) (by omega) b2 (Prod.ext hJ2 h); omega
      have q3 : (dt τ.o H (fs τ I)).2 ≠ (dt τ.o H (fs τ J)).2 := fun h =>
        hIJ (hS.fs_inj hI1 hJ1 (dt_inj (o := τ.o) (H := H) (by omega) (by omega) (Prod.ext hc h)))
      have q4 : (dt τ.o H (fs τ I)).2 = (dt τ.o H (ls τ J)).2 := by
        revert q2 q3; cases (dt τ.o H (fs τ I)).2 <;> cases (dt τ.o H (fs τ J)).2 <;>
          cases (dt τ.o H (ls τ J)).2 <;> simp
      have q5 : (dt τ.o H (fs τ J)).2 = (dt τ.o H (ls τ I)).2 := by
        revert q1 q3; cases (dt τ.o H (fs τ I)).2 <;> cases (dt τ.o H (fs τ J)).2 <;>
          cases (dt τ.o H (ls τ I)).2 <;> simp
      have q6 := dt_inj (o := τ.o) (H := H) (i := fs τ I) (j := ls τ J) (by omega) b2
        (Prod.ext (hc.trans hJ2) q4)
      have q7 := dt_inj (o := τ.o) (H := H) (i := fs τ J) (j := ls τ I) (by omega) a2
        (Prod.ext (hc.symm.trans hI2) q5)
      omega
    · rcases List.suffix_or_suffix_of_suffix hI3 hJ3 with h | h
      · have := nested (o := τ.o) (H := H) (i₀ := fs τ I) (i₁ := ls τ I) (j := fs τ J) (by omega) a2
          (by omega) rfl hI2.symm rfl h hc
        omega
      · have := nested (o := τ.o) (H := H) (i₀ := fs τ J) (i₁ := ls τ J) (j := fs τ I) (by omega) b2
          (by omega) rfl hJ2.symm rfl h (Ne.symm hc)
        omega
  have cover : S₁ ⊆ Sa ∪ (Sb ∪ Sc) := by
    intro I hI
    have hI' := Finset.mem_filter.1 hI
    have E1 := edge1 I hI'.1
    simp only [Finset.mem_union, Sa, Sb, Sc, Finset.mem_filter, hI, true_and]
    by_cases hja : j I < rk H w
    · exact Or.inl hja
    right
    have mem : ∀ c : Vtx, c.tail = w → c ≠ [] →
        c ∈ ({w, true :: w, false :: w} : Finset Vtx) := by
      intro c h1 h2
      obtain ⟨b, v, rfl⟩ := List.exists_cons_of_ne_nil h2
      simp only [List.tail_cons] at h1; subst h1
      cases b <;> simp
    rcases hcase I hI'.1 hI'.2 with ⟨v, h1, h2, h3, h4⟩ | ⟨h1, h2, h3⟩
    · have h5 := hmax' v h1 (by rw [h2]; exact h3)
      have h6 : v = w := rk_inj H (by omega)
      subst h6
      left
      rcases h4 with h4 | h4
      · rw [h4]; simp
      · exact mem _ h4 E1.1
    · have h5 : min (rk H (dt τ.o H (fs τ I)).1) (rk H (dt τ.o H (fs τ I)).1.tail) ≤ rk H w := by
        rcases min_choice (rk H (dt τ.o H (fs τ I)).1) (rk H (dt τ.o H (fs τ I)).1.tail) with h | h
        · rw [h] at h3 ⊢; exact hmax' _ E1.2 h3
        · rw [h] at h3 ⊢; exact hmax' _ (tail_le E1) h3
      rcases rk_between E1 hw.1 h5 (by omega) with h6 | h6
      · left; exact mem _ h6 E1.1
      · right; exact ⟨h1, h6⟩
  have := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have := Finset.card_union_le Sb Sc
  omega

end Main
end Et0l

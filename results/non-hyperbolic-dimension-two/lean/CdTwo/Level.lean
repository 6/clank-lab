import CdTwo.FinPres

/-!
Morse theory for a level, assembled. The complex is acyclic and simply connected, and so are all
ascending and descending links. Then the level is acyclic, slabs are connected and simply
connected, and a group acting freely with finitely many orbits on a slab is finitely presented.
Nothing here is cited.
-/

open Finset

namespace CdTwo.CubeCx

variable {ι : Type} [LinearOrder ι] {X : CubeCx ι}

/-- Exact links are nonempty: every vertex is the upper (`true`) or lower (`false`) end of an
edge. -/
lemma exists_edge {ε : Bool} (h : X.LinkExact ε) {v : X.Cube} (hv : X.col v = ∅) :
    ∃ e i, X.col e = {i} ∧ X.d ε i e = v := by
  obtain ⟨y, hy⟩ := h (Finsupp.single v 1) (by rw [face_single, hv]; simp)
  have m := X.face_on (P := Set.univ) (Q := {w | ∃ c, ∃ i ∈ X.col c, X.d ε i c = w}) ε
    (fun c _ i hi => ⟨c, i, hi, rfl⟩) (x := y) (fun _ _ => Set.mem_univ _)
  rw [hy] at m
  obtain ⟨c, i, hi, e⟩ := m (show v ∈ ((Finsupp.single v (1 : ℤ)).support : Set X.Cube) by simp)
  refine ⟨c, i, ?_, e⟩
  have h1 := X.col_d ε i c hi
  rw [e, hv] at h1
  exact (erase_eq_empty_iff _ _).mp h1.symm |>.resolve_left (ne_empty_of_mem hi)

lemma top_vertex {v : X.Cube} (hv : X.col v = ∅) : X.top v = X.ht v := by simp [top, hv]

lemma top_edge {e : X.Cube} {i : ι} (h : X.col e = {i}) : X.top e = X.ht e + 1 := by
  simp [top, h]

/-- Two crossing edges carry the same value of any property preserved along the edges of a slab
containing the level. -/
lemma cross_const (hX : X.Acyclic) (hd : X.LinkExact true) (ha : X.LinkExact false) {a b t : ℤ}
    (h1 : a ≤ t) (h2 : t + 1 ≤ b) (p : X.Cube → Prop)
    (hp : ∀ e ∈ X.slab a b, ∀ i, X.col e = {i} → (p (X.d false i e) ↔ p (X.d true i e)))
    {e e' : X.Cube} {i i' : ι} (he : X.col e = {i}) (he' : X.col e' = {i'})
    (te : X.ht e = t) (te' : X.ht e' = t) :
    p (X.d false i e) → p (X.d false i' e') := by
  classical
  rw [acyclic_iff] at hX
  let val : X.Cube → ℤ := fun c => if ∃ i, X.col c = {i} ∧ p (X.d false i c) then 1 else 0
  let φ : X.Ch →ₗ[ℤ] ℤ := Finsupp.lsum ℤ fun c => LinearMap.toSpanSingleton ℤ _ (val c)
  have φ_single : ∀ c a, φ (Finsupp.single c a) = a * val c := fun c a => by simp [φ]
  have val_edge : ∀ {c i}, X.col c = {i} → val c = if p (X.d false i c) then 1 else 0 := by
    intro c i hc
    have : (∃ j, X.col c = {j} ∧ p (X.d false j c)) ↔ p (X.d false i c) := by
      constructor
      · rintro ⟨j, hj, h⟩
        rw [hc] at hj; rwa [singleton_injective hj]
      · exact fun h => ⟨i, hc, h⟩
    simp only [val, this]
  have val_other : ∀ {c}, (X.col c).card ≠ 1 → val c = 0 := by
    intro c hc
    refine ite_eq_right ?_
    rintro ⟨i, hi, -⟩
    exact hc (by simp [hi])
  have cut_single : ∀ c (r : ℤ), φ (X.cut t (Finsupp.single c r)) =
      if c ∈ X.cross t then r * val c else 0 := by
    intro c r
    by_cases h : c ∈ X.cross t <;> simp [cut, h, φ_single]
  have φ_face : ∀ ε c, φ (X.cut t (X.face ε (Finsupp.single c 1))) =
      ∑ i ∈ X.col c, if X.d ε i c ∈ X.cross t then sgn (X.col c) i * val (X.d ε i c) else 0 := by
    intro ε c
    rw [face_single, one_smul, map_sum, map_sum]
    exact sum_congr rfl fun i _ => cut_single _ _
  have φ_bd : ∀ x ∈ X.on (X.cross t), φ (X.lbd t x) = 0 := by
    intro x hx
    replace hx : x ∈ Submodule.span ℤ ((fun c => Finsupp.single c (1 : ℤ)) '' X.cross t) := by
      rwa [← Finsupp.supported_eq_span_single]
    induction hx using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | smul r x _ hx => rw [map_smul, map_smul, hx, smul_zero]
    | mem x hx =>
      obtain ⟨c, ⟨hc1, hc2⟩, rfl⟩ := hx
      show φ (X.cut t (X.face true _ - X.face false _)) = 0
      rw [map_sub, map_sub, φ_face, φ_face]
      by_cases h : (X.col c).card = 2
      · obtain ⟨i, j, hij, hcol⟩ : ∃ i j, i < j ∧ X.col c = {i, j} := by
          obtain ⟨i, j, hij, hcol⟩ := card_eq_two.mp h
          rcases lt_or_gt_of_ne hij with h | h
          · exact ⟨i, j, h, hcol⟩
          · exact ⟨j, i, h, by rw [hcol, pair_comm]⟩
        have mi : i ∈ X.col c := by simp [hcol]
        have mj : j ∈ X.col c := by simp [hcol]
        have ci := fun ε => (col_pair hij.ne hcol ε).1
        have cj := fun ε => (col_pair hij.ne hcol ε).2
        have si : sgn (X.col c) i = 1 := by
          have : (X.col c).filter (· < i) = ∅ := by
            rw [hcol]; ext x; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty,
              iff_false, not_and, not_lt]
            rintro (rfl | rfl)
            · exact le_rfl
            · exact hij.le
          simp [sgn, this]
        have sj : sgn (X.col c) j = -1 := by
          have : (X.col c).filter (· < j) = {i} := by
            rw [hcol]; ext x; simp only [mem_filter, mem_insert, mem_singleton]
            constructor
            · rintro ⟨rfl | rfl, h⟩
              · rfl
              · exact absurd h (lt_irrefl _)
            · rintro rfl; exact ⟨Or.inl rfl, hij⟩
          simp [sgn, this]
        have tc : X.top c = X.ht c + 2 := by unfold top; rw [h]; rfl
        have sums : ∀ f : ι → ℤ, ∑ m ∈ X.col c, f m = f i + f j := fun f => by
          rw [hcol]; exact sum_pair hij.ne
        rw [sums, sums, si, sj]
        rcases (show X.ht c = t ∨ X.ht c = t - 1 by omega) with h4 | h4
        · have n1 : ∀ m ∈ X.col c, X.d true m c ∉ X.cross t := fun m hm h => by
            have := h.1; rw [X.ht_top _ _ hm] at this; omega
          have n2 : ∀ m ∈ X.col c, X.d false m c ∈ X.cross t := fun m hm =>
            ⟨by rw [X.ht_bot _ _ hm]; omega, by rw [X.top_d_false hm]; omega⟩
          have e1 : val (X.d false i c) = val (X.d false j c) := by
            rw [val_edge (ci _), val_edge (cj _), X.d_comm false false j i c mj mi hij.ne']
          simp [n1 i mi, n1 j mj, n2 i mi, n2 j mj, e1]
        · have n1 : ∀ m ∈ X.col c, X.d true m c ∈ X.cross t := fun m hm =>
            ⟨by rw [X.ht_top _ _ hm]; omega, by rw [X.top_d_true hm]; omega⟩
          have n2 : ∀ m ∈ X.col c, X.d false m c ∉ X.cross t := fun m hm h => by
            have := h.2; rw [X.top_d_false hm] at this; omega
          have inS : ∀ m ∈ X.col c, X.d true m c ∈ X.slab a b := fun m hm =>
            ⟨by rw [X.ht_top _ _ hm]; omega, by rw [X.top_d_true hm]; omega⟩
          have e1 : val (X.d true i c) = val (X.d true j c) := by
            rw [val_edge (ci _), val_edge (cj _)]
            have q1 := hp _ (inS i mi) j (ci _)
            have q2 := hp _ (inS j mj) i (cj _)
            rw [X.d_comm true true j i c mj mi hij.ne'] at q1
            simp only [q1.trans q2.symm]
          simp [n1 i mi, n1 j mj, n2 i mi, n2 j mj, e1]
      · have v0 : ∀ ε, ∀ i ∈ X.col c, val (X.d ε i c) = 0 := fun ε i hi => val_other (by
          rw [X.col_d _ _ _ hi]
          have := card_erase_add_one hi; omega)
        rw [sum_eq_zero fun i hi => by rw [v0 true i hi]; simp,
          sum_eq_zero fun i hi => by rw [v0 false i hi]; simp, sub_zero]
  have edge_cross : ∀ {c i}, X.col c = {i} → X.ht c = t → Finsupp.single c (1 : ℤ) ∈
      X.on (X.cross t) ∧ X.lbd t (Finsupp.single c 1) = 0 ∧ X.laug (Finsupp.single c 1) = 1 := by
    intro c i hi ht
    refine ⟨Finsupp.single_mem_supported _ _ ⟨ht.le, by rw [top_edge hi]; omega⟩, ?_, by simp [laug, hi]⟩
    refine X.cut_of_disj ?_
    have f : ∀ ε, X.face ε (Finsupp.single c 1) ∈ X.on (X.cross t)ᶜ := fun ε =>
      X.face_on ε (P := {c}) (fun c' hc' j hj => by
        obtain rfl : c' = c := hc'
        have hj' : j = i := by simpa [hi] using hj
        subst hj'
        intro h
        have h1 := h.1
        have h2 := h.2
        rw [top_vertex (col_edge hi _)] at h2
        omega) (Finsupp.single_mem_supported _ _ rfl)
    exact sub_mem (f _) (f _)
  obtain ⟨m1, m2, m3⟩ := edge_cross he te
  obtain ⟨n1, n2, n3⟩ := edge_cross he' te'
  obtain ⟨y, hy, hy'⟩ := X.level_exact (X.acyclic_iff.mpr hX) hd ha t (Finsupp.single e 1 - Finsupp.single e' 1)
    (sub_mem m1 n1) (by rw [map_sub, m2, n2, sub_zero]) (by rw [map_sub, m3, n3, sub_self])
  have := φ_bd y hy
  rw [hy', map_sub, φ_single, φ_single, val_edge he, val_edge he'] at this
  intro h
  by_contra h'
  simp [h, h'] at this

theorem slab_conn (hX : X.Acyclic) (hd : X.LinkExact true) (ha : X.LinkExact false) {a b : ℤ}
    (hab : a + 2 ≤ b) : X.Conn (X.slab a b) := by
  intro p hp v hv w hw hvc hwc hpv
  -- every vertex of the slab is joined to the lower end of an edge crossing `a + 1/2`
  have reach : ∀ n : ℕ, ∀ v ∈ X.slab a b, X.col v = ∅ → X.ht v = a + n →
      ∃ e i, X.col e = {i} ∧ X.ht e = a ∧ (p v ↔ p (X.d false i e)) := by
    intro n
    induction n with
    | zero =>
      intro v hv hvc ht
      obtain ⟨e, i, hi, rfl⟩ := exists_edge ha hvc
      have mi : i ∈ X.col e := by simp [hi]
      exact ⟨e, i, hi, by rw [X.ht_bot _ _ mi] at ht; simpa using ht, Iff.rfl⟩
    | succ n ih =>
      intro v hv hvc ht
      obtain ⟨e, i, hi, rfl⟩ := exists_edge hd hvc
      have mi : i ∈ X.col e := by simp [hi]
      rw [X.ht_top _ _ mi] at ht
      have hte : X.ht e = a + n := by push_cast at ht; omega
      have hv2 := hv.2
      rw [X.top_d_true mi] at hv2
      have hes : e ∈ X.slab a b := ⟨by omega, hv2⟩
      obtain ⟨f, j, hj, hf, hfp⟩ := ih (X.d false i e)
        ⟨by rw [X.ht_bot _ _ mi]; omega, by rw [X.top_d_false mi]; omega⟩ (col_edge hi _)
        (by rw [X.ht_bot _ _ mi, hte])
      exact ⟨f, j, hj, hf, (hp e hes i hi).symm.trans hfp⟩
  obtain ⟨e, i, hi, h1, h2⟩ := reach (X.ht v - a).toNat v hv hvc (by have := hv.1; omega)
  obtain ⟨f, j, hj, h3, h4⟩ := reach (X.ht w - a).toNat w hw hwc (by have := hw.1; omega)
  exact h4.mpr (cross_const hX hd ha le_rfl (by omega) p hp hi hj h1 h3 (h2.mp hpv))

/-- **Morse theory for the level at height `t + 1/2`,** in the form used in the proof.
`N` acts freely, preserving heights, with finitely many orbits of cubes in each slab. Then `N`
is finitely presented, and the chain complex of the level is exact. -/
theorem morse [Finite ι] (hX : X.Acyclic) (hX' : X.LoopFree Set.univ)
    (hL : ∀ ε, X.LinkExact ε) (hL' : ∀ ε, X.LinkLoopFree ε) (hne : ∃ v : X.Cube, X.col v = ∅)
    {N : Type} [Group N] [MulAction N X.Cube] (hN : X.Acts N)
    (hfin : ∀ a b, (Quotient.mk (MulAction.orbitRel N X.Cube) '' X.slab a b).Finite) (t : ℤ) :
    Group.IsFinitelyPresented N ∧
    ∀ x ∈ X.on (X.cross t), X.lbd t x = 0 → X.laug x = 0 →
      ∃ y ∈ X.on (X.cross t), X.lbd t y = x := by
  refine ⟨?_, fun x h0 h1 h2 => X.level_exact hX (hL true) (hL false) t x h0 h1 h2⟩
  obtain ⟨v, hv⟩ := hne
  refine finPres_of_action hN (P := X.slab (X.ht v) (X.ht v + 2)) ?_ ?_ (hfin _ _)
    ⟨v, ⟨le_rfl, by rw [top_vertex hv]; omega⟩, hv⟩
    (slab_conn hX (hL true) (hL false) le_rfl)
    (slab_loopFree hX' (hL' true) (hL' false) le_rfl)
  · rintro n c ⟨h1, h2⟩
    exact ⟨by rw [hN.ht]; exact h1, by unfold top; rw [hN.ht, hN.col]; exact h2⟩
  · rintro c ⟨h1, h2⟩ ε i hi
    cases ε
    · exact ⟨by rw [X.ht_bot _ _ hi]; exact h1, by rw [X.top_d_false hi]; omega⟩
    · exact ⟨by rw [X.ht_top _ _ hi]; omega, by rw [X.top_d_true hi]; exact h2⟩

end CdTwo.CubeCx

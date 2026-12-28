import CdTwo.Loops

/-!
A criterion for the links. `ConeData` ranks the cubes at a vertex, and gives each cube without
its apex a larger cube with one more direction, the apex. Removing a direction either keeps the
apex or lowers the rank. This covers a cone (all ranks zero) and a cone after pruning the
leaves of a tree. It implies both link conditions of `CubeCx.morse`, and it lifts to coverings.
-/

open Finset

namespace CdTwo

/-- A coloured cube complex without heights. -/
structure Cx (ι : Type) [LinearOrder ι] where
  Cube : Type
  col : Cube → Finset ι
  d : Bool → ι → Cube → Cube
  col_d : ∀ ε i c, i ∈ col c → col (d ε i c) = (col c).erase i
  d_comm : ∀ ε δ i j c, i ∈ col c → j ∈ col c → i ≠ j → d ε i (d δ j c) = d δ j (d ε i c)

variable {ι : Type} [LinearOrder ι]

/-- Forget the heights. -/
@[reducible] def CubeCx.cx (Y : CubeCx ι) : Cx ι := ⟨Y.Cube, Y.col, Y.d, Y.col_d, Y.d_comm⟩

/-- A covering: a map that keeps colours and faces, for which a cube has exactly one lift
containing a given lift of one of its faces. -/
structure Cx.Cover (Y X : Cx ι) where
  f : Y.Cube → X.Cube
  col : ∀ b, X.col (f b) = Y.col b
  d : ∀ ε i b, i ∈ Y.col b → f (Y.d ε i b) = X.d ε i (f b)
  lift : ∀ ε i c b, i ∈ X.col c → f b = X.d ε i c → ∃ b', f b' = c ∧ Y.d ε i b' = b
  uniq : ∀ ε i b b', i ∈ Y.col b → f b = f b' → Y.d ε i b = Y.d ε i b' → b = b'

/-- See the file header. `ε` is the kind of link: `false` for ascending, `true` for
descending. -/
structure ConeData (X : Cx ι) (ε : Bool) where
  rk : X.Cube → ℕ
  o : X.Cube → ι
  In : X.Cube → Prop
  ap : X.Cube → X.Cube
  a₁ : ∀ c, ¬ In c → o c ∉ X.col c ∧ X.col (ap c) = insert (o c) (X.col c) ∧
    X.d ε (o c) (ap c) = c ∧ In (ap c) ∧ rk (ap c) = rk c
  a₂ : ∀ c, ¬ In c → ∀ j ∈ X.col c,
    (¬ In (X.d ε j c) ∧ rk (X.d ε j c) = rk c ∧ o (X.d ε j c) = o c ∧
      ap (X.d ε j c) = X.d ε j (ap c)) ∨
    (rk (X.d ε j (ap c)) < rk c ∧ rk (X.d ε j c) < rk c)
  a₃ : ∀ c, In c → o c ∈ X.col c ∧ ¬ In (X.d ε (o c) c) ∧ ap (X.d ε (o c) c) = c ∧
    o (X.d ε (o c) c) = o c ∧ rk (X.d ε (o c) c) = rk c
  a₄ : ∀ c, In c → ∀ j ∈ X.col c, j ≠ o c →
    (In (X.d ε j c) ∧ rk (X.d ε j c) = rk c) ∨ rk (X.d ε j c) < rk c

namespace ConeData

/-- Cone data lift to coverings. -/
noncomputable def pull {Y X : Cx ι} (p : Y.Cover X) {ε : Bool} (D : ConeData X ε) :
    ConeData Y ε := by
  classical
  have ex : ∀ b, ¬ D.In (p.f b) → ∃ b', p.f b' = D.ap (p.f b) ∧ Y.d ε (D.o (p.f b)) b' = b :=
    fun b h => p.lift ε _ _ b (by rw [(D.a₁ _ h).2.1]; exact mem_insert_self _ _)
      (D.a₁ _ h).2.2.1.symm
  let ap : Y.Cube → Y.Cube := fun b => if h : D.In (p.f b) then b else (ex b h).choose
  have ap1 : ∀ b, ¬ D.In (p.f b) → p.f (ap b) = D.ap (p.f b) := fun b h => by
    simp only [ap, dite_eq_right h]; exact (ex b h).choose_spec.1
  have ap2 : ∀ b, ¬ D.In (p.f b) → Y.d ε (D.o (p.f b)) (ap b) = b := fun b h => by
    simp only [ap, dite_eq_right h]; exact (ex b h).choose_spec.2
  refine ⟨fun b => D.rk (p.f b), fun b => D.o (p.f b), fun b => D.In (p.f b), ap, ?_, ?_, ?_, ?_⟩
  · intro b h
    obtain ⟨h1, h2, h3, h4, h5⟩ := D.a₁ _ h
    exact ⟨by rwa [← p.col], by rw [← p.col, ap1 b h, h2, p.col], ap2 b h, by rw [ap1 b h]; exact h4,
      by rw [ap1 b h]; exact h5⟩
  · intro b h j hj
    have hj' : j ∈ X.col (p.f b) := by rwa [p.col]
    obtain ⟨h1, h2, h3, h4, h5⟩ := D.a₁ _ h
    have hc : Y.col (ap b) = insert (D.o (p.f b)) (Y.col b) := by
      rw [← p.col, ap1 b h, h2, p.col]
    have hja : j ∈ Y.col (ap b) := by rw [hc]; exact mem_insert_of_mem hj
    have hoa : D.o (p.f b) ∈ Y.col (ap b) := by rw [hc]; exact mem_insert_self _ _
    have hjo : j ≠ D.o (p.f b) := fun e => h1 (e ▸ hj')
    rcases D.a₂ _ h j hj' with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2⟩
    · left
      have e := p.d ε j b hj
      rw [← e] at g1 g2 g3 g4
      refine ⟨g1, g2, g3, ?_⟩
      refine p.uniq ε (D.o (p.f b)) _ _ ?_ ?_ ?_
      · rw [← p.col, ap1 _ g1, (D.a₁ _ g1).2.1, g3]; exact mem_insert_self _ _
      · rw [ap1 _ g1, g4, p.d ε j _ hja, ap1 b h]
      · have := ap2 _ g1
        rw [g3] at this
        rw [this, Y.d_comm ε ε _ j _ hoa hja hjo.symm, ap2 b h]
    · right
      rw [p.d ε j _ hja, ap1 b h, p.d ε j b hj]; exact ⟨g1, g2⟩
  · intro b h
    obtain ⟨h1, h2, h3, h4, h5⟩ := D.a₃ _ h
    have ho : D.o (p.f b) ∈ Y.col b := by rwa [← p.col]
    have e := p.d ε _ b ho
    rw [← e] at h2 h3 h4 h5
    refine ⟨ho, h2, ?_, h4, h5⟩
    refine p.uniq ε (D.o (p.f b)) _ _ ?_ ?_ ?_
    · rw [← p.col, ap1 _ h2, h3, p.col]; exact ho
    · rw [ap1 _ h2, h3]
    · have := ap2 _ h2
      rwa [h4] at this
  · intro b h j hj hjo
    have := D.a₄ _ h j (by rwa [p.col]) hjo
    rwa [← p.d ε j b hj] at this

variable {Y : CubeCx ι} {ε : Bool} (D : ConeData Y.cx ε)

include D in
lemma rk_le (c : Y.Cube) (j : ι) (hj : j ∈ Y.col c) : D.rk (Y.d ε j c) ≤ D.rk c := by
  by_cases h : D.In c
  · by_cases hjo : j = D.o c
    · subst hjo; exact (D.a₃ c h).2.2.2.2.le
    · rcases D.a₄ c h j hj hjo with h | h
      · exact h.2.le
      · exact h.le
  · rcases D.a₂ c h j hj with h | h
    · exact h.2.1.le
    · exact h.2.le

open CubeCx

lemma sgn_sq (S : Finset ι) (i : ι) : sgn S i * sgn S i = 1 := by
  unfold sgn; rw [← mul_pow]; simp

include D in
/-- Cone data make the links acyclic. -/
theorem linkExact : Y.LinkExact ε := by
  classical
  have main : ∀ m : ℕ, ∀ x ∈ Y.on {c | D.rk c < m}, Y.face ε x = 0 → ∃ y, Y.face ε y = x := by
    intro m
    induction m with
    | zero =>
      intro x hx _
      have : x = 0 := Y.on_disjoint (P := {c | D.rk c < 0}) (Q := {c | D.rk c < 0})
        (Set.disjoint_left.mpr fun c hc => absurd hc (Nat.not_lt_zero _)) hx hx
      exact ⟨0, by rw [this, map_zero]⟩
    | succ m ih =>
      let s : Y.Ch →ₗ[ℤ] Y.Ch := Finsupp.lsum ℤ fun c => LinearMap.toSpanSingleton ℤ _
        (if D.rk c = m ∧ ¬ D.In c then
          Finsupp.single (D.ap c) (sgn (insert (D.o c) (Y.col c)) (D.o c)) else 0)
      have s1 : ∀ c a, s (Finsupp.single c a) = a • (if D.rk c = m ∧ ¬ D.In c then
          Finsupp.single (D.ap c) (sgn (insert (D.o c) (Y.col c)) (D.o c)) else 0) := by
        intro c a; simp [s]
      have low : ∀ c a, D.rk c < m → (Finsupp.single c a : Y.Ch) ∈ Y.on {c | D.rk c < m} :=
        fun c a h => Finsupp.single_mem_supported ℤ a h
      -- modulo lower rank, `s` is a contraction
      have key : ∀ c, D.rk c < m + 1 →
          Y.face ε (s (Finsupp.single c 1)) + s (Y.face ε (Finsupp.single c 1)) -
            Finsupp.single c 1 ∈ Y.on {c | D.rk c < m} := by
        intro c hc
        rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | rfl
        · have z : ∀ c' a, D.rk c' < m → s (Finsupp.single c' a) = 0 := fun c' a h => by
            rw [s1, ite_eq_right (fun h' => h.ne h'.1), smul_zero]
          rw [z _ _ hlt, map_zero, zero_add, face_single, one_smul, map_sum,
            sum_eq_zero fun j hj => z _ _ (lt_of_le_of_lt (D.rk_le c j hj) hlt), zero_sub]
          exact neg_mem (low _ _ hlt)
        · by_cases hI : D.In c
          · obtain ⟨h1, h2, h3, h4, h5⟩ := D.a₃ c hI
            have : s (Y.face ε (Finsupp.single c 1)) = Finsupp.single c 1 := by
              rw [face_single, one_smul, map_sum, sum_eq_single (D.o c)]
              · have hc' : insert (D.o c) (Y.col (Y.d ε (D.o c) c)) = Y.col c := by
                  rw [Y.col_d ε _ c h1, insert_erase h1]
                rw [s1, ite_eq_left ⟨h5, h2⟩, h4, h3, hc', Finsupp.smul_single, smul_eq_mul, sgn_sq]
              · intro j hj hjo
                rw [s1, ite_eq_right, smul_zero]
                rintro ⟨a, b⟩
                rcases D.a₄ c hI j hj hjo with h | h
                · exact b h.1
                · exact h.ne a
              · exact fun h => absurd h1 h
            rw [this, s1, ite_eq_right (fun h => h.2 hI), smul_zero, map_zero, zero_add, sub_self]
            exact zero_mem _
          · obtain ⟨h1, h2, h3, h4, h5⟩ := D.a₁ c hI
            set S := Y.col c with hS
            set o := D.o c with ho
            have h2' : Y.col (D.ap c) = insert o S := h2
            have h1 : o ∉ S := h1
            have h3 : Y.d ε o (D.ap c) = c := h3
            rw [s1, ite_eq_left ⟨rfl, hI⟩, one_smul, face_single, face_single, one_smul, h2',
              sum_insert h1, map_sum, smul_add, smul_sum, Finsupp.smul_single, smul_eq_mul,
              sgn_sq, h3, add_assoc, add_sub_cancel_left, ← sum_add_distrib]
            refine Submodule.sum_mem _ fun j hj => ?_
            have hjo : j ≠ o := fun e => h1 (e ▸ hj)
            rcases D.a₂ c hI j hj with ⟨g1, g2, g3, g4⟩ | ⟨g1, g2⟩
            · have e1 : (insert o S).erase j = insert o (S.erase j) := erase_insert_of_ne hjo.symm
              have sw := sgn_swap (insert o S) (mem_insert_self o S) (mem_insert_of_mem hj) hjo.symm
              rw [erase_insert h1, e1] at sw
              have q := sgn_sq (insert o (S.erase j)) o
              rw [s1, ite_eq_left ⟨g2, g1⟩, g3, g4, Y.col_d ε j c hj, Finsupp.smul_single,
                Finsupp.smul_single, smul_eq_mul, smul_eq_mul, ← Finsupp.single_add]
              have : sgn (insert o S) o * sgn (insert o S) j +
                  sgn S j * sgn (insert o (S.erase j)) o = 0 := by
                linear_combination (-sgn (insert o S) o * sgn (insert o S) j) * q +
                  sgn (insert o (S.erase j)) o * sgn (insert o S) o * sw -
                  sgn S j * sgn (insert o (S.erase j)) o * sgn_sq (insert o S) o
              rw [this, Finsupp.single_zero]; exact zero_mem _
            · rw [s1, ite_eq_right (fun h => g2.ne h.1), smul_zero, add_zero]
              exact Submodule.smul_mem _ _ (low _ _ g1)
      intro x hx h0
      have hs : Y.face ε (s x) + s (Y.face ε x) - x ∈ Y.on {c | D.rk c < m} := by
        clear h0
        replace hx : x ∈ Submodule.span ℤ
            ((fun c => Finsupp.single c (1 : ℤ)) '' {c | D.rk c < m + 1}) := by
          rwa [← Finsupp.supported_eq_span_single]
        induction hx using Submodule.span_induction with
        | mem x hx => obtain ⟨c, hc, rfl⟩ := hx; exact key c hc
        | zero => simp
        | add x y _ _ hx hy =>
          have := add_mem hx hy
          convert this using 1; simp only [map_add]; abel
        | smul a x _ hx =>
          have := Submodule.smul_mem _ a hx
          convert this using 1; simp only [map_smul, smul_sub, smul_add]
      rw [h0, map_zero, add_zero] at hs
      obtain ⟨y, hy⟩ := ih _ hs (by rw [map_sub, h0, sub_zero, Y.face_sq])
      exact ⟨s x - y, by rw [map_sub, hy]; abel⟩
  intro x hx
  obtain ⟨m, hm⟩ := Y.exists_bound (fun c => (D.rk c : ℤ)) x
  refine main (m + 1) x (Y.on_mono (fun c hc => ?_) hm) hx
  have hc : (D.rk c : ℤ) ≤ m := hc
  show D.rk c < m + 1
  omega

include D in
/-- Cone data leave no loops in the links. -/
theorem linkLoopFree : Y.LinkLoopFree ε := by
  classical
  intro K _ k hk
  -- the label of a square, with a direction
  let κ : Y.Cube → ι → ι → K := fun c i j => if i < j then k c else (k c)⁻¹
  have κs : ∀ c i j, i ≠ j → κ c j i = (κ c i j)⁻¹ := by
    intro c i j h
    rcases lt_or_gt_of_ne h with h | h
    · simp [κ, h, h.not_gt]
    · simp [κ, h, h.not_gt]
  have tri : ∀ t i j l, i ≠ j → j ≠ l → i ≠ l → Y.col t = {i, j, l} →
      κ (Y.d ε i t) j l * κ (Y.d ε l t) i j = κ (Y.d ε j t) i l := by
    have base : ∀ t i j l, i < j → j < l → Y.col t = {i, j, l} →
        κ (Y.d ε i t) j l * κ (Y.d ε l t) i j = κ (Y.d ε j t) i l := by
      intro t i j l h1 h2 ht
      simp only [κ, h1, h2, h1.trans h2, ite_true]; exact hk t i j l h1 h2 ht
    intro t i j l h1 h2 h3 ht
    have perm : ∀ a b c : ι, ({i, j, l} : Finset ι) = {a, b, c} → Y.col t = {a, b, c} :=
      fun a b c e => ht.trans e
    rcases lt_or_gt_of_ne h1 with a | a <;> rcases lt_or_gt_of_ne h2 with b | b <;>
      rcases lt_or_gt_of_ne h3 with c | c
    · exact base t i j l a b ht
    · exact absurd (a.trans b) c.not_gt
    · have := base t i l j c b (perm _ _ _ (by ext; simp; tauto))
      rw [← this, κs _ l j h2.symm]; group
    · have := base t l i j c a (perm _ _ _ (by ext; simp; tauto))
      rw [κs _ l j h2.symm, κs _ l i h3.symm, ← this]; group
    · have := base t j i l a c (perm _ _ _ (by ext; simp; tauto))
      rw [κs _ j i h1.symm, ← this]; group
    · have := base t j l i b c (perm _ _ _ (by ext; simp; tauto))
      rw [κs _ j i h1.symm, κs _ l i h3.symm, ← this]; group
    · exact absurd (b.trans a) c.not_gt
    · have := base t l j i b a (perm _ _ _ (by ext; simp; tauto))
      rw [κs _ l j h2.symm, κs _ j i h1.symm, κs _ l i h3.symm, ← this]; group
  -- the parent of an edge, and a potential defined by going to the parent
  let J : Y.Cube → ι := fun e => if h : ∃ j, Y.col e = {j} then h.choose else D.o e
  have hJ : ∀ e j, Y.col e = {j} → J e = j := by
    intro e j h
    have ex : ∃ j, Y.col e = {j} := ⟨j, h⟩
    simp only [J, dite_eq_left ex]
    exact singleton_injective (ex.choose_spec.symm.trans h)
  let par : Y.Cube → Y.Cube := fun e => Y.d ε (J e) (D.ap e)
  let μ : Y.Cube → ℕ := fun e => 2 * D.rk e + if D.In e then 0 else 1
  let q : Y.Cube → K := (measure μ).wf.fix fun e rec =>
    if h : ¬ D.In e ∧ μ (par e) < μ e then rec (par e) h.2 * (κ (D.ap e) (D.o e) (J e))⁻¹ else 1
  have law : ∀ e j, ¬ D.In e → Y.col e = {j} →
      q e = q (Y.d ε j (D.ap e)) * (κ (D.ap e) (D.o e) j)⁻¹ := by
    intro e j h hj
    have hje := hJ e j hj
    have hμ : μ (par e) < μ e := by
      have hm : j ∈ Y.col e := by rw [hj]; exact mem_singleton_self j
      show 2 * D.rk (Y.d ε (J e) (D.ap e)) +
        (if D.In (Y.d ε (J e) (D.ap e)) then 0 else 1) < 2 * D.rk e + (if D.In e then 0 else 1)
      rw [hje, ite_eq_right h]
      rcases D.a₂ e h j hm with ⟨g1, g2, -, g4⟩ | ⟨g1, -⟩
      · obtain ⟨-, -, -, h4, h5⟩ := D.a₁ _ g1
        have h4 : D.In (Y.d ε j (D.ap e)) := by rw [g4] at h4; exact h4
        have h5 : D.rk (Y.d ε j (D.ap e)) = D.rk e := by rw [g4] at h5; exact h5.trans g2
        rw [ite_eq_left h4, h5]; omega
      · have g1 : D.rk (Y.d ε j (D.ap e)) < D.rk e := g1
        split_ifs <;> omega
    have := (measure μ).wf.fix_eq (fun e rec =>
      if h : ¬ D.In e ∧ μ (par e) < μ e then rec (par e) h.2 * (κ (D.ap e) (D.o e) (J e))⁻¹ else 1) e
    rw [dite_eq_left ⟨h, hμ⟩] at this
    refine this.trans ?_
    show q (Y.d ε (J e) (D.ap e)) * (κ (D.ap e) (D.o e) (J e))⁻¹ = _
    rw [hje]
  -- squares that contain their apex
  have rI : ∀ c i j, i ≠ j → Y.col c = {i, j} → D.In c →
      κ c i j = (q (Y.d ε i c))⁻¹ * q (Y.d ε j c) := by
    have half : ∀ c i j, i ≠ j → Y.col c = {i, j} → D.In c → D.o c = i →
        κ c i j = (q (Y.d ε i c))⁻¹ * q (Y.d ε j c) := by
      intro c i j hij hc hI ho
      obtain ⟨h1, h2, h3, h4, -⟩ := D.a₃ c hI
      rw [ho] at h1 h2 h3 h4
      have he : Y.col (Y.d ε i c) = {j} := by
        rw [Y.col_d ε i c h1, hc]; ext x; simp only [mem_erase, mem_insert, mem_singleton]; grind
      have := law _ j h2 he
      have h3 : D.ap (Y.d ε i c) = c := h3
      have h4 : D.o (Y.d ε i c) = i := h4
      rw [h3, h4] at this
      rw [this]; group
    intro c i j hij hc hI
    have : D.o c = i ∨ D.o c = j := by
      have := (D.a₃ c hI).1
      have e : Y.cx.col c = {i, j} := hc
      rw [e] at this; simpa using this
    rcases this with h | h
    · exact half c i j hij hc hI h
    · have := half c j i hij.symm (by rw [hc, pair_comm]) hI h
      rw [κs c j i hij.symm, this]; group
  have rel : ∀ m c, D.rk c < m → ∀ i j, i ≠ j → Y.col c = {i, j} →
      κ c i j = (q (Y.d ε i c))⁻¹ * q (Y.d ε j c) := by
    intro m
    induction m with
    | zero => intro c h; exact absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro c hcm i j hij hc
      by_cases hI : D.In c
      · exact rI c i j hij hc hI
      · obtain ⟨h1, h2, h3, -, -⟩ := D.a₁ c hI
        set t := D.ap c
        set o := D.o c
        have h1 : o ∉ Y.col c := h1
        have h2 : Y.col t = insert o (Y.col c) := h2
        have h3 : Y.d ε o t = c := h3
        have hoi : i ≠ o := fun e => h1 (by rw [hc, ← e]; simp)
        have hoj : j ≠ o := fun e => h1 (by rw [hc, ← e]; simp)
        have mi : i ∈ Y.col c := by rw [hc]; simp
        have mj : j ∈ Y.col c := by rw [hc]; simp
        have ti : i ∈ Y.col t := by rw [h2]; exact mem_insert_of_mem mi
        have tj : j ∈ Y.col t := by rw [h2]; exact mem_insert_of_mem mj
        have t0 : o ∈ Y.col t := by rw [h2]; exact mem_insert_self _ _
        have side : ∀ l ∈ Y.col c, ∀ a b, a ≠ b → Y.col (Y.d ε l t) = {a, b} →
            κ (Y.d ε l t) a b = (q (Y.d ε a (Y.d ε l t)))⁻¹ * q (Y.d ε b (Y.d ε l t)) := by
          intro l hl a b hab hcol
          rcases D.a₂ c hI l hl with ⟨g1, -, -, g4⟩ | ⟨g1, -⟩
          · refine rI _ a b hab hcol ?_
            have := (D.a₁ _ g1).2.2.2.1
            rw [g4] at this; exact this
          · exact ih _ (lt_of_lt_of_le g1 (Nat.lt_succ_iff.mp hcm)) a b hab hcol
        have ci : Y.col (Y.d ε i t) = {o, j} := by
          rw [Y.col_d ε i t ti, h2, hc]; ext x
          simp only [mem_erase, mem_insert, mem_singleton]; grind
        have cj : Y.col (Y.d ε j t) = {i, o} := by
          rw [Y.col_d ε j t tj, h2, hc]; ext x
          simp only [mem_erase, mem_insert, mem_singleton]; grind
        have T := tri t i o j hoi hoj.symm hij (by
          rw [h2, hc]; ext x; simp only [mem_insert, mem_singleton]; tauto)
        rw [side i mi o j hoj.symm ci, side j mj i o hoi cj, h3,
          Y.d_comm ε ε o i t t0 ti hoi.symm, Y.d_comm ε ε o j t t0 tj hoj.symm, h3,
          Y.d_comm ε ε j i t tj ti hij.symm] at T
        rw [← T]; group
  refine ⟨q, fun c i j hij hc => ?_⟩
  have := rel (D.rk c + 1) c (Nat.lt_succ_self _) i j hij.ne hc
  simpa only [κ, hij, ite_true] using this

end ConeData
end CdTwo

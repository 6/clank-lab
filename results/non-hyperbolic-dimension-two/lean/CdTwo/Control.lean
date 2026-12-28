import CdTwo.Level

/-!
Controls for `CubeCx.morse`.

Positive: the three-torus built from three directed triangles. Its universal cover is the
standard cubing `Z ^ 3` with height the sum of the coordinates, and the group is `(3 Z) ^ 3`.
Every hypothesis is proved, so they can hold together.

Negative: a tree with one ray from below and two rays going up. One ascending link is two separate
points. Every other hypothesis on homology and loops holds, and the conclusion fails.
-/

open Finset

namespace CdTwo.Control

open CubeCx

section grid

variable (ι : Type) [LinearOrder ι] [Fintype ι]

/-- The standard cubing of `Z ^ ι`: a cube is its lowest corner with a set of directions. -/
@[reducible] def grid : CubeCx ι where
  Cube := (ι → ℤ) × Finset ι
  col := fun c => c.2
  d := fun ε i c => (if ε then Function.update c.1 i (c.1 i + 1) else c.1, c.2.erase i)
  ht := fun c => ∑ i, c.1 i
  col_d := fun ε i c _ => rfl
  d_comm := by
    rintro ε δ i j ⟨v, S⟩ - - hij
    have e : (S.erase j).erase i = (S.erase i).erase j := erase_right_comm
    cases ε <;> cases δ <;> simp [e, Function.update_of_ne hij, Function.update_of_ne hij.symm,
      Function.update_comm hij]
  ht_bot := fun i c _ => rfl
  ht_top := by
    rintro i ⟨v, S⟩ -
    simp only [ite_true]
    rw [sum_update_of_mem (mem_univ i), ← add_sum_erase _ _ (mem_univ i), sdiff_singleton_eq_erase]
    ring

/-- Partial products along the integers. -/
lemma exists_integ {K : Type} [Group K] (f : ℤ → K) :
    ∃ G : ℤ → K, G 0 = 1 ∧ ∀ n, G (n + 1) = G n * f n := by
  let P : ℕ → K := fun n => Nat.rec 1 (fun n a => a * f n) n
  let M : ℕ → K := fun n => Nat.rec 1 (fun n a => a * (f (-(n + 1 : ℕ)))⁻¹) n
  refine ⟨fun n => match n with | .ofNat n => P n | .negSucc n => M (n + 1), rfl, ?_⟩
  rintro (n | n)
  · rfl
  · cases n with
    | zero => show (1 : K) = 1 * (f (-(0 + 1 : ℕ)))⁻¹ * f (Int.negSucc 0); simp
    | succ n =>
      show M (n + 1) = M (n + 1) * (f (-((n + 1 : ℕ) + 1 : ℕ)))⁻¹ * f (Int.negSucc (n + 1))
      rw [show Int.negSucc (n + 1) = -((n + 1 : ℕ) + 1 : ℕ) from rfl]; group

theorem grid_loopFree : (grid ι).LoopFree Set.univ := by
  classical
  intro K _ g hg
  choose I hI0 hI using fun f : ℤ → K => exists_integ f
  -- kill the directions one at a time
  have key : ∀ U : Finset ι, ∃ p : (ι → ℤ) → K, ∀ v, ∀ j ∈ U,
      g (v, {j}) = (p v)⁻¹ * p (Function.update v j (v j + 1)) := by
    intro U
    induction U using Finset.induction_on with
    | empty => exact ⟨1, by simp⟩
    | insert i U hiU ih =>
      obtain ⟨p, hp⟩ := ih
      let h : (ι → ℤ) → ι → K := fun v j => p v * g (v, {j}) * (p (Function.update v j (v j + 1)))⁻¹
      have hU : ∀ v, ∀ j ∈ U, h v j = 1 := fun v j hj => by simp only [h]; rw [hp v j hj]; group
      have sq : ∀ v j, j ≠ i → h v i * h (Function.update v i (v i + 1)) j =
          h v j * h (Function.update v j (v j + 1)) i := by
        intro v j hj
        have r := hg (v, {i, j}) (Set.mem_univ _) i j hj.symm rfl
        have e1 : ({i, j} : Finset ι).erase j = {i} := by
          ext x; simp only [mem_erase, mem_insert, mem_singleton]
          constructor
          · rintro ⟨a, b | b⟩ <;> [exact b; exact absurd b a]
          · rintro rfl; exact ⟨hj.symm, Or.inl rfl⟩
        have e2 : ({i, j} : Finset ι).erase i = {j} := by
          ext x; simp only [mem_erase, mem_insert, mem_singleton]
          constructor
          · rintro ⟨a, b | b⟩ <;> [exact absurd b a; exact b]
          · rintro rfl; exact ⟨hj, Or.inr rfl⟩
        simp only [e1, e2, ite_true, Bool.false_eq_true, ite_false] at r
        simp only [h, Function.update_of_ne hj, Function.update_of_ne hj.symm,
          Function.update_comm hj]
        calc _ = p v * (g (v, {i}) * g (Function.update v i (v i + 1), {j})) *
              (p (Function.update (Function.update v i (v i + 1)) j (v j + 1)))⁻¹ := by group
          _ = _ := by rw [r]; group
      let q : (ι → ℤ) → K := fun v => I (fun n => h (Function.update v i n) i) (v i)
      have hq : ∀ v, q (Function.update v i (v i + 1)) = q v * h v i := by
        intro v
        have := hI (fun n => h (Function.update v i n) i) (v i)
        simp only [Function.update_eq_self] at this
        simp only [q, Function.update_idem, Function.update_self]
        exact this
      have hq' : ∀ v, ∀ j ∈ U, q (Function.update v j (v j + 1)) = q v := by
        intro v j hj
        have hji : j ≠ i := fun e => hiU (e ▸ hj)
        have : (fun n => h (Function.update (Function.update v j (v j + 1)) i n) i) =
            fun n => h (Function.update v i n) i := by
          funext n
          have := sq (Function.update v i n) j hji
          rw [hU _ j hj, hU _ j hj, mul_one, one_mul, Function.update_of_ne hji,
            Function.update_comm hji.symm] at this
          exact this.symm
        simp only [q, this, Function.update_of_ne hji.symm]
      refine ⟨fun v => q v * p v, fun v j hj => ?_⟩
      show g (v, {j}) = (q v * p v)⁻¹ *
        (q (Function.update v j (v j + 1)) * p (Function.update v j (v j + 1)))
      rcases mem_insert.mp hj with rfl | hj
      · rw [hq]; simp only [h]; group
      · rw [hq' v j hj, hp v j hj]; group
  obtain ⟨p, hp⟩ := key univ
  refine ⟨fun c => p c.1, ?_⟩
  rintro ⟨v, S⟩ - i (rfl : S = {i})
  simpa [grid] using hp v i (mem_univ i)

variable {ι}

/-- A primitive of a sequence indexed by the integers. -/
lemma exists_prim {A : Type} [AddCommGroup A] (f : ℤ → A) :
    ∃ G : ℤ → A, G 0 = 0 ∧ ∀ n, G (n + 1) = G n + f n :=
  exists_integ (K := Multiplicative A) f

omit [Fintype ι] in
lemma sgn_sq (S : Finset ι) (i : ι) : sgn S i * sgn S i = 1 := by
  unfold sgn; rw [← mul_pow]; simp

/-- The basis chain of one cube. -/
noncomputable def gs (v : ι → ℤ) (S : Finset ι) : (grid ι).Ch :=
  Finsupp.single (v, S) 1

/-- The linear map with given values on cubes. -/
noncomputable def ext {A : Type} [AddCommGroup A] (F : (ι → ℤ) → Finset ι → A) :
    (grid ι).Ch →ₗ[ℤ] A :=
  Finsupp.lsum ℤ fun c : (grid ι).Cube => LinearMap.toSpanSingleton ℤ _ (F c.1 c.2)

lemma ext_gs {A : Type} [AddCommGroup A] (F : (ι → ℤ) → Finset ι → A) (v : ι → ℤ)
    (S : Finset ι) : ext F (gs v S) = F v S := by
  unfold ext gs; rw [Finsupp.lsum_single]; simp

lemma hom_ext {A : Type} [AddCommGroup A] {f g : (grid ι).Ch →ₗ[ℤ] A}
    (h : ∀ v S, f (gs v S) = g (gs v S)) : f = g := by
  apply Finsupp.lhom_ext'; intro c; apply LinearMap.ext_ring; exact h c.1 c.2

lemma face_gs (ε : Bool) (v : ι → ℤ) (S : Finset ι) : (grid ι).face ε (gs v S) =
    ∑ j ∈ S, sgn S j • gs (if ε then Function.update v j (v j + 1) else v) (S.erase j) := by
  unfold gs; rw [face_single, one_smul]
  refine sum_congr rfl fun j _ => ?_
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- Collapse of the coordinate `i` to zero: a chain homotopy. -/
lemma collapse (i : ι) : ∃ T π : (grid ι).Ch →ₗ[ℤ] (grid ι).Ch,
    (∀ x, (grid ι).bd (T x) + T ((grid ι).bd x) = x - π x) ∧
    ∀ v S, π (gs v S) = if i ∈ S then 0 else gs (Function.update v i 0) S := by
  classical
  choose J hJ0 hJ using fun f : ℤ → (grid ι).Ch => exists_prim f
  let W : (ι → ℤ) → Finset ι → ℤ → (grid ι).Ch := fun v S =>
    J fun n => gs (Function.update v i n) (insert i S)
  have W0 : ∀ v S, W v S 0 = 0 := fun v S => hJ0 _
  have W1 : ∀ v S n, W v S (n + 1) =
      W v S n + gs (Function.update v i n) (insert i S) := fun v S n => hJ _ n
  have Wu : ∀ v S m, W (Function.update v i m) S = W v S := by
    intro v S m; simp only [W, Function.update_idem]
  let T : (grid ι).Ch →ₗ[ℤ] (grid ι).Ch :=
    ext fun v S => if i ∈ S then 0 else sgn (insert i S) i • W v S (v i)
  let π : (grid ι).Ch →ₗ[ℤ] (grid ι).Ch :=
    ext fun v S => if i ∈ S then 0 else gs (Function.update v i 0) S
  have T1 : ∀ v S, T (gs v S) = if i ∈ S then 0 else sgn (insert i S) i • W v S (v i) :=
    fun v S => ext_gs _ v S
  have π1 : ∀ v S, π (gs v S) = if i ∈ S then 0 else gs (Function.update v i 0) S :=
    fun v S => ext_gs _ v S
  refine ⟨T, π, ?_, π1⟩
  have key : ∀ v S, (grid ι).bd (T (gs v S)) + T ((grid ι).bd (gs v S)) =
      gs v S - π (gs v S) := by
    intro v S
    by_cases hi : i ∈ S
    · have f : ∀ ε, T ((grid ι).face ε (gs v S)) =
          W v (S.erase i) (if ε then v i + 1 else v i) := by
        intro ε
        rw [face_gs, map_sum, sum_eq_single i]
        · rw [map_smul, T1, ite_eq_right (notMem_erase i S), insert_erase hi, smul_smul, sgn_sq,
            one_smul]
          cases ε
          · rfl
          · simp only [ite_true, Function.update_self, Wu]
        · intro j hj hji
          rw [map_smul, T1, ite_eq_left (mem_erase.mpr ⟨hji.symm, hi⟩), smul_zero]
        · exact fun h => absurd hi h
      rw [T1, ite_eq_left hi, map_zero, zero_add, bd, LinearMap.sub_apply, map_sub, f, f, π1, ite_eq_left hi]
      simp only [ite_true, Bool.false_eq_true, ite_false, W1, insert_erase hi,
        Function.update_eq_self]
      abel
    · have main : ∀ n : ℤ, (grid ι).bd (T (gs (Function.update v i n) S)) +
          T ((grid ι).bd (gs (Function.update v i n) S)) =
          gs (Function.update v i n) S - gs (Function.update v i 0) S := by
        let σ := sgn (insert i S) i
        let k : ι → ℤ := fun j => sgn S j * sgn (insert i (S.erase j)) i
        have A : ∀ n, T (gs (Function.update v i n) S) = σ • W v S n := by
          intro n; rw [T1, ite_eq_right hi, Wu, Function.update_self]
        have B : ∀ ε n, T ((grid ι).face ε (gs (Function.update v i n) S)) =
            ∑ j ∈ S, k j • W (if ε then Function.update v j (v j + 1) else v) (S.erase j) n := by
          intro ε n
          rw [face_gs, map_sum]
          refine sum_congr rfl fun j hj => ?_
          have hji : j ≠ i := fun e => hi (e ▸ hj)
          rw [map_smul, T1, ite_eq_right (fun h => hi (mem_of_mem_erase h)), smul_smul]
          cases ε
          · simp only [Bool.false_eq_true, ite_false, Wu, Function.update_self, k]
          · simp only [ite_true, Function.update_of_ne hji, Function.update_comm hji.symm, Wu,
              Function.update_self, k]
        have C : ∀ ε n, (grid ι).face ε (gs (Function.update v i n) (insert i S)) =
            σ • gs (Function.update v i (if ε then n + 1 else n)) S -
            σ • ∑ j ∈ S, k j • gs (Function.update (if ε then Function.update v j (v j + 1) else v)
              i n) (insert i (S.erase j)) := by
          intro ε n
          rw [face_gs, sum_insert hi, erase_insert hi, sub_eq_add_neg, smul_sum, ← sum_neg_distrib]
          congr 1
          · cases ε
            · simp only [Bool.false_eq_true, ite_false, σ]
            · simp only [ite_true, Function.update_self, Function.update_idem, σ]
          · refine sum_congr rfl fun j hj => ?_
            have hji : j ≠ i := fun e => hi (e ▸ hj)
            have e1 : (insert i S).erase j = insert i (S.erase j) := erase_insert_of_ne hji.symm
            have sw := sgn_swap (insert i S) (mem_insert_self i S) (mem_insert_of_mem hj) hji.symm
            rw [erase_insert hi, e1] at sw
            have e2 : sgn (insert i S) j = -(σ * k j) := by
              have q := sgn_sq (insert i (S.erase j)) i
              simp only [σ, k]
              linear_combination (-sgn (insert i S) j) * q + sgn (insert i (S.erase j)) i * sw
            rw [e1, e2, neg_smul, mul_smul]
            cases ε
            · simp only [Bool.false_eq_true, ite_false]
            · simp only [ite_true, Function.update_of_ne hji, Function.update_comm hji.symm]
        have step : ∀ n : ℤ, (grid ι).bd (T (gs (Function.update v i (n + 1)) S)) +
            T ((grid ι).bd (gs (Function.update v i (n + 1)) S)) -
            gs (Function.update v i (n + 1)) S =
            (grid ι).bd (T (gs (Function.update v i n) S)) +
            T ((grid ι).bd (gs (Function.update v i n) S)) - gs (Function.update v i n) S := by
          intro n
          have σσ : ∀ x : (grid ι).Ch, σ • σ • x = x := by
            intro x; rw [smul_smul, sgn_sq, one_smul]
          have b1 : (grid ι).bd (T (gs (Function.update v i (n + 1)) S)) =
              (grid ι).bd (T (gs (Function.update v i n) S)) +
              σ • (grid ι).bd (gs (Function.update v i n) (insert i S)) := by
            rw [A, A, W1, smul_add, map_add, map_smul, map_smul]
          have b3 : ∀ ε, T ((grid ι).face ε (gs (Function.update v i (n + 1)) S)) =
              T ((grid ι).face ε (gs (Function.update v i n) S)) +
              ∑ j ∈ S, k j • gs (Function.update (if ε then Function.update v j (v j + 1) else v)
                i n) (insert i (S.erase j)) := by
            intro ε; rw [B, B, ← sum_add_distrib]
            exact sum_congr rfl fun j _ => by rw [W1, smul_add]
          rw [b1]
          simp only [bd, LinearMap.sub_apply, map_sub, b3, C, smul_sub, σσ, ite_true,
            Bool.false_eq_true, ite_false]
          abel
        have base : (grid ι).bd (T (gs (Function.update v i 0) S)) +
            T ((grid ι).bd (gs (Function.update v i 0) S)) = 0 := by
          rw [A, W0, smul_zero, map_zero, zero_add, bd, LinearMap.sub_apply, map_sub, B, B]
          simp only [W0, smul_zero, sum_const_zero, sub_zero]
        have all : ∀ n : ℤ, (grid ι).bd (T (gs (Function.update v i n) S)) +
            T ((grid ι).bd (gs (Function.update v i n) S)) - gs (Function.update v i n) S =
            - gs (Function.update v i 0) S := by
          intro n
          induction n using Int.induction_on with
          | zero => rw [base, zero_sub]
          | succ n ih => rw [step, ih]
          | pred n ih => rw [← ih, ← step]; simp only [sub_add_cancel]
        intro n
        have := all n
        rw [sub_eq_iff_eq_add] at this
        rw [this]; abel
      have := main (v i)
      rw [Function.update_eq_self] at this
      rw [this, π1, ite_eq_right hi]
  intro x
  have : (grid ι).bd ∘ₗ T + T ∘ₗ (grid ι).bd = LinearMap.id - π := hom_ext key
  exact congrArg (fun g : (grid ι).Ch →ₗ[ℤ] (grid ι).Ch => g x) this

/-- The grid has the homology of a point. -/
theorem grid_acyclic : (grid ι).Acyclic := by
  rw [acyclic_iff]
  classical
  choose T π hT hπ using collapse (ι := ι)
  -- collapse the directions of `U` one at a time
  have main : ∀ U : Finset ι, ∃ P : (grid ι).Ch →ₗ[ℤ] (grid ι).Ch,
      (∀ x, (grid ι).bd x = 0 → (grid ι).bd (P x) = 0 ∧ ∃ y, (grid ι).bd y = x - P x) ∧
      ∀ v S, P (gs v S) =
        if Disjoint U S then gs (fun j => if j ∈ U then 0 else v j) S else 0 := by
    intro U
    induction U using Finset.induction_on with
    | empty => exact ⟨LinearMap.id, fun x hx => ⟨hx, 0, by simp⟩, by simp⟩
    | insert i U hi ih =>
      obtain ⟨P, h1, h2⟩ := ih
      refine ⟨π i ∘ₗ P, fun x hx => ?_, fun v S => ?_⟩
      · obtain ⟨hP, y, hy⟩ := h1 x hx
        have := hT i (P x)
        rw [hP, map_zero, add_zero] at this
        have e : π i (P x) = P x - (grid ι).bd (T i (P x)) := by rw [this]; abel
        refine ⟨?_, y + T i (P x), ?_⟩
        · rw [LinearMap.comp_apply, e, map_sub, hP, bd_bd, sub_zero]
        · rw [LinearMap.comp_apply, map_add, hy, this]; abel
      · rw [LinearMap.comp_apply, h2]
        by_cases hU : Disjoint U S
        · rw [ite_eq_left hU, hπ]
          by_cases hS : i ∈ S
          · rw [ite_eq_left hS, ite_eq_right]; simp [hS]
          · rw [ite_eq_right hS, ite_eq_left (by simp [hS, hU])]
            congr 1; funext j
            by_cases hj : j = i
            · subst hj; simp
            · simp [hj]
        · rw [ite_eq_right hU, map_zero, ite_eq_right]
          simp [hU]
  obtain ⟨P, h1, h2⟩ := main univ
  intro x hx hx'
  obtain ⟨_, y, hy⟩ := h1 x hx
  refine ⟨y, ?_⟩
  have hP : P = (LinearMap.toSpanSingleton ℤ _ (gs 0 ∅)) ∘ₗ (grid ι).aug := by
    apply hom_ext; intro v S
    rw [h2, LinearMap.comp_apply]
    have : (grid ι).aug (gs v S) = if S = ∅ then 1 else 0 := aug_single _ _ _
    rw [this]
    by_cases hS : S = ∅
    · subst hS; simp; rfl
    · have : ¬ Disjoint univ S := by
        intro h; apply hS; ext a; simpa using fun ha => Finset.disjoint_left.mp h (mem_univ a) ha
      rw [ite_eq_right this, ite_eq_right hS, map_zero]
  rw [hy, hP, LinearMap.comp_apply, hx', map_zero, sub_zero]

/-- Step up in direction `i` for the upper faces, nothing for the lower ones. -/
def dv (ε : Bool) (i : ι) (v : ι → ℤ) : ι → ℤ := if ε then Function.update v i (v i + 1) else v

/-- The inverse step. -/
def lf (ε : Bool) (i : ι) (v : ι → ℤ) : ι → ℤ := if ε then Function.update v i (v i - 1) else v

omit [Fintype ι] in
lemma dv_lf (ε : Bool) (i : ι) (v : ι → ℤ) : dv ε i (lf ε i v) = v := by
  cases ε <;> simp [dv, lf]

omit [Fintype ι] in
lemma lf_dv (ε : Bool) (i : ι) (v : ι → ℤ) : lf ε i (dv ε i v) = v := by
  cases ε <;> simp [dv, lf]

omit [Fintype ι] in
lemma dv_lf_ne (ε : Bool) {i o : ι} (h : i ≠ o) (v : ι → ℤ) :
    dv ε i (lf ε o v) = lf ε o (dv ε i v) := by
  cases ε
  · rfl
  · simp only [dv, lf, ite_true, Function.update_of_ne h, Function.update_of_ne h.symm]
    rw [Function.update_comm h.symm]

/-- The links of the grid, coned off from the direction `o`, have no homology. -/
theorem grid_linkExact (o : ι) (ε : Bool) : (grid ι).LinkExact ε := by
  classical
  let s : (grid ι).Ch →ₗ[ℤ] (grid ι).Ch :=
    ext fun v S => if o ∈ S then 0 else sgn (insert o S) o • gs (lf ε o v) (insert o S)
  have s1 : ∀ v S, s (gs v S) =
      if o ∈ S then 0 else sgn (insert o S) o • gs (lf ε o v) (insert o S) :=
    fun v S => ext_gs _ v S
  have f1 : ∀ v S, (grid ι).face ε (gs v S) = ∑ j ∈ S, sgn S j • gs (dv ε j v) (S.erase j) :=
    fun v S => face_gs ε v S
  have key : (grid ι).face ε ∘ₗ s + s ∘ₗ (grid ι).face ε = LinearMap.id := by
    apply hom_ext; intro v S
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply]
    by_cases hi : o ∈ S
    · rw [s1, ite_eq_left hi, map_zero, zero_add, f1, map_sum, sum_eq_single o]
      · rw [map_smul, s1, ite_eq_right (notMem_erase o S), insert_erase hi, smul_smul, sgn_sq,
          one_smul, lf_dv]
      · intro j hj hji
        rw [map_smul, s1, ite_eq_left (mem_erase.mpr ⟨hji.symm, hi⟩), smul_zero]
      · exact fun h => absurd hi h
    · rw [s1, ite_eq_right hi, map_smul, f1, f1, sum_insert hi, erase_insert hi, smul_add,
        smul_smul, sgn_sq, one_smul, dv_lf, map_sum, add_assoc, smul_sum, ← sum_add_distrib,
        sum_eq_zero, add_zero]
      intro j hj
      have hji : j ≠ o := fun e => hi (e ▸ hj)
      have e1 : (insert o S).erase j = insert o (S.erase j) := erase_insert_of_ne hji.symm
      have sw := sgn_swap (insert o S) (mem_insert_self o S) (mem_insert_of_mem hj) hji.symm
      rw [erase_insert hi, e1] at sw
      have q := sgn_sq (insert o (S.erase j)) o
      rw [map_smul, s1, ite_eq_right (fun h => hi (mem_of_mem_erase h)), e1, dv_lf_ne ε hji,
        smul_smul, smul_smul, ← add_smul]
      have : sgn (insert o S) o * sgn (insert o S) j +
          sgn S j * sgn (insert o (S.erase j)) o = 0 := by
        linear_combination (-sgn (insert o S) o * sgn (insert o S) j) * q +
          sgn (insert o (S.erase j)) o * sgn (insert o S) o * sw -
          sgn S j * sgn (insert o (S.erase j)) o * sgn_sq (insert o S) o
      rw [this, zero_smul]
  intro x hx
  refine ⟨s x, ?_⟩
  have := congrArg (fun g : (grid ι).Ch →ₗ[ℤ] (grid ι).Ch => g x) key
  simpa [hx] using this

omit [Fintype ι] in
lemma pair_erase {i j : ι} (h : i ≠ j) :
    ({i, j} : Finset ι).erase i = {j} ∧ ({i, j} : Finset ι).erase j = {i} := by
  constructor <;> ext x <;> simp only [mem_erase, mem_insert, mem_singleton] <;> grind

/-- The links of the grid, coned off from the least direction `o`, have no loops. -/
theorem grid_linkLoopFree (o : ι) (ho : ∀ i, o ≤ i) (ε : Bool) : (grid ι).LinkLoopFree ε := by
  classical
  intro K _ k hk
  have hk' : ∀ v i j l, i < j → j < l → k (dv ε i v, ({i, j, l} : Finset ι).erase i) *
      k (dv ε l v, ({i, j, l} : Finset ι).erase l) = k (dv ε j v, ({i, j, l} : Finset ι).erase j) :=
    fun v i j l h1 h2 => hk (v, {i, j, l}) i j l h1 h2 rfl
  refine ⟨fun e => if e.2 = {o} then 1 else (k (lf ε o e.1, insert o e.2))⁻¹, ?_⟩
  rintro ⟨v, S⟩ i j hij (hS : S = {i, j})
  subst hS
  obtain ⟨e1, e2⟩ := pair_erase hij.ne
  show k (v, {i, j}) = (if ({i, j} : Finset ι).erase i = {o} then 1 else
      (k (lf ε o (dv ε i v), insert o (({i, j} : Finset ι).erase i)))⁻¹)⁻¹ *
    (if ({i, j} : Finset ι).erase j = {o} then 1 else
      (k (lf ε o (dv ε j v), insert o (({i, j} : Finset ι).erase j)))⁻¹)
  have hj : j ≠ o := fun e => absurd (ho i) (not_le.mpr (e ▸ hij))
  rw [e1, e2, ite_eq_right (by simpa using hj), inv_inv]
  by_cases hi : i = o
  · subst hi; rw [ite_eq_left rfl, mul_one, lf_dv]
  · rw [ite_eq_right (by simpa using hi)]
    have hoi : o < i := lt_of_le_of_ne (ho i) (Ne.symm hi)
    have := hk' (lf ε o v) o i j hoi hij
    have a1 : ({o, i, j} : Finset ι).erase o = {i, j} := by
      ext x; simp only [mem_erase, mem_insert, mem_singleton]; grind
    have a2 : ({o, i, j} : Finset ι).erase j = {o, i} := by
      ext x; simp only [mem_erase, mem_insert, mem_singleton]; grind
    have a3 : ({o, i, j} : Finset ι).erase i = {o, j} := by
      ext x; simp only [mem_erase, mem_insert, mem_singleton]; grind
    rw [a1, a2, a3, dv_lf, dv_lf_ne ε hj, dv_lf_ne ε hi] at this
    rw [← this]; group

end grid

section torus

/-- The part of `(3 Z) ^ 3` with coordinate sum zero. -/
def per : AddSubgroup (Fin 3 → ℤ) where
  carrier := {w | (∀ i, 3 ∣ w i) ∧ ∑ i, w i = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨h1, h2⟩ ⟨h3, h4⟩
    exact ⟨fun i => dvd_add (h1 i) (h3 i), by simp [sum_add_distrib, h2, h4]⟩
  neg_mem' := by
    rintro a ⟨h1, h2⟩
    exact ⟨fun i => by simpa using h1 i, by simp [h2]⟩

/-- The kernel of the height map on the fundamental group of the torus. -/
abbrev N := Multiplicative per

/-- Translations. -/
@[reducible] def act : MulAction N (grid (Fin 3)).Cube where
  smul n c := ((Multiplicative.toAdd n : per).1 + c.1, c.2)
  one_smul c := by
    show (((0 : per) : Fin 3 → ℤ) + c.1, c.2) = c
    simp
  mul_smul a b c := by
    show ((((Multiplicative.toAdd a + Multiplicative.toAdd b : per)) : Fin 3 → ℤ) + c.1, c.2) = _
    exact Prod.ext (by simp only [AddSubgroup.coe_add, add_assoc]; rfl) rfl

attribute [local instance] act

lemma smul_def (n : N) (v : Fin 3 → ℤ) (S : Finset (Fin 3)) :
    (n • ((v, S) : (grid (Fin 3)).Cube) : (grid (Fin 3)).Cube) =
      ((Multiplicative.toAdd n : per).1 + v, S) := rfl

lemma torus_acts : (grid (Fin 3)).Acts N where
  col _ _ := rfl
  d := by
    rintro n ε i ⟨v, S⟩ -
    rw [smul_def]
    show (dv ε i _, _) = ((Multiplicative.toAdd n : per).1 + dv ε i v, _)
    refine Prod.ext ?_ rfl
    cases ε
    · rfl
    · funext j
      by_cases h : j = i
      · subst h; simp [dv, add_assoc]
      · simp [dv, h]
  ht := by
    rintro n ⟨v, S⟩
    show ∑ i, ((Multiplicative.toAdd n : per).1 + v) i = ∑ i, v i
    simp only [Pi.add_apply, sum_add_distrib, (Multiplicative.toAdd n : per).2.2, zero_add]
  free := by
    rintro n ⟨v, S⟩ - h
    have : (Multiplicative.toAdd n : per).1 + v = v := congrArg Prod.fst h
    have h0 : (Multiplicative.toAdd n : per).1 = 0 := by simpa using this
    exact Multiplicative.toAdd.injective (Subtype.ext h0)

lemma torus_finite (a b : ℤ) :
    (Quotient.mk (MulAction.orbitRel N (grid (Fin 3)).Cube) '' (grid (Fin 3)).slab a b).Finite := by
  let r : (ℤ × ℤ × ℤ) × Finset (Fin 3) → (grid (Fin 3)).Cube :=
    fun p => (![p.1.1, p.1.2.1, p.1.2.2 - p.1.1 - p.1.2.1], p.2)
  have hF : (((Set.Icc 0 2 ×ˢ Set.Icc 0 2 ×ˢ Set.Icc a b : Set (ℤ × ℤ × ℤ))) ×ˢ (Set.univ : Set (Finset (Fin 3)))).Finite :=
    ((Set.finite_Icc _ _).prod ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _))).prod Set.finite_univ
  refine (hF.image fun p => Quotient.mk (MulAction.orbitRel N (grid (Fin 3)).Cube) (r p)).subset ?_
  rintro _ ⟨⟨v, S⟩, ⟨h1, h2⟩, rfl⟩
  have h1' : a ≤ ∑ i, v i := h1
  have h2' : ∑ i, v i + (S.card : ℤ) ≤ b := h2
  rw [Fin.sum_univ_three] at h1' h2'
  refine ⟨((v 0 % 3, v 1 % 3, v 0 + v 1 + v 2), S), ⟨⟨⟨by show 0 ≤ v 0 % 3; omega, by show v 0 % 3 ≤ 2; omega⟩,
    ⟨by show 0 ≤ v 1 % 3; omega, by show v 1 % 3 ≤ 2; omega⟩, ⟨h1', by show v 0 + v 1 + v 2 ≤ b; omega⟩⟩, trivial⟩, ?_⟩
  let w : per := ⟨![-(3 * (v 0 / 3)), -(3 * (v 1 / 3)), 3 * (v 0 / 3) + 3 * (v 1 / 3)], by
    constructor
    · intro i; fin_cases i <;> simp
    · simp [Fin.sum_univ_three]; ring⟩
  refine Quotient.sound ⟨Multiplicative.ofAdd w, ?_⟩
  show (w.1 + v, S) = r _
  refine Prod.ext ?_ rfl
  funext i
  fin_cases i <;> simp [w, r] <;> omega

/-- The positive control: all hypotheses of `morse` hold for the cubulated three-torus. -/
theorem torus (t : ℤ) : Group.IsFinitelyPresented N ∧
    ∀ x ∈ (grid (Fin 3)).on ((grid (Fin 3)).cross t), (grid (Fin 3)).lbd t x = 0 →
      (grid (Fin 3)).laug x = 0 →
      ∃ y ∈ (grid (Fin 3)).on ((grid (Fin 3)).cross t), (grid (Fin 3)).lbd t y = x :=
  morse grid_acyclic (grid_loopFree (Fin 3)) (grid_linkExact 0)
    (grid_linkLoopFree 0 (fun i => Fin.zero_le i)) ⟨(0, ∅), rfl⟩ torus_acts torus_finite t

end torus

section fork

/-- A tree: one ray coming up from below to height zero, and two rays going up from there.
`lv k` is the vertex at height `-k`, `le k` the edge below it, `uv b k` the vertex at height
`k + 1` on branch `b`, and `ue b k` the edge below that. -/
inductive ForkCube
  | lv (k : ℕ)
  | le (k : ℕ)
  | uv (b : Bool) (k : ℕ)
  | ue (b : Bool) (k : ℕ)

open ForkCube

/-- The colours: none on vertices, the only one on edges. -/
def fcol : ForkCube → Finset (Fin 1)
  | lv _ => ∅
  | le _ => {0}
  | uv _ _ => ∅
  | ue _ _ => {0}

/-- The end vertices. -/
def fd : Bool → ForkCube → ForkCube
  | true, le k => lv k
  | false, le k => lv (k + 1)
  | true, ue b k => uv b k
  | false, ue _ 0 => lv 0
  | false, ue b (k + 1) => uv b k
  | _, c => c

/-- The heights. -/
def fht : ForkCube → ℤ
  | lv k => -k
  | le k => -k - 1
  | uv _ k => k + 1
  | ue _ k => k

/-- The fork as a one-dimensional cube complex. -/
@[reducible] def fork : CubeCx (Fin 1) where
  Cube := ForkCube
  col := fcol
  d ε _ c := fd ε c
  ht := fht
  col_d := by
    intro ε i c h
    rcases c with k | k | ⟨b, k⟩ | ⟨b, k⟩
    · simp [fcol] at h
    · cases ε <;> simp [fcol, fd, Subsingleton.elim i 0]
    · simp [fcol] at h
    · cases ε <;> cases k <;> simp [fcol, fd, Subsingleton.elim i 0]
  d_comm := by intro ε δ i j c _ _ h; exact absurd (Subsingleton.elim i j) h
  ht_bot := by
    intro i c h
    rcases c with k | k | ⟨b, k⟩ | ⟨b, k⟩
    · simp [fcol] at h
    · simp [fht, fd]; ring
    · simp [fcol] at h
    · cases k <;> simp [fht, fd]
  ht_top := by
    intro i c h
    rcases c with k | k | ⟨b, k⟩ | ⟨b, k⟩
    · simp [fcol] at h
    · simp [fht, fd]
    · simp [fcol] at h
    · simp [fht, fd]

/-- The basis chain of one cube. -/
noncomputable def fs (c : ForkCube) : fork.Ch := Finsupp.single (α := fork.Cube) c 1

lemma face_edge (ε : Bool) (c : ForkCube) (h : fcol c = {0}) :
    fork.face ε (fs c) = fs (fd ε c) := by
  have h' : fork.col c = {0} := h
  unfold fs; rw [face_single, h', sum_singleton, one_smul]; rfl

lemma face_vert (ε : Bool) (c : ForkCube) (h : fcol c = ∅) : fork.face ε (fs c) = 0 := by
  have h' : fork.col c = ∅ := h
  unfold fs; rw [face_single, h', sum_empty, smul_zero]

lemma fork_ext {A : Type} [AddCommGroup A] {f g : fork.Ch →ₗ[ℤ] A}
    (h : ∀ c, f (fs c) = g (fs c)) : f = g := by
  apply Finsupp.lhom_ext'; intro c; apply LinearMap.ext_ring; exact h c

/-- The linear map with given values. -/
noncomputable def fext (F : ForkCube → fork.Ch) : fork.Ch →ₗ[ℤ] fork.Ch :=
  Finsupp.lsum ℤ fun c : fork.Cube => LinearMap.toSpanSingleton ℤ _ (F c)

lemma fext_fs (F : ForkCube → fork.Ch) (c : ForkCube) : fext F (fs c) = F c := by
  unfold fext fs; rw [Finsupp.lsum_single]; simp

/-- The path from the branch point to a vertex. -/
noncomputable def fpath : ForkCube → fork.Ch
  | lv k => -∑ j ∈ range k, fs (le j)
  | uv b k => ∑ j ∈ range (k + 1), fs (ue b j)
  | _ => 0

theorem fork_acyclic : fork.Acyclic := by
  rw [acyclic_iff]
  have bL : ∀ k, fork.bd (fs (le k)) = fs (lv k) - fs (lv (k + 1)) := fun k => by
    rw [bd, LinearMap.sub_apply, face_edge _ _ rfl, face_edge _ _ rfl]; rfl
  have bU0 : ∀ b, fork.bd (fs (ue b 0)) = fs (uv b 0) - fs (lv 0) := fun b => by
    rw [bd, LinearMap.sub_apply, face_edge _ _ rfl, face_edge _ _ rfl]; rfl
  have bU : ∀ b k, fork.bd (fs (ue b (k + 1))) = fs (uv b (k + 1)) - fs (uv b k) := fun b k => by
    rw [bd, LinearMap.sub_apply, face_edge _ _ rfl, face_edge _ _ rfl]; rfl
  have bV : ∀ c, fcol c = ∅ → fork.bd (fs c) = 0 := fun c h => by
    rw [bd, LinearMap.sub_apply, face_vert _ _ h, face_vert _ _ h, sub_zero]
  have key : fork.bd ∘ₗ fext fpath + fext fpath ∘ₗ fork.bd =
      LinearMap.id - (LinearMap.toSpanSingleton ℤ _ (fs (lv 0))) ∘ₗ fork.aug := by
    apply fork_ext; intro c
    simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply,
      fext_fs]
    have av : ∀ c, fork.aug (fs c) = if fcol c = ∅ then 1 else 0 := fun c => aug_single _ _ _
    rw [av, LinearMap.toSpanSingleton_apply]
    rcases c with k | k | ⟨b, k⟩ | ⟨b, k⟩
    · rw [bV _ rfl, map_zero, add_zero, ite_eq_left (by rfl), one_smul]
      show fork.bd (-∑ j ∈ range k, fs (le j)) = _
      induction k with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ, neg_add, map_add, ih, map_neg, bL]; abel
    · rw [bL, map_sub, fext_fs, fext_fs, ite_eq_right (by simp [fcol]), zero_smul]
      show fork.bd 0 + (-∑ j ∈ range k, fs (le j) - -∑ j ∈ range (k + 1), fs (le j)) = _
      rw [sum_range_succ, map_zero]; abel
    · rw [bV _ rfl, map_zero, add_zero, ite_eq_left (by rfl), one_smul]
      show fork.bd (∑ j ∈ range (k + 1), fs (ue b j)) = _
      induction k with
      | zero => simp [bU0]
      | succ k ih => rw [sum_range_succ, map_add, ih, bU]; abel
    · rw [ite_eq_right (by simp [fcol]), zero_smul]
      cases k with
      | zero =>
        rw [bU0, map_sub, fext_fs, fext_fs]
        show fork.bd 0 + (∑ j ∈ range 1, fs (ue b j) - -∑ j ∈ range 0, fs (le j)) = _
        simp
      | succ k =>
        rw [bU, map_sub, fext_fs, fext_fs]
        show fork.bd 0 + (∑ j ∈ range (k + 1 + 1), fs (ue b j) - ∑ j ∈ range (k + 1), fs (ue b j)) = _
        rw [sum_range_succ _ (k + 1), map_zero]; abel
  intro x h0 h1
  have := congrArg (fun g : fork.Ch →ₗ[ℤ] fork.Ch => g x) key
  exact ⟨fext fpath x, by simpa [h0, h1] using this⟩

theorem fork_loopFree : fork.LoopFree Set.univ := by
  intro K _ g _
  -- products of the labels along the two kinds of ray
  let L : ℕ → K := fun k => Nat.rec 1 (fun n x => x * (g (le n))⁻¹) k
  let U : Bool → ℕ → K := fun b k => Nat.rec 1 (fun n x => x * g (ue b n)) k
  let p : ForkCube → K := fun c => match c with
    | lv k => L k
    | uv b k => U b (k + 1)
    | _ => 1
  refine ⟨p, ?_⟩
  rintro (k | k | ⟨b, k⟩ | ⟨b, k⟩) - i h
  · exact absurd h (by show (∅ : Finset (Fin 1)) ≠ {i}; simp)
  · show g (le k) = (L k * (g (le k))⁻¹)⁻¹ * L k
    group
  · exact absurd h (by show (∅ : Finset (Fin 1)) ≠ {i}; simp)
  · cases k with
    | zero => show g (ue b 0) = (1 : K)⁻¹ * (1 * g (ue b 0)); group
    | succ k => show g (ue b (k + 1)) = (U b (k + 1))⁻¹ * (U b (k + 1) * g (ue b (k + 1))); group

theorem fork_linkLoopFree (ε : Bool) : fork.LinkLoopFree ε := fun _ _ _ _ =>
  ⟨1, fun _ i j h _ => absurd (Subsingleton.elim i j) h.ne⟩

/-- The descending links are single points. -/
theorem fork_descending : fork.LinkExact true := by
  let F : ForkCube → fork.Ch := fun c => match c with
    | lv k => fs (le k)
    | uv b k => fs (ue b k)
    | _ => 0
  have key : fork.face true ∘ₗ fext F + fext F ∘ₗ fork.face true = LinearMap.id := by
    apply fork_ext; intro c
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, fext_fs]
    rcases c with k | k | ⟨b, k⟩ | ⟨b, k⟩
    · rw [face_vert true (lv k) rfl, map_zero, add_zero]; exact face_edge true (le k) rfl
    · rw [face_edge _ _ rfl, fext_fs]; show fork.face true 0 + _ = _; rw [map_zero, zero_add]; rfl
    · rw [face_vert true (uv b k) rfl, map_zero, add_zero]; exact face_edge true (ue b k) rfl
    · rw [face_edge _ _ rfl, fext_fs]; show fork.face true 0 + _ = _; rw [map_zero, zero_add]; rfl
  intro x hx
  have := congrArg (fun g : fork.Ch →ₗ[ℤ] fork.Ch => g x) key
  exact ⟨fext F x, by simpa [hx] using this⟩

/-- The negative control. The level at height `1 / 2` is two points, so it is not exact. -/
theorem fork_level : ¬ ∀ x ∈ fork.on (fork.cross 0), fork.lbd 0 x = 0 → fork.laug x = 0 →
    ∃ y ∈ fork.on (fork.cross 0), fork.lbd 0 y = x := by
  intro H
  have hc : ∀ b, fs (ue b 0) ∈ fork.on (fork.cross 0) := fun b =>
    Finsupp.single_mem_supported ℤ 1 (show fht (ue b 0) ≤ 0 ∧ 0 < fht (ue b 0) + 1 by simp [fht])
  -- every boundary in the level is zero
  have z : fork.lbd 0 = 0 := by
    apply fork_ext; intro c
    refine fork.cut_of_disj ?_
    have hv : ∀ c, fcol c = ∅ → fs c ∈ fork.on (fork.cross 0)ᶜ := fun c h =>
      Finsupp.single_mem_supported ℤ 1 (by
        show ¬ (fht c ≤ 0 ∧ 0 < fht c + ((fcol c).card : ℤ))
        rw [h]; simp)
    by_cases h : fcol c = ∅
    · rw [bd, LinearMap.sub_apply, face_vert _ _ h, face_vert _ _ h, sub_zero]; exact zero_mem _
    · have h1 : fcol c = {0} := by cases c <;> simp_all [fcol]
      have h2 : ∀ ε, fcol (fd ε c) = ∅ := fun ε => col_edge (X := fork) (i := 0) h1 ε
      rw [bd, LinearMap.sub_apply, face_edge _ _ h1, face_edge _ _ h1]
      exact sub_mem (hv _ (h2 _)) (hv _ (h2 _))
  have a1 : ∀ b, fork.laug (fs (ue b 0)) = 1 := fun b => by
    have : (fork.col (ue b 0)).card = 1 := rfl
    simp [laug, fs, this]
  obtain ⟨y, -, hy⟩ := H (fs (ue true 0) - fs (ue false 0)) (sub_mem (hc _) (hc _))
    (by rw [z]; rfl) (by rw [map_sub, a1, a1, sub_self])
  rw [z] at hy
  have := congrArg (fun f : fork.Ch => f (ue true 0)) hy
  simp [fs] at this

/-- So the hypothesis on ascending links must fail, and it cannot be dropped from `morse`. -/
theorem fork_ascending : ¬ fork.LinkExact false := fun h =>
  fork_level (fork.level_exact fork_acyclic fork_descending h 0)

end fork

end CdTwo.Control

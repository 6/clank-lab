import Quartic.Minor
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Quotient independence from a joint rank bound

The left block contains the projected ideal columns. The right block contains
the projected cubic or quartic mean columns.
-/

namespace QuarticProjection

open QuarticMinor
open scoped Matrix

variable {F σ m i n : Type*} [Field F]
variable [Fintype m] [Fintype i] [Fintype n]

/-- Place the ideal and mean column sets beside each other, with the ideal first. -/
def joint {R : Type*} (ideal : Matrix m i R) (means : Matrix m n R) :
    Matrix m (i ⊕ n) R :=
  Matrix.of fun row => Sum.elim (ideal row) (means row)

omit [Fintype m] in
private theorem joint_mulVec (ideal : Matrix m i F) (means : Matrix m n F)
    (left : i → F) (right : n → F) :
    joint ideal means *ᵥ Sum.elim left right = ideal *ᵥ left + means *ᵥ right := by
  ext row
  simp [joint, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

omit [Fintype m] in
private theorem range_joint (ideal : Matrix m i F) (means : Matrix m n F) :
    LinearMap.range (joint ideal means).mulVecLin =
      LinearMap.range ideal.mulVecLin ⊔ LinearMap.range means.mulVecLin := by
  apply le_antisymm
  · rintro v ⟨w, rfl⟩
    have hw : w = Sum.elim (w ∘ Sum.inl) (w ∘ Sum.inr) := by
      funext j
      cases j <;> rfl
    rw [Matrix.mulVecLin_apply, hw, joint_mulVec]
    exact Submodule.add_mem_sup ⟨w ∘ Sum.inl, rfl⟩ ⟨w ∘ Sum.inr, rfl⟩
  · intro v hv
    obtain ⟨_, ⟨u, rfl⟩, _, ⟨w, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hv
    exact ⟨Sum.elim u w, joint_mulVec ideal means u w⟩

/-- The map sending mean coefficients to their linear combination modulo the ideal columns. -/
noncomputable def quotientMeans (ideal : Matrix m i F) (means : Matrix m n F) :=
  (LinearMap.range ideal.mulVecLin).mkQ.comp means.mulVecLin

omit [Fintype m] in
/-- The joint rank is the ideal rank plus the dimension added by the mean columns. -/
theorem rank_joint_eq (ideal : Matrix m i F) (means : Matrix m n F) :
    (joint ideal means).rank = ideal.rank + Module.finrank F (LinearMap.range (quotientMeans ideal means)) := by
  let I := LinearMap.range ideal.mulVecLin
  let S := LinearMap.range (joint ideal means).mulVecLin
  let q := I.mkQ.domRestrict S
  have hI : I ≤ S := by
    change LinearMap.range ideal.mulVecLin ≤ LinearMap.range (joint ideal means).mulVecLin
    rw [range_joint]
    exact le_sup_left
  have hker : LinearMap.ker q = I.comap S.subtype := by
    simp [q, LinearMap.ker_domRestrict, Submodule.ker_mkQ]
  have hrange : LinearMap.range q = LinearMap.range (quotientMeans ideal means) := by
    change LinearMap.range (I.mkQ.domRestrict (LinearMap.range (joint ideal means).mulVecLin)) = _
    rw [LinearMap.range_domRestrict, range_joint, Submodule.map_sup]
    change I.map I.mkQ ⊔ (LinearMap.range means.mulVecLin).map I.mkQ = _
    rw [Submodule.mkQ_map_self, bot_sup_eq, quotientMeans, LinearMap.range_comp]
  have hk := (Submodule.comapSubtypeEquivOfLe hI).finrank_eq
  have h := LinearMap.finrank_range_add_finrank_ker q
  rw [hker, hk, hrange, Nat.add_comm] at h
  exact h.symm

omit [Fintype m] in
/-- At the structural ideal-rank upper bound, a large enough joint rank forces
all mean columns to contribute independently in the quotient. It also forces
both claimed ranks to be exact. -/
theorem quotientMeans_injective_of_rank (ideal : Matrix m i F) (means : Matrix m n F)
    (b : ℕ) (hideal : ideal.rank ≤ b)
    (hjoint : b + Fintype.card n ≤ (joint ideal means).rank) :
    Function.Injective (quotientMeans ideal means) ∧ ideal.rank = b ∧
      (joint ideal means).rank = b + Fintype.card n := by
  let f := quotientMeans ideal means
  have hrange : Module.finrank F (LinearMap.range f) ≤ Fintype.card n := by
    simpa only [Module.finrank_fintype_fun_eq_card] using f.finrank_range_le
  have hnull : Module.finrank F (LinearMap.range f) + Module.finrank F (LinearMap.ker f) =
      Fintype.card n := by
    simpa only [Module.finrank_fintype_fun_eq_card] using f.finrank_range_add_finrank_ker
  have hsum := rank_joint_eq ideal means
  change (joint ideal means).rank = ideal.rank + Module.finrank F (LinearMap.range f) at hsum
  have hk : Module.finrank F (LinearMap.ker f) = 0 := by omega
  exact ⟨LinearMap.ker_eq_bot.mp (Submodule.finrank_eq_zero.mp hk), by omega, by omega⟩

omit [Fintype m] [Fintype i] in
private theorem mulVecLin_eq_sum_columns (means : Matrix m n F) (w : n → F) :
    means.mulVecLin w = ∑ j, w j • means.col j := by
  ext row
  simp [Matrix.mulVec, dotProduct, Matrix.col, mul_comm]

omit [Fintype m] in
/-- An injective quotient map gives independence of the individual column classes. -/
theorem linearIndependent_columns_of_injective (ideal : Matrix m i F) (means : Matrix m n F)
    (h : Function.Injective (quotientMeans ideal means)) :
    LinearIndependent F (fun j => (LinearMap.range ideal.mulVecLin).mkQ (means.col j)) := by
  apply Fintype.linearIndependent_iff.mpr
  intro w hw j
  have hzero : quotientMeans ideal means w = 0 := by
    rw [quotientMeans, LinearMap.comp_apply, mulVecLin_eq_sum_columns, map_sum]
    simpa only [map_smul] using hw
  have hw0 := h (hzero.trans (map_zero _).symm)
  rw [hw0]
  rfl


omit [Fintype m] [Fintype i] [Fintype n] in
/-- Mapping polynomial entries into the rational function field preserves the column split. -/
theorem map_joint (ideal : Matrix m i (MvPolynomial σ ℤ))
    (means : Matrix m n (MvPolynomial σ ℤ)) :
    (joint ideal means).map toRationalFunctions =
      joint (ideal.map toRationalFunctions) (means.map toRationalFunctions) := by
  ext row (j | j) <;> rfl

/-- The local quotient step with its raw modular minor and characteristic-zero
ideal rank bound stated over the same coefficient matrices. -/
theorem quotientMeans_injective_of_specialized_minor {r : Type*} [Fintype r] [DecidableEq r]
    (ideal : Matrix m i (MvPolynomial σ ℤ)) (means : Matrix m n (MvPolynomial σ ℤ))
    (b : ℕ) (rows : r ↪ m) (cols : r ↪ i ⊕ n) (p : ℕ) (point : σ → ℤ)
    (hideal : (ideal.map toRationalFunctions).rank ≤ b)
    (hsize : Fintype.card r = b + Fintype.card n)
    (hwitness : ((specialize p point).mapMatrix ((joint ideal means).submatrix rows cols)).det ≠ 0) :
    Function.Injective (quotientMeans (ideal.map toRationalFunctions) (means.map toRationalFunctions)) ∧
      (ideal.map toRationalFunctions).rank = b ∧
      (joint (ideal.map toRationalFunctions) (means.map toRationalFunctions)).rank = b + Fintype.card n := by
  have hlower := (rank_of_specialized_minor (joint ideal means) rows cols p point hwitness).2
  rw [map_joint, hsize] at hlower
  exact quotientMeans_injective_of_rank _ _ b hideal hlower

omit [Fintype m] in
/-- An explicitly injected family of relations bounds the rank by the
number of columns less the number of independent relations. For the local
quartic ideal matrices the relation counts are 55 and 363. -/
theorem rank_le_sub_of_kernel_relations {r : Type*} [Fintype r]
    (ideal : Matrix m i F) (relations : (r → F) →ₗ[F] (i → F))
    (hinj : Function.Injective relations) (hrelations : ∀ w, ideal.mulVecLin (relations w) = 0) :
    ideal.rank ≤ Fintype.card i - Fintype.card r := by
  let toKernel := relations.codRestrict (LinearMap.ker ideal.mulVecLin) hrelations
  have hdim := LinearMap.finrank_le_finrank_of_injective
    (f := toKernel) (fun _ _ h => hinj (congrArg Subtype.val h))
  have hsum := ideal.mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_fintype_fun_eq_card] at hdim hsum
  change ideal.rank + Module.finrank F (LinearMap.ker ideal.mulVecLin) = _ at hsum
  omega

/-- In the two-block cubic projection, the ideal bound is 88 + 88 and there are
eleven mean columns. The selected raw determinant has residue 60469. -/
theorem pair_cubic
    (ideal : Matrix (Fin 576) (Fin 176) (MvPolynomial σ ℤ))
    (means : Matrix (Fin 576) (Fin 11) (MvPolynomial σ ℤ))
    (rows : Fin 187 ↪ Fin 576) (cols : Fin 187 ↪ Fin 176 ⊕ Fin 11) (point : σ → ℤ)
    (hwitness : ((specialize 65521 point).mapMatrix ((joint ideal means).submatrix rows cols)).det = 60469) :
    Function.Injective (quotientMeans (ideal.map toRationalFunctions) (means.map toRationalFunctions)) ∧
      LinearIndependent (RationalFunctions σ) (fun j =>
        (LinearMap.range (ideal.map toRationalFunctions).mulVecLin).mkQ ((means.map toRationalFunctions).col j)) ∧
      (ideal.map toRationalFunctions).rank = 176 ∧
      (joint (ideal.map toRationalFunctions) (means.map toRationalFunctions)).rank = 187 := by
  have hnz : ((specialize 65521 point).mapMatrix ((joint ideal means).submatrix rows cols)).det ≠ 0 :=
    hwitness.trans_ne (by decide)
  obtain ⟨hinj, hirank, hjrank⟩ :=
    quotientMeans_injective_of_specialized_minor ideal means 176 rows cols 65521 point (Matrix.rank_le_width _)
      (by simp) hnz
  exact ⟨hinj, linearIndependent_columns_of_injective _ _ hinj, hirank, by simpa using hjrank⟩

/-- In the two-block quartic projection, the ideal bound is 396 + 649 + 396 and
there are 176 internal mean columns. The selected raw determinant has residue 49347. -/
theorem pair_quartic
    (ideal : Matrix (Fin 3216) (Fin 1496) (MvPolynomial σ ℤ))
    (means : Matrix (Fin 3216) (Fin 176) (MvPolynomial σ ℤ))
    (rows : Fin 1617 ↪ Fin 3216) (cols : Fin 1617 ↪ Fin 1496 ⊕ Fin 176) (point : σ → ℤ)
    (hideal : (ideal.map toRationalFunctions).rank ≤ 1441)
    (hwitness : ((specialize 65521 point).mapMatrix ((joint ideal means).submatrix rows cols)).det = 49347) :
    Function.Injective (quotientMeans (ideal.map toRationalFunctions) (means.map toRationalFunctions)) ∧
      LinearIndependent (RationalFunctions σ) (fun j =>
        (LinearMap.range (ideal.map toRationalFunctions).mulVecLin).mkQ ((means.map toRationalFunctions).col j)) ∧
      (ideal.map toRationalFunctions).rank = 1441 ∧
      (joint (ideal.map toRationalFunctions) (means.map toRationalFunctions)).rank = 1617 := by
  have hnz : ((specialize 65521 point).mapMatrix ((joint ideal means).submatrix rows cols)).det ≠ 0 :=
    hwitness.trans_ne (by decide)
  obtain ⟨hinj, hirank, hjrank⟩ :=
    quotientMeans_injective_of_specialized_minor ideal means 1441 rows cols 65521 point hideal
      (by simp) hnz
  exact ⟨hinj, linearIndependent_columns_of_injective _ _ hinj, hirank, by simpa using hjrank⟩

/-- In the three-block quartic projection, the ideal bound is 3 * 1683 and
there are 264 external mean columns. The selected raw determinant has residue 4. -/
theorem triple_quartic
    (ideal : Matrix (Fin 6912) (Fin 5412) (MvPolynomial σ ℤ))
    (means : Matrix (Fin 6912) (Fin 264) (MvPolynomial σ ℤ))
    (rows : Fin 5313 ↪ Fin 6912) (cols : Fin 5313 ↪ Fin 5412 ⊕ Fin 264) (point : σ → ℤ)
    (hideal : (ideal.map toRationalFunctions).rank ≤ 5049)
    (hwitness : ((specialize 5 point).mapMatrix ((joint ideal means).submatrix rows cols)).det = 4) :
    Function.Injective (quotientMeans (ideal.map toRationalFunctions) (means.map toRationalFunctions)) ∧
      LinearIndependent (RationalFunctions σ) (fun j =>
        (LinearMap.range (ideal.map toRationalFunctions).mulVecLin).mkQ ((means.map toRationalFunctions).col j)) ∧
      (ideal.map toRationalFunctions).rank = 5049 ∧
      (joint (ideal.map toRationalFunctions) (means.map toRationalFunctions)).rank = 5313 := by
  have hnz : ((specialize 5 point).mapMatrix ((joint ideal means).submatrix rows cols)).det ≠ 0 :=
    hwitness.trans_ne (by decide)
  obtain ⟨hinj, hirank, hjrank⟩ :=
    quotientMeans_injective_of_specialized_minor ideal means 5049 rows cols 5 point hideal
      (by simp) hnz
  exact ⟨hinj, linearIndependent_columns_of_injective _ _ hinj, hirank, by simpa using hjrank⟩


section ProjectionCover

variable {V c a : Type*} [AddCommGroup V] [Module F V]

omit [Fintype m] [Fintype i] in
/-- A row projection retains the selected mean columns in their local order.
The other global columns contribute zero by the mask hypothesis. -/
theorem project_mulVecLin_of_mask [Fintype c]
    (global : Matrix a c F) (localMeans : Matrix m n F)
    (project : (a → F) →ₗ[F] (m → F)) (select : n ↪ c)
    (hselected : ∀ j, project (global.col (select j)) = localMeans.col j)
    (hzero : ∀ j ∉ Set.range select, project (global.col j) = 0)
    (w : c → F) :
    project (global.mulVecLin w) = localMeans.mulVecLin (w ∘ select) := by
  classical
  rw [mulVecLin_eq_sum_columns, map_sum, mulVecLin_eq_sum_columns]
  simp only [map_smul]
  symm
  calc
    ∑ j, (w ∘ select) j • localMeans.col j =
        ∑ j ∈ Finset.univ.map select, w j • project (global.col j) := by
      rw [Finset.sum_map]
      simp only [Function.comp_apply, hselected]
    _ = ∑ j, w j • project (global.col j) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro j _ hj
      rw [hzero j, smul_zero]
      simpa only [Finset.mem_map, Finset.mem_univ, true_and, Set.mem_range] using hj

/-- The local quotient certificates for a collection of projections, each
retaining an indexed subset of the active columns. -/
structure ProjectionCover (I : Submodule F V)
    (active : (c → F) →ₗ[F] V) (supports : Type*) (m i n : Type*) [Fintype i] [Fintype n] where
  project : supports → V →ₗ[F] (m → F)
  ideal : supports → Matrix m i F
  means : supports → Matrix m n F
  select : supports → n ↪ c
  ideal_maps : ∀ t, I.map (project t) ≤ LinearMap.range (ideal t).mulVecLin
  means_on : ∀ t w, project t (active w) = (means t).mulVecLin (w ∘ select t)
  independent : ∀ t, Function.Injective (quotientMeans (ideal t) (means t))
  covers : ∀ j, ∃ t l, select t l = j

omit [Fintype m] in
/-- If each active coefficient is seen by an injective local quotient, any
global relation modulo the ideal kills every active coefficient. -/
theorem ProjectionCover.active_eq_zero
    {I : Submodule F V} {active : (c → F) →ₗ[F] V} {supports : Type*}
    (cover : ProjectionCover I active supports m i n)
    (w : c → F) (hlocal : ∀ t, cover.project t (active w) ∈ I.map (cover.project t)) :
    w = 0 := by
  funext j
  obtain ⟨t, l, rfl⟩ := cover.covers j
  have hmem := cover.ideal_maps t (hlocal t)
  rw [cover.means_on t w] at hmem
  have hzero : quotientMeans (cover.ideal t) (cover.means t) (w ∘ cover.select t) = 0 := by
    change (LinearMap.range (cover.ideal t).mulVecLin).mkQ
      ((cover.means t).mulVecLin (w ∘ cover.select t)) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact hmem
  exact congrFun (cover.independent t (hzero.trans (map_zero _).symm)) l

omit [Fintype m] in
/-- Projecting a relation involving just the active columns kills its coefficients. -/
theorem ProjectionCover.relation_eq_zero
    {I : Submodule F V} {active : (c → F) →ₗ[F] V} {supports : Type*}
    (cover : ProjectionCover I active supports m i n)
    (w : c → F) (h : active w ∈ I) :
    w = 0 :=
  cover.active_eq_zero w fun _ => Submodule.mem_map.mpr ⟨active w, h, rfl⟩

omit [Fintype m] in
/-- First the three-block projections kill the external coefficients, since an
internal column uses only its two endpoint blocks. The two-block projections
then kill the internal coefficients. External columns can have two-block terms,
so there is no assumption that the two-block projections kill those columns. -/
theorem external_internal_coefficients_eq_zero
    {cInternal mPair iPair nPair triples pairs : Type*} [Fintype iPair] [Fintype nPair]
    (I : Submodule F V) (external : (c → F) →ₗ[F] V) (internal : (cInternal → F) →ₗ[F] V)
    (triple : ProjectionCover I external triples m i n)
    (pair : ProjectionCover I internal pairs mPair iPair nPair)
    (triple_internal_zero : ∀ t w, triple.project t (internal w) = 0)
    (u : c → F) (v : cInternal → F) (h : external u + internal v ∈ I) :
    u = 0 ∧ v = 0 := by
  have hu : u = 0 := by
    apply triple.active_eq_zero
    intro t
    refine Submodule.mem_map.mpr ⟨external u + internal v, h, ?_⟩
    rw [map_add, triple_internal_zero, add_zero]
  have hv : internal v ∈ I := by
    simpa only [hu, map_zero, zero_add] using h
  exact ⟨hu, pair.relation_eq_zero v hv⟩

end ProjectionCover


end QuarticProjection

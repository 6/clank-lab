import Quartic.Bridge

/-!
# Constant Koszul relations of the multigraded ideal matrix
-/

namespace QuarticKoszul

open QuarticCoefficients QuarticMinor QuarticProjection
open scoped BigOperators Matrix

variable {F E V m : Type*} [Field F] [DecidableEq V] [DecidableEq E] [Fintype E]

abbrev Exponent (V : Type*) := V →₀ ℕ

/-- A column consists of a generator and a monomial of its residual degree. -/
abbrev Index (M : E → Finset (Exponent V)) := Σ i, ↥(M i)

/-- Each selected row is a coefficient of a generator times a monomial. -/
noncomputable def matrix (g : E → MvPolynomial V F) (M : E → Finset (Exponent V))
    (rows : m → Exponent V) : Matrix m (Index M) F :=
  fun d c => (g c.1 * MvPolynomial.monomial c.2.val 1).coeff (rows d)

variable (P : Finset (E × E))

private def forward (w : ↥P → F) (i j : E) : F :=
  if h : (i, j) ∈ P then w ⟨(i, j), h⟩ else 0

private def weight (w : ↥P → F) (i j : E) : F := forward P w i j - forward P w j i

private noncomputable def multiplier (g : E → MvPolynomial V F) (w : ↥P → F) (i : E) :
    MvPolynomial V F := ∑ j, weight P w i j • g j

omit [Fintype E] in
private theorem weight_add (u v : ↥P → F) (i j : E) :
    weight P (u + v) i j = weight P u i j + weight P v i j := by
  unfold weight forward
  split <;> split <;> simp_all [Pi.add_apply] <;> ring

omit [Fintype E] in
private theorem weight_smul (a : F) (w : ↥P → F) (i j : E) :
    weight P (a • w) i j = a * weight P w i j := by
  unfold weight forward
  split <;> split <;> simp_all [Pi.smul_apply, smul_eq_mul, mul_sub]

/-- Rows of the skew matrix give combinations of the independent quadrics.
Only the coefficients of legal residual monomials are retained. -/
noncomputable def relations (g : E → MvPolynomial V F) (M : E → Finset (Exponent V)) :
    (↥P → F) →ₗ[F] (Index M → F) where
  toFun w c := (multiplier P g w c.1).coeff c.2.val
  map_add' u v := by
    funext c
    simp [multiplier, weight_add, add_smul, Finset.sum_add_distrib]
  map_smul' a w := by
    funext c
    simp [multiplier, weight_smul, mul_smul, Finset.mul_sum]

/-- A pair fits a strand when either quadric is a legal multiplier for the other. -/
def Fits (g : E → MvPolynomial V F) (M : E → Finset (Exponent V)) : Prop :=
  ∀ i j, (i, j) ∈ P → (g j).support ⊆ M i ∧ (g i).support ⊆ M j

private theorem multiplier_support (g : E → MvPolynomial V F) (M : E → Finset (Exponent V))
    (fit : Fits P g M) (w : ↥P → F) (i : E) :
    (multiplier P g w i).support ⊆ M i := by
  classical
  intro d hd
  by_contra hn
  have hzero : (multiplier P g w i).coeff d = 0 := by
    simp only [multiplier, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h₁ : (i, j) ∈ P
    · have out : d ∉ (g j).support := fun h => hn ((fit i j h₁).1 h)
      rw [MvPolynomial.notMem_support_iff.mp out, mul_zero]
    · by_cases h₂ : (j, i) ∈ P
      · have out : d ∉ (g j).support := fun h => hn ((fit j i h₂).2 h)
        rw [MvPolynomial.notMem_support_iff.mp out, mul_zero]
      · simp [weight, forward, h₁, h₂]
  exact (MvPolynomial.mem_support_iff.mp hd) hzero

private theorem multiplier_reconstruct (g : E → MvPolynomial V F)
    (M : E → Finset (Exponent V)) (fit : Fits P g M) (w : ↥P → F) (i : E) :
    ∑ d : ↥(M i), MvPolynomial.monomial d.val ((relations P g M w) ⟨i, d⟩) =
      multiplier P g w i := by
  classical
  let q := multiplier P g w i
  change (∑ d : ↥(M i), MvPolynomial.monomial d.val (q.coeff d.val)) = q
  rw [Finset.sum_coe_sort (M i) (fun d => MvPolynomial.monomial d (q.coeff d))]
  calc
    _ = ∑ d ∈ q.support, MvPolynomial.monomial d (q.coeff d) := by
      symm
      apply Finset.sum_subset (multiplier_support P g M fit w i)
      intro d _ hd
      have hz : q.coeff d = 0 := MvPolynomial.notMem_support_iff.mp hd
      simp [hz]
    _ = q := (MvPolynomial.as_sum q).symm

omit [DecidableEq V] in
private theorem multiplication_cancels (g : E → MvPolynomial V F) (w : ↥P → F) :
    ∑ i, g i * multiplier P g w i = 0 := by
  classical
  simp only [multiplier, weight, sub_smul, Finset.sum_sub_distrib, mul_sub,
    Finset.mul_sum]
  apply sub_eq_zero.mpr
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [Algebra.mul_smul_comm, Algebra.mul_smul_comm, mul_comm (g j) (g i)]

theorem relations_injective (g : E → MvPolynomial V F) (M : E → Finset (Exponent V))
    (fit : Fits P g M) (oriented : ∀ i j, (i, j) ∈ P → (j, i) ∉ P)
    (hg : LinearIndependent F g) :
    Function.Injective (relations P g M) := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro w hw
  have hm (i : E) : multiplier P g w i = 0 := by
    rw [← multiplier_reconstruct P g M fit w i, hw]
    simp
  funext p
  have h := (linearIndependent_iff'.mp hg) Finset.univ (weight P w p.val.1)
    (hm p.val.1) p.val.2 (Finset.mem_univ _)
  simpa [weight, forward, p.property, oriented _ _ p.property] using h

theorem relations_in_kernel (g : E → MvPolynomial V F) (M : E → Finset (Exponent V))
    (rows : m → Exponent V) (fit : Fits P g M) (w : ↥P → F) :
    (matrix g M rows).mulVecLin (relations P g M w) = 0 := by
  classical
  funext k
  have h : (∑ i, g i * multiplier P g w i).coeff (rows k) = 0 := by
    rw [multiplication_cancels]
    rfl
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matrix, Pi.zero_apply,
    Fintype.sum_sigma]
  rw [← h]
  simp only [MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← multiplier_reconstruct P g M fit w i, Finset.mul_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro d _
  let a := (relations P g M w) ⟨i, d⟩
  change (g i * MvPolynomial.monomial d.val 1).coeff (rows k) * a =
    (g i * MvPolynomial.monomial d.val a).coeff (rows k)
  rw [show MvPolynomial.monomial d.val a = a • MvPolynomial.monomial d.val 1 by rw [MvPolynomial.smul_monomial, smul_eq_mul, mul_one],
    Algebra.mul_smul_comm, MvPolynomial.coeff_smul, smul_eq_mul, mul_comm]

omit [DecidableEq V] in
/-- Pairing a generator with itself contributes the zero relation. -/
theorem self_pair_not_injective (g : E → MvPolynomial V F) (M : E → Finset (Exponent V))
    (i : E) : ¬ Function.Injective (relations {(i,i)} g M) := by
  classical
  have hz (w : ↥({(i,i)} : Finset (E × E)) → F) : relations {(i,i)} g M w = 0 := by
    funext c
    change (multiplier {(i,i)} g w c.1).coeff c.2.val = 0
    simp only [multiplier, MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro j _
    by_cases h₁ : c.1 = i <;> by_cases h₂ : j = i <;>
      simp [weight, forward, h₁, h₂]
  intro h
  have he : (1 : ↥({(i,i)} : Finset (E × E)) → F) = 0 := h (by rw [hz, hz])
  exact one_ne_zero (congrFun he ⟨(i,i), by simp⟩)

/-- Every fitting oriented pair reduces the upper bound by one. -/
theorem rank_le (g : E → MvPolynomial V F) (M : E → Finset (Exponent V))
    (rows : m → Exponent V) (fit : Fits P g M)
    (oriented : ∀ i j, (i, j) ∈ P → (j, i) ∉ P) (hg : LinearIndependent F g) :
    (matrix g M rows).rank ≤ Fintype.card (Index M) - P.card := by
  simpa using rank_le_sub_of_kernel_relations (matrix g M rows) (relations P g M)
    (relations_injective P g M fit oriented hg) (relations_in_kernel P g M rows fit)


section Local

abbrev Slots (B : Type*) := B × Fin 8

noncomputable def quadricExponent (q : V × V) : Exponent V :=
  Finsupp.single q.1 1 + Finsupp.single q.2 1

/-- Degree-two monomials with one variable in each indicated block. -/
noncomputable def mixed [DecidableEq B] (b c : B) : Finset (Exponent (Slots B)) :=
  (Finset.univ : Finset (Fin 8 × Fin 8)).image fun q =>
    quadricExponent ((b, q.1), (c, q.2))

noncomputable def pure [DecidableEq B] (b : B) : Finset (Exponent (Slots B)) :=
  ((Finset.univ : Finset (Fin 8 × Fin 8)).filter fun q => q.1 ≤ q.2).image fun q =>
    quadricExponent ((b, q.1), (b, q.2))

theorem mixed_card_le [DecidableEq B] (b c : B) : (mixed b c).card ≤ 64 := by
  calc
    _ ≤ (Finset.univ : Finset (Fin 8 × Fin 8)).card := Finset.card_image_le
    _ = 64 := by simp

theorem pure_card_le [DecidableEq B] (b : B) : (pure b).card ≤ 36 := by
  calc
    _ ≤ ((Finset.univ : Finset (Fin 8 × Fin 8)).filter fun q => q.1 ≤ q.2).card :=
      Finset.card_image_le
    _ = 36 := by decide +kernel

/-- The quadratic generator used in the symbolic ideal entry formulas. -/
noncomputable def quadric {R : Type*} [CommSemiring R] (S : Supports E V)
    (point : Parameter E V → R) (e : E) : MvPolynomial V R :=
  quadraticForm (S.quadratic e) (fun q => point (e, .inr q))

omit [DecidableEq E] [Fintype E] in
theorem quadric_support_mixed [DecidableEq B] (ends : E → B × B)
    (point : Parameter E (Slots B) → F) (e : E) :
    (quadric (blockSupports ends Finset.univ) point e).support ⊆
      mixed (ends e).1 (ends e).2 := by
  classical
  intro d hd
  by_contra hn
  apply (MvPolynomial.mem_support_iff.mp hd)
  simp only [quadric, quadraticForm, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  apply Finset.sum_eq_zero
  intro q hq
  change q ∈ blockVariables (ends e).1 Finset.univ ×ˢ
    blockVariables (ends e).2 Finset.univ at hq
  have hq' := Finset.mem_product.mp hq
  obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hq'.1
  obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hq'.2
  change ((ends e).1, a) = q.1 at ha
  change ((ends e).2, b) = q.2 at hb
  have hnot : quadricExponent q ≠ d := by
    intro he
    apply hn
    exact Finset.mem_image.mpr ⟨(a,b), Finset.mem_univ _,
      by change quadricExponent (((ends e).1, a), ((ends e).2, b)) = d
         simpa only [ha, hb, Prod.mk.eta] using he⟩
  exact ite_eq_right hnot

omit [DecidableEq E] [DecidableEq V] in
private theorem card_index_le (M : E → Finset (Exponent V)) (n : ℕ)
    (bound : ∀ e, (M e).card ≤ n) : Fintype.card (Index M) ≤ Fintype.card E * n := by
  rw [Fintype.card_sigma]
  calc
    _ = ∑ e, (M e).card := by simp
    _ ≤ ∑ _e : E, n := Finset.sum_le_sum fun e _ => bound e
    _ = Fintype.card E * n := by simp

abbrev PairEdge := Fin 11
abbrev PairVars := Slots (Fin 2)

def pairEnds : PairEdge → Fin 2 × Fin 2 := fun _ => (0, 1)

/-- The three residual degrees for the two-block quartic projection. -/
noncomputable def pairMultipliers : PairEdge → Finset (Exponent PairVars) :=
  fun _ => (mixed 0 1 ∪ pure 0) ∪ pure 1

/-- An orientation of all distinct generator pairs on the same edge. -/
def pairPairs : Finset (PairEdge × PairEdge) :=
  Finset.univ.filter (fun p => p.1 < p.2)

theorem pairPairs_card : pairPairs.card = 55 := by decide +kernel

theorem pairPairs_oriented (i j : PairEdge) (h : (i, j) ∈ pairPairs) :
    (j, i) ∉ pairPairs := by
  have hlt : i < j := (Finset.mem_filter.mp h).2
  exact fun hj => (not_lt_of_ge (le_of_lt hlt)) (Finset.mem_filter.mp hj).2

theorem pairFits (point : Parameter PairEdge PairVars → F) :
    Fits pairPairs (quadric (blockSupports pairEnds (Finset.univ : Finset (Fin 8))) point) pairMultipliers := by
  intro i j _
  exact ⟨fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ (quadric_support_mixed pairEnds point j h)),
    fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ (quadric_support_mixed pairEnds point i h))⟩

theorem pairWidth : Fintype.card (Index pairMultipliers) ≤ 1496 := by
  suffices H : Fintype.card (Index pairMultipliers) ≤ Fintype.card PairEdge * 136 by
    simpa using H
  apply card_index_le
  intro e
  have h₁ := Finset.card_union_le (mixed (0 : Fin 2) 1) (pure 0)
  have h₂ := Finset.card_union_le (mixed (0 : Fin 2) 1 ∪ pure 0) (pure 1)
  have hm := mixed_card_le (0 : Fin 2) 1
  have h₀ := pure_card_le (0 : Fin 2)
  have h₁' := pure_card_le (1 : Fin 2)
  change ((mixed (0 : Fin 2) 1 ∪ pure 0) ∪ pure 1).card ≤ 136
  omega

theorem pair_rank_le (point : Parameter PairEdge PairVars → F) (rows : m → Exponent PairVars)
    (hg : LinearIndependent F (quadric (blockSupports pairEnds (Finset.univ : Finset (Fin 8))) point)) :
    (matrix (quadric (blockSupports pairEnds (Finset.univ : Finset (Fin 8))) point) pairMultipliers rows).rank ≤
      1441 := by
  have H := rank_le pairPairs _ _ rows (pairFits point) pairPairs_oriented hg
  rw [pairPairs_card] at H
  have hw := pairWidth
  omega

abbrev TripleEdge := Fin 3 × Fin 11
abbrev TripleVars := Slots (Fin 3)

def tripleEnds (e : TripleEdge) : Fin 3 × Fin 3 :=
  if e.1 = 0 then (0, 1) else if e.1 = 1 then (0, 2) else (1, 2)

/-- Residual monomials for all three (2,1,1) strands. An edge can be multiplied
by either of the other edges, or by a pure quadratic at the opposite block. -/
noncomputable def tripleMultipliers (e : TripleEdge) : Finset (Exponent TripleVars) :=
  if e.1 = 0 then (mixed 0 2 ∪ mixed 1 2) ∪ pure 2
  else if e.1 = 1 then (mixed 0 1 ∪ mixed 1 2) ∪ pure 1
  else (mixed 0 1 ∪ mixed 0 2) ∪ pure 0

/-- The two edges in each compatible pair meet at the doubled block. -/
def triplePairs : Finset (TripleEdge × TripleEdge) :=
  Finset.univ.filter (fun p => p.1.1 < p.2.1)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem triplePairs_card : triplePairs.card = 363 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
/-- Each choice of two distinct edges gives 121 relations in the strand
whose doubled block is their common endpoint. -/
theorem triplePairs_by_edges (a b : Fin 3) (h : a < b) :
    (triplePairs.filter fun p => p.1.1 = a ∧ p.2.1 = b).card = 121 := by
  decide +revert +kernel

theorem triplePairs_oriented (i j : TripleEdge) (h : (i, j) ∈ triplePairs) :
    (j, i) ∉ triplePairs := by
  simp only [triplePairs, Finset.mem_filter, Finset.mem_univ, true_and] at *
  omega

theorem tripleFits (point : Parameter TripleEdge TripleVars → F) :
    Fits triplePairs (quadric (blockSupports tripleEnds (Finset.univ : Finset (Fin 8))) point) tripleMultipliers := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  have hp : i < j := (Finset.mem_filter.mp h).2
  have ha := quadric_support_mixed tripleEnds point (i, a)
  have hb := quadric_support_mixed tripleEnds point (j, b)
  rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl
  all_goals first | (exfalso; omega) | skip
  · exact ⟨fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ (hb h)),
      fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ (ha h))⟩
  · exact ⟨fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ (hb h)),
      fun _ h => Finset.mem_union_left _ (Finset.mem_union_left _ (ha h))⟩
  · exact ⟨fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ (hb h)),
      fun _ h => Finset.mem_union_left _ (Finset.mem_union_right _ (ha h))⟩

private theorem tripleBound (b c d f p : Fin 3) :
    ((mixed b c ∪ mixed d f) ∪ pure p).card ≤ 164 := by
  have h₁ := Finset.card_union_le (mixed b c) (mixed d f)
  have h₂ := Finset.card_union_le (mixed b c ∪ mixed d f) (pure p)
  have ha := mixed_card_le b c
  have hb := mixed_card_le d f
  have hp := pure_card_le p
  omega

theorem tripleWidth : Fintype.card (Index tripleMultipliers) ≤ 5412 := by
  suffices H : Fintype.card (Index tripleMultipliers) ≤ Fintype.card TripleEdge * 164 by
    simpa using H
  apply card_index_le
  intro e
  unfold tripleMultipliers
  split
  · exact tripleBound 0 2 1 2 2
  · split
    · exact tripleBound 0 1 1 2 1
    · exact tripleBound 0 1 0 2 0

theorem triple_rank_le (point : Parameter TripleEdge TripleVars → F)
    (rows : m → Exponent TripleVars)
    (hg : LinearIndependent F (quadric (blockSupports tripleEnds (Finset.univ : Finset (Fin 8))) point)) :
    (matrix (quadric (blockSupports tripleEnds (Finset.univ : Finset (Fin 8))) point) tripleMultipliers rows).rank ≤
      5049 := by
  have H := rank_le triplePairs _ _ rows (tripleFits point) triplePairs_oriented hg
  rw [triplePairs_card] at H
  have hw := tripleWidth
  omega

end Local


section Symbolic

/-- The parameters of the integer coefficient matrix embedded in its
characteristic-zero rational function field. -/
noncomputable def genericPoint : Parameter E V → RationalFunctions (Parameter E V) :=
  fun k => toRationalFunctions (MvPolynomial.X k)

def columnTag {M : E → Finset (Exponent V)} (c : Index M) : E × Monomial V :=
  (c.1, Finsupp.toMultiset c.2.val)

omit [DecidableEq E] [Fintype E] in
/-- A set of legal multiplication columns gives precisely the corresponding
columns of the shared symbolic entry matrix. -/
theorem idealMatrix_eq {i : Type*} (S : Supports E V) (M : E → Finset (Exponent V))
    (rows : m → Monomial V) (cols : i → Index M) :
    (QuarticBridge.idealMatrix S rows (columnTag ∘ cols)).map toRationalFunctions =
      (matrix (quadric S genericPoint) M (Multiset.toFinsupp ∘ rows)).submatrix id cols := by
  funext d c
  change toRationalFunctions
      ((columnPolynomial S MvPolynomial.X (.ideal _ _)).coeff (Multiset.toFinsupp (rows d))) =
    (quadric S genericPoint (cols c).1 * MvPolynomial.monomial (cols c).2.val 1).coeff
      (Multiset.toFinsupp (rows d))
  rw [← entry_eq_coeff, map_entry, entry_eq_coeff]
  simp [columnPolynomial, columnTag, genericPoint, quadric, Finsupp.toMultiset_toFinsupp]

omit [DecidableEq E] [Fintype E] in
private theorem quadric_coeff {R : Type*} [CommSemiring R] (S : Supports E V)
    (a : Parameter E V → R) (d : Exponent V) (j : E) :
    (quadric S a j).coeff d =
      ∑ r ∈ S.quadratic j, if quadricExponent r = d then a (j, .inr r) else 0 := by
  classical
  simp only [quadric, quadraticForm, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    quadricExponent]
  apply Finset.sum_congr rfl
  intro r _
  by_cases he : quadricExponent r = d <;> simp [quadricExponent] at he <;> simp [he]

/-- A distinct allowed monomial for every generator certifies independence at
the generic point. The chosen coordinate specialization is an identity matrix. -/
theorem generic_quadric_independent (S : Supports E V) (q : E → V × V)
    (hq : ∀ e, q e ∈ S.quadratic e) (hinj : Function.Injective (quadricExponent ∘ q)) :
    LinearIndependent (RationalFunctions (Parameter E V)) (quadric S genericPoint) := by
  classical
  let d := quadricExponent ∘ q
  let p : Parameter E V → ℤ := fun k => if k.2 = .inr (q k.1) then 1 else 0
  let A : Matrix E E (MvPolynomial (Parameter E V) ℤ) :=
    fun i j => (quadric S MvPolynomial.X j).coeff (d i)
  have hspecial : (specialize 2 p).mapMatrix A = 1 := by
    apply Matrix.ext
    intro i j
    change specialize 2 p ((quadric S MvPolynomial.X j).coeff (d i)) = (1 : Matrix E E (ZMod 2)) i j
    rw [quadric_coeff S MvPolynomial.X (d i) j, map_sum]
    rw [Finset.sum_eq_single (q j)]
    · by_cases hj : j = i
      · subst j
        simp [d, specialize, p]
      · have hd : quadricExponent (q j) ≠ d i := fun he => hj (hinj he)
        simp [hd, Ne.symm hj]
    · intro r _ hr
      by_cases he : quadricExponent r = d i
      · simp [he, specialize, p, hr]
      · simp [he]
    · exact fun h => (h (hq j)).elim
  have hdet : ((specialize 2 p).mapMatrix
      (A.submatrix (Function.Embedding.refl E) (Function.Embedding.refl E))).det ≠ 0 := by
    change ((specialize 2 p).mapMatrix A).det ≠ 0
    rw [hspecial, Matrix.det_one]
    decide
  have hr := (rank_of_specialized_minor A (Function.Embedding.refl E)
    (Function.Embedding.refl E) 2 p hdet).1
  change (A.map toRationalFunctions).rank = Fintype.card E at hr
  have hcols : LinearIndependent (RationalFunctions (Parameter E V))
      (A.map toRationalFunctions).col := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, ← Matrix.rank_eq_finrank_span_cols, hr]
  rw [linearIndependent_iff'] at hcols ⊢
  intro s w h i hi
  apply hcols s w _ i hi
  funext k
  have hw : (∑ j ∈ s, w j • quadric S genericPoint j).coeff (d k) = 0 := by rw [h]; rfl
  simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul] at hw
  rw [Finset.sum_apply, Pi.zero_apply]
  convert hw using 1
  apply Finset.sum_congr rfl
  intro j _
  simp only [Pi.smul_apply]
  congr 1
  change toRationalFunctions ((quadric S MvPolynomial.X j).coeff (d k)) =
    (quadric S genericPoint j).coeff (d k)
  rw [quadric_coeff S MvPolynomial.X (d k) j, quadric_coeff S genericPoint (d k) j, map_sum]
  apply Finset.sum_congr rfl
  intro r _
  split <;> simp_all [genericPoint]

private theorem first_slot_of_exponent_eq {a b c d : V}
    (h : quadricExponent (a,b) = quadricExponent (c,d)) : a = c ∨ a = d := by
  by_contra! hn
  have ht := DFunLike.congr_fun h a
  by_cases he : b = a
  · subst b
    simp [quadricExponent, Finsupp.add_apply, hn.1, hn.2] at ht
  · simp [quadricExponent, Finsupp.add_apply, hn.1, hn.2, Ne.symm he] at ht

omit [DecidableEq V] in
private theorem exponent_ordered_injective {B U : Type*} [DecidableEq B] [DecidableEq U]
    [LinearOrder B] {r s : (B × U) × (B × U)} (hr : r.1.1 < r.2.1) (hs : s.1.1 < s.2.1)
    (h : quadricExponent r = quadricExponent s) : r = s := by
  rcases r with ⟨a,b⟩
  rcases s with ⟨c,d⟩
  have hleft := first_slot_of_exponent_eq h
  have hright : b = c ∨ b = d := first_slot_of_exponent_eq (by
    rw [show quadricExponent (b,a) = quadricExponent (a,b) by
      simp only [quadricExponent, add_comm], h])
  have hab : a ≠ b := fun eq => (ne_of_lt hr) (congrArg Prod.fst eq)
  rcases hleft with hleft | hleft
  · exact Prod.ext hleft (hright.resolve_left (fun he => hab (hleft.trans he.symm)))
  · have hbc := hright.resolve_right (fun he => hab (hleft.trans he.symm))
    exfalso
    apply (not_lt_of_ge (le_of_lt hs))
    simpa only [← hleft, ← hbc] using hr

private def codeSlots (i : Fin 11) : Fin 8 × Fin 8 :=
  (⟨i.val % 8, by omega⟩, ⟨i.val / 8, by omega⟩)

private theorem codeSlots_injective : Function.Injective codeSlots := by decide +kernel

private def chosenSlots {B : Type*} (ends : E → B × B) (slot : E → Fin 11) (e : E) :
    (B × Fin 8) × (B × Fin 8) :=
  (((ends e).1, (codeSlots (slot e)).1), ((ends e).2, (codeSlots (slot e)).2))

omit [DecidableEq E] [Fintype E] in
private theorem chosenSlots_mem {B : Type*} [DecidableEq B]
    (ends : E → B × B) (slot : E → Fin 11) (e : E) :
    chosenSlots ends slot e ∈ (blockSupports ends Finset.univ).quadratic e := by
  change chosenSlots ends slot e ∈
    blockVariables (ends e).1 Finset.univ ×ˢ blockVariables (ends e).2 Finset.univ
  exact Finset.mem_product.mpr
    ⟨Finset.mem_map.mpr ⟨(codeSlots (slot e)).1, Finset.mem_univ _, rfl⟩,
      Finset.mem_map.mpr ⟨(codeSlots (slot e)).2, Finset.mem_univ _, rfl⟩⟩

theorem pair_generic_independent :
    LinearIndependent (RationalFunctions (Parameter PairEdge PairVars))
      (quadric (blockSupports pairEnds (Finset.univ : Finset (Fin 8))) genericPoint) := by
  apply generic_quadric_independent _ (chosenSlots pairEnds id) (chosenSlots_mem pairEnds id)
  intro i j h
  have hq := exponent_ordered_injective (r := chosenSlots pairEnds id i)
    (s := chosenSlots pairEnds id j)
    (by change (0 : Fin 2) < 1; decide) (by change (0 : Fin 2) < 1; decide) h
  apply codeSlots_injective
  exact congrArg (fun r => (r.1.2, r.2.2)) hq

private theorem tripleEnds_ordered (i : TripleEdge) :
    (tripleEnds i).1 < (tripleEnds i).2 := by decide +revert +kernel

private theorem tripleEnds_components (i j : TripleEdge)
    (h : tripleEnds i = tripleEnds j) : i.1 = j.1 := by
  revert h
  suffices ∀ e f : Fin 3, tripleEnds (e, 0) = tripleEnds (f, 0) → e = f by
    exact this i.1 j.1
  decide +kernel

theorem triple_generic_independent :
    LinearIndependent (RationalFunctions (Parameter TripleEdge TripleVars))
      (quadric (blockSupports tripleEnds (Finset.univ : Finset (Fin 8))) genericPoint) := by
  apply generic_quadric_independent _ (chosenSlots tripleEnds Prod.snd)
    (chosenSlots_mem tripleEnds Prod.snd)
  intro i j h
  have hq := exponent_ordered_injective (r := chosenSlots tripleEnds Prod.snd i)
    (s := chosenSlots tripleEnds Prod.snd j) (tripleEnds_ordered i) (tripleEnds_ordered j) h
  apply Prod.ext
  · exact tripleEnds_components i j (congrArg (fun r => (r.1.1, r.2.1)) hq)
  · exact codeSlots_injective (congrArg (fun r => (r.1.2, r.2.2)) hq)

/-- Symbolic ideal rank on any selected legal two-block columns. -/
theorem pair_ideal_rank_le {i : Type*} [Fintype i] (rows : m → Monomial PairVars)
    (cols : i → Index pairMultipliers) :
    ((QuarticBridge.idealMatrix (blockSupports pairEnds (Finset.univ : Finset (Fin 8))) rows
      (columnTag ∘ cols)).map toRationalFunctions).rank ≤ 1441 := by
  rw [idealMatrix_eq]
  exact (Matrix.rank_submatrix_le
    (matrix (quadric (blockSupports pairEnds (Finset.univ : Finset (Fin 8))) genericPoint) pairMultipliers
      (Multiset.toFinsupp ∘ rows)) id cols).trans (pair_rank_le genericPoint _ pair_generic_independent)

/-- Symbolic ideal rank on any selected legal three-block columns. -/
theorem triple_ideal_rank_le {i : Type*} [Fintype i] (rows : m → Monomial TripleVars)
    (cols : i → Index tripleMultipliers) :
    ((QuarticBridge.idealMatrix (blockSupports tripleEnds (Finset.univ : Finset (Fin 8))) rows
      (columnTag ∘ cols)).map toRationalFunctions).rank ≤ 5049 := by
  rw [idealMatrix_eq]
  exact (Matrix.rank_submatrix_le
    (matrix (quadric (blockSupports tripleEnds (Finset.univ : Finset (Fin 8))) genericPoint) tripleMultipliers
      (Multiset.toFinsupp ∘ rows)) id cols).trans (triple_rank_le genericPoint _ triple_generic_independent)

end Symbolic

end QuarticKoszul

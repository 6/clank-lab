import DW.NodesBasic

/-!
# Explicit spaces: common tools and three nodes
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false

open Polynomial

namespace DW

section Es
variable {R : Type} [CommRing R]

/-- Elementary symmetric functions of the nodes of `T`. -/
def es (a : ℕ → R) (T : Finset ℕ) (k : ℕ) : R := ∑ S ∈ T.powersetCard k, ∏ i ∈ S, a i

theorem es_zero (a : ℕ → R) (T : Finset ℕ) : es a T 0 = 1 := by simp [es]

theorem es_eq_zero (a : ℕ → R) {T : Finset ℕ} {k : ℕ} (h : T.card < k) : es a T k = 0 := by
  simp [es, Finset.powersetCard_eq_empty.2 h]

theorem es_card (a : ℕ → R) (T : Finset ℕ) : es a T T.card = ∏ i ∈ T, a i := by
  simp [es, Finset.powersetCard_self]

theorem es_insert (a : ℕ → R) {x : ℕ} {T : Finset ℕ} (hx : x ∉ T) (k : ℕ) :
    es a (insert x T) (k + 1) = es a T (k + 1) + a x * es a T k := by
  unfold es
  rw [Finset.powersetCard_succ_insert hx, Finset.sum_union, Finset.sum_image, Finset.mul_sum]
  · congr 1
    apply Finset.sum_congr rfl
    intro S hS
    have : x ∉ S := fun h => hx ((Finset.mem_powersetCard.1 hS).1 h)
    rw [Finset.prod_insert this]
  · intro S hS S' hS' e
    have h1 : x ∉ S := fun h => hx ((Finset.mem_powersetCard.1 hS).1 h)
    have h2 : x ∉ S' := fun h => hx ((Finset.mem_powersetCard.1 hS').1 h)
    rw [← Finset.erase_insert h1, ← Finset.erase_insert h2, e]
  · rw [Finset.disjoint_left]
    intro S hS hS'
    obtain ⟨S', -, rfl⟩ := Finset.mem_image.1 hS'
    exact hx ((Finset.mem_powersetCard.1 hS).1 (Finset.mem_insert_self _ _))

theorem map_es {S : Type} [CommRing S] {F : Type} [FunLike F R S] [RingHomClass F R S] (f : F)
    (a : ℕ → R) (T : Finset ℕ) (k : ℕ) : f (es a T k) = es (fun i => f (a i)) T k := by
  simp [es, map_sum, map_prod]

theorem es_zero_nodes (T : Finset ℕ) (k : ℕ) : es (fun _ => (0 : R)) T (k + 1) = 0 := by
  unfold es
  apply Finset.sum_eq_zero
  intro S hS
  have hc := (Finset.mem_powersetCard.1 hS).2
  obtain ⟨i, hi⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  exact Finset.prod_eq_zero hi rfl

theorem es_one (a : ℕ → R) (x : ℕ) : es a {x} 1 = a x := by
  rw [← insert_empty_eq x, es_insert a (Finset.notMem_empty x), es_zero,
    es_eq_zero a (by simp)]
  ring

end Es

section Tools
variable {K : Type} [Field K]

/-- The vector given by two polynomials on the nodes of `T`. -/
noncomputable def wv (a : ℕ → K) (T : Finset ℕ) (p q : K[X]) : ℕ → K × K :=
  fun i => if i ∈ T then (p.eval (a i), q.eval (a i)) else 0

theorem wv_mem_suppOn (a : ℕ → K) (T : Finset ℕ) (p q : K[X]) : wv a T p q ∈ suppOn T := by
  intro i hi; simp [wv, hi]

theorem wv_apply {a : ℕ → K} {T : Finset ℕ} {i : ℕ} (hi : i ∈ T) (p q : K[X]) :
    wv a T p q i = (p.eval (a i), q.eval (a i)) := by simp [wv, hi]

/-- Elements with the polynomial condition. -/
def degSub (a : ℕ → K) (T : Finset ℕ) : Submodule K (ℕ → K × K) where
  carrier := {g | DegOK a T g}
  add_mem' := by
    rintro g h ⟨p, q, hp, hq, he, hc⟩ ⟨p', q', hp', hq', he', hc'⟩
    refine ⟨p + p', q + q', (natDegree_add_le _ _).trans (max_le hp hp'),
      (natDegree_add_le _ _).trans (max_le hq hq'), ?_, ?_⟩
    · intro i hi; simp [he i hi, he' i hi]
    · simp only [coeff_add, hc, hc']; ring
  zero_mem' := ⟨0, 0, by simp, by simp, by intro i _; ext <;> simp, by simp⟩
  smul_mem' := by
    rintro c g ⟨p, q, hp, hq, he, hc⟩
    refine ⟨C c * p, C c * q, (natDegree_C_mul_le _ _).trans hp,
      (natDegree_C_mul_le _ _).trans hq, ?_, ?_⟩
    · intro i hi; simp [he i hi]
    · simp only [coeff_C_mul, hc]; ring

theorem wv_degOK {a : ℕ → K} {T : Finset ℕ} {p q : K[X]} (hp : p.natDegree ≤ T.card - 2)
    (hq : q.natDegree ≤ T.card - 2)
    (hc : q.coeff 0 = (∏ i ∈ T, -a i) * p.coeff (T.card - 2)) : DegOK a T (wv a T p q) :=
  ⟨p, q, hp, hq, fun i hi => wv_apply hi p q, hc⟩

/-- Reduce an identity for `act` to two polynomial identities. -/
theorem act_eq_of {c s p q P Q : K} (hs : s ≠ 0) (h1 : c * s * p - q = P * s)
    (h2 : s * p + (s - 4 + c) * q + (c * p - P) = Q) : act c s (p, q) = (P, Q) := by
  have hq : q / s = c * p - P := by
    rw [div_eq_iff hs]; linear_combination -h1
  simp only [act, Prod.mk.injEq]
  refine ⟨by rw [hq]; ring, ?_⟩
  rw [← h2, show (s + 1 / s - 4 + c) * q = (s - 4 + c) * q + q / s by field_simp; ring, hq]
  ring

/-- Membership criterion for `del`. -/
theorem del_mem_of {a : ℕ → K} {b : ℕ} {T : Finset ℕ} {S : Submodule K (ℕ → K × K)}
    {w t : ℕ → K × K} (N : K) (hN : N ≠ 0) (hw : w ∈ suppOn T) (ht : t ∈ S)
    (hts : t ∈ suppOn (T.erase b))
    (hnode : ∀ i ∈ T.erase b, act (a b) (a i) (N • w i) = t i) : del a b w ∈ S := by
  have key : N • del a b w = t := by
    funext i
    simp only [Pi.smul_apply, del]
    by_cases hib : i = b
    · subst hib; rw [ite_eq_left rfl, smul_zero]; exact (hts i (by simp)).symm
    · rw [ite_eq_right hib, ← act_smul]
      by_cases hiT : i ∈ T
      · exact hnode i (Finset.mem_erase.2 ⟨hib, hiT⟩)
      · rw [hw i hiT, smul_zero, act_zero]; exact (hts i (by simp [hiT])).symm
  have : del a b w = N⁻¹ • t := by rw [← key, smul_smul, inv_mul_cancel₀ hN, one_smul]
  rw [this]; exact S.smul_mem _ ht

/-- Nodes with nonzero constant term polynomials in `es`: `4 - e₁ ≠ 0`. -/
theorem delta_ne {a : ℕ → K} (h : Generic a) (T : Finset ℕ) : 4 - es a T 1 ≠ 0 := by
  have := h.ne_zero_of_const (MvPolynomial.C 4 - es (fun l => MvPolynomial.X l) T 1) (by
    rw [map_sub, map_es, MvPolynomial.constantCoeff_C]; simp [es_zero_nodes T 0])
  rw [map_sub, map_es] at this
  simpa using this

theorem prod_neg_three {a : ℕ → K} {T : Finset ℕ} (hT : T.card = 3) :
    ∏ i ∈ T, -a i = -es a T 3 := by
  rw [Finset.prod_neg, hT, ← hT, es_card, hT]; ring

theorem prod_neg_four {a : ℕ → K} {T : Finset ℕ} (hT : T.card = 4) :
    ∏ i ∈ T, -a i = es a T 4 := by
  rw [Finset.prod_neg, hT, ← hT, es_card, hT]; ring

/-- Two nodes: their quadratic. -/
theorem quad_two {a : ℕ → K} {R : Finset ℕ} (hR : R.card = 2) :
    ∀ i ∈ R, a i ^ 2 - es a R 1 * a i + es a R 2 = 0 := by
  obtain ⟨y, z, hyz, rfl⟩ := Finset.card_eq_two.1 hR
  have hy : y ∉ ({z} : Finset ℕ) := by simpa using hyz
  rw [show (1 : ℕ) = 0 + 1 from rfl, es_insert a hy, show (2 : ℕ) = 1 + 1 from rfl,
    es_insert a hy, es_one, es_zero, es_eq_zero a (by simp)]
  intro i hi
  rcases Finset.mem_insert.1 hi with rfl | hi
  · ring
  · rw [Finset.mem_singleton.1 hi]; ring

/-- Three nodes: their cubic. -/
theorem cubic_three {a : ℕ → K} {R : Finset ℕ} (hR : R.card = 3) :
    ∀ i ∈ R, a i ^ 3 - es a R 1 * a i ^ 2 + es a R 2 * a i - es a R 3 = 0 := by
  obtain ⟨y, z, w, hyz, hyw, hzw, rfl⟩ := Finset.card_eq_three.1 hR
  have hy : y ∉ ({z, w} : Finset ℕ) := by simp [hyz, hyw]
  have hz : z ∉ ({w} : Finset ℕ) := by simpa using hzw
  have e1 : es a {z, w} 1 = a z + a w := by
    rw [show (1 : ℕ) = 0 + 1 from rfl, es_insert a hz, es_one, es_zero]; ring
  have e2 : es a {z, w} 2 = a z * a w := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, es_insert a hz, es_one, es_eq_zero a (by simp)]; ring
  have e3 : es a {z, w} 3 = 0 := es_eq_zero a (by rw [Finset.card_pair hzw]; omega)
  rw [show (1 : ℕ) = 0 + 1 from rfl, es_insert a hy, show (2 : ℕ) = 1 + 1 from rfl,
    es_insert a hy, show (3 : ℕ) = 2 + 1 from rfl, es_insert a hy, es_zero]
  simp only [zero_add, show (0 : ℕ) + 1 = 1 from rfl, show (1 : ℕ) + 1 = 2 from rfl,
    show (2 : ℕ) + 1 = 3 from rfl] at *
  rw [e1, e2, e3]
  intro i hi
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> ring

/-- `es` after inserting a node. -/
theorem es_insert_erase (a : ℕ → K) {b : ℕ} {T : Finset ℕ} (hb : b ∈ T) (k : ℕ) :
    es a T (k + 1) = es a (T.erase b) (k + 1) + a b * es a (T.erase b) k := by
  conv_lhs => rw [← Finset.insert_erase hb]
  exact es_insert a (Finset.notMem_erase b T) k

end Tools

section Three
variable {K : Type} [Field K]

noncomputable def pp3 (a : ℕ → K) (T : Finset ℕ) : Fin 2 → K[X] :=
  ![C (4 - es a T 1), C (4 - es a T 1) * X]

noncomputable def qq3 (a : ℕ → K) (T : Finset ℕ) : Fin 2 → K[X] :=
  ![X, C (-(es a T 3) * (4 - es a T 1)) + C (es a T 1 - es a T 3) * X]

noncomputable def w3 (a : ℕ → K) (T : Finset ℕ) (j : Fin 2) : ℕ → K × K :=
  wv a T (pp3 a T j) (qq3 a T j)

/-- The space at three nodes. -/
noncomputable def G3' (a : ℕ → K) (T : Finset ℕ) : Submodule K (ℕ → K × K) :=
  Submodule.span K (Set.range (w3 a T))

theorem G3'_supp (a : ℕ → K) (T : Finset ℕ) : G3' a T ≤ suppOn T := by
  rw [G3', Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  exact wv_mem_suppOn a T _ _

theorem G3'_deg {a : ℕ → K} {T : Finset ℕ} (hT : T.card = 3) :
    ∀ g ∈ G3' a T, DegOK a T g := by
  have : G3' a T ≤ degSub a T := by
    rw [G3', Submodule.span_le, Set.range_subset_iff, Fin.forall_fin_two]
    constructor <;> apply wv_degOK <;> rw [hT] <;> simp [pp3, qq3, prod_neg_three hT] <;>
      compute_degree!
  exact fun g hg => this hg

theorem G3'_finrank {a : ℕ → K} (h : Generic a) {T : Finset ℕ} (hT : T.card = 3) :
    Module.finrank K (G3' a T) = 2 := by
  rw [G3', finrank_span_eq_card]
  · simp
  rw [Fintype.linearIndependent_iff]
  intro g hg
  obtain ⟨y, z, w, hyz, hyw, hzw, rfl⟩ := Finset.card_eq_three.1 hT
  have hd := delta_ne h ({y, z, w} : Finset ℕ)
  have ev : ∀ i ∈ ({y, z, w} : Finset ℕ), g 0 * (4 - es a {y, z, w} 1) +
      g 1 * ((4 - es a {y, z, w} 1) * a i) = 0 := by
    intro i hi
    have := congrArg Prod.fst (congrFun hg i)
    simpa [Fin.sum_univ_two, w3, wv, hi, pp3] using this
  have e1 := ev y (by simp)
  have e2 := ev z (by simp)
  have hne : a y - a z ≠ 0 := sub_ne_zero.2 (fun e => hyz (h.inj e))
  have g1 : g 1 = 0 := by
    have : g 1 * ((4 - es a {y, z, w} 1) * (a y - a z)) = 0 := by linear_combination e1 - e2
    rcases mul_eq_zero.1 this with h1 | h1
    · exact h1
    · exact absurd h1 (mul_ne_zero hd hne)
  have g0 : g 0 = 0 := by
    rw [g1] at e1
    rcases mul_eq_zero.1 (by simpa using e1 : g 0 * (4 - es a {y, z, w} 1) = 0) with h1 | h1
    · exact h1
    · exact absurd h1 hd
  intro i; fin_cases i
  · exact g0
  · exact g1

theorem G3'_del {a : ℕ → K} (h : Generic a) {T : Finset ℕ} (hT : T.card = 3) :
    ∀ b ∈ T, Submodule.map (delL a b) (G3' a T) ≤
      Submodule.span K {(fun i => if i ∈ T.erase b then (1, ∏ j ∈ T.erase b, a j) else 0 :
        ℕ → K × K)} ⊔ Submodule.span K {oneOn (T.erase b)} := by
  intro b hb
  set R := T.erase b with hRdef
  have hR : R.card = 2 := by rw [Finset.card_erase_of_mem hb, hT]
  have hs := quad_two (a := a) hR
  have hprod : ∏ j ∈ R, a j = es a R 2 := by rw [← hR, es_card]
  have t1 : es a T 1 = es a R 1 + a b := by rw [es_insert_erase a hb 0, es_zero]; ring
  have t3 : es a T 3 = a b * es a R 2 := by
    rw [es_insert_erase a hb 2, es_eq_zero a (show R.card < 2 + 1 by omega)]; ring
  rw [Submodule.map_le_iff_le_comap, G3', Submodule.span_le, Set.range_subset_iff,
    Fin.forall_fin_two]
  simp only [SetLike.mem_coe, Submodule.mem_comap, delL_apply]
  set u : ℕ → K × K := fun i => if i ∈ R then (1, ∏ j ∈ R, a j) else 0 with hu
  have hus : u ∈ suppOn R := by intro i hi; simp [hu, hi]
  constructor
  · refine del_mem_of (t := (-es a R 1 * a b - a b ^ 2 + 4 * a b - 1) • u +
      (es a R 1 * es a R 2 * a b + es a R 2 * a b ^ 2 - 4 * es a R 2 * a b + 1) • oneOn R)
      1 one_ne_zero (wv_mem_suppOn _ _ _ _) ?_ ?_ ?_
    · exact add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
    · exact add_mem (Submodule.smul_mem _ _ hus) (Submodule.smul_mem _ _ (oneOn_mem_suppOn R))
    · intro i hi
      have hiT : i ∈ T := Finset.mem_of_mem_erase hi
      have hsi := hs i hi
      have hi' : i ∈ R := hi
      simp only [w3, wv_apply hiT, pp3, qq3, Pi.add_apply, Pi.smul_apply, hu, oneOn, ite_eq_left hi',
        Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Matrix.cons_val_zero, eval_C, eval_X, t1,
        hprod]
      apply act_eq_of (h.ne_zero i)
      · ring
      · linear_combination hsi
  · refine del_mem_of (t := (-es a R 1 ^ 2 * a b - es a R 1 * a b ^ 2 + 4 * es a R 1 * a b -
      es a R 1 + es a R 2 * a b - a b) • u +
      (es a R 1 ^ 2 * es a R 2 * a b + es a R 1 ^ 2 * a b + 2 * es a R 1 * es a R 2 * a b ^ 2 -
        8 * es a R 1 * es a R 2 * a b + es a R 1 * es a R 2 + es a R 1 * a b ^ 2 -
        4 * es a R 1 * a b + es a R 1 + es a R 2 * a b ^ 3 - 8 * es a R 2 * a b ^ 2 +
        16 * es a R 2 * a b - 4 * es a R 2 + a b) • oneOn R)
      1 one_ne_zero (wv_mem_suppOn _ _ _ _) ?_ ?_ ?_
    · exact add_mem (Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
        (Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.subset_span rfl)))
    · exact add_mem (Submodule.smul_mem _ _ hus) (Submodule.smul_mem _ _ (oneOn_mem_suppOn R))
    · intro i hi
      have hiT : i ∈ T := Finset.mem_of_mem_erase hi
      have hsi := hs i hi
      have hi' : i ∈ R := hi
      simp only [w3, wv_apply hiT, pp3, qq3, Pi.add_apply, Pi.smul_apply, hu, oneOn, ite_eq_left hi',
        Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero,
        eval_C, eval_X, eval_add, eval_mul, t1, t3, hprod]
      apply act_eq_of (h.ne_zero i)
      · linear_combination (-es a R 1 * a b - a b ^ 2 + 4 * a b) * hsi
      · linear_combination (-es a R 2 * a b + 4) * hsi

end Three

end DW

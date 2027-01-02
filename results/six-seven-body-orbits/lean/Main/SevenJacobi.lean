import NBody.Guard
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Matrix.Normed

/-! Relative angular momentum in velocity coordinates. A list specifies a
Jacobi tree by successive merges of its first two entries. Permuting the
entries lets us expose any pair, triple, or two disjoint pairs. -/
noncomputable section
namespace SixSeven.Seven
open NBody
open scoped RealInnerProductSpace Matrix.Norms.Elementwise

variable [Setting]

abbrev Mat := Matrix (Fin Setting.d) (Fin Setting.d) ℝ

def biv (x p : Space) : Mat := Matrix.of fun a b => x a * p b - x b * p a

lemma rank_add (A B : Mat) : (A + B).rank ≤ A.rank + B.rank := by
  rw [Matrix.rank, Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma rank_biv (x p : Space) : (biv x p).rank ≤ 2 := by
  have eq : biv x p = Matrix.vecMulVec x.ofLp p.ofLp +
      Matrix.vecMulVec (-p.ofLp) x.ofLp := by
    ext a b
    simp [biv, Matrix.vecMulVec]
    ring
  rw [eq]
  exact (rank_add _ _).trans (Nat.add_le_add (Matrix.rank_vecMulVec_le ..)
    (Matrix.rank_vecMulVec_le ..))

def axis (a : Fin Setting.d) : Space := EuclideanSpace.single a 1

lemma biv_apply (x p : Space) (a b : Fin Setting.d) :
    biv x p a b = wedge x p (axis a) (axis b) := by
  simp [wedge, axis, EuclideanSpace.inner_single_right, biv]

lemma biv_smul (x p : Space) (c : ℝ) : biv x (c • p) = c • biv x p := by
  ext a b
  simp [biv]
  ring

/-- Subtract the center-of-mass angular momentum from the absolute one. -/
def spin {ι : Type} [Fintype ι] (m : ι → ℝ) (q u : Config ι) : Mat :=
  (∑ i, m i • biv (q i) (u i)) - (∑ i, m i)⁻¹ • biv (moment m q) (moment m u)

lemma conserve {ι : Type} [Fintype ι] {m : ι → ℝ} {q u : ℝ → Config ι} {T t : ℝ}
    (h : Regular m q u (Set.Icc 0 T)) (ht : t ∈ Set.Icc 0 T) :
    spin m (q t) (u t) = spin m (q 0) (u 0) := by
  have ha : (∑ i, m i • biv (q t i) (u t i)) = ∑ i, m i • biv (q 0 i) (u 0 i) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, biv_apply]
    exact congrFun (congrFun (h.conserve_spin ht) (axis a)) (axis b)
  unfold spin
  rw [ha, h.center_position ht, h.conserve_momentum ht]
  congr 2
  ext a b
  simp [biv]
  ring

structure Body where
  mass : ℝ
  pos : 0 < mass
  x : Space
  u : Space

def pairMass (a b : Body) : PairMass := ⟨a.mass, b.mass, a.pos, b.pos⟩

def merge (a b : Body) : Body :=
  let p := pairMass a b
  ⟨p.total, p.total_pos, p.center a.x b.x, p.center a.u b.u⟩

def coord (a b : Body) : Space × Space :=
  (b.x - a.x, (pairMass a b).μ • (b.u - a.u))

def term (y : Space × Space) := biv y.1 y.2

def raw (a : Body) : Mat := a.mass • biv a.x a.u

lemma merge_raw (a b : Body) : raw a + raw b = term (coord a b) + raw (merge a b) := by
  let p := pairMass a b
  change p.a • biv a.x a.u + p.b • biv b.x b.u = biv (b.x - a.x) (p.μ • (b.u - a.u)) +
    p.total • biv (p.center a.x b.x) (p.center a.u b.u)
  ext i j
  have ht := p.total_pos
  simp only [biv, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    PairMass.center, PairMass.l, PairMass.μ, PiLp.smul_apply, PiLp.add_apply, PiLp.sub_apply]
  field_simp
  unfold PairMass.total
  ring

def relative (L : List Body) : Mat :=
  (L.map raw).sum - (L.map Body.mass).sum⁻¹ •
    biv (L.map fun a => a.mass • a.x).sum (L.map fun a => a.mass • a.u).sum

lemma relative_perm {L K : List Body} (h : L.Perm K) : relative L = relative K := by
  unfold relative
  rw [(h.map raw).sum_eq, (h.map Body.mass).sum_eq,
    (h.map fun a => a.mass • a.x).sum_eq, (h.map fun a => a.mass • a.u).sum_eq]

lemma relative_merge (a b : Body) (L : List Body) :
    relative (a :: b :: L) = term (coord a b) + relative (merge a b :: L) := by
  have hx : (merge a b).mass • (merge a b).x = a.mass • a.x + b.mass • b.x :=
    (pairMass a b).momentum _ _
  have hu : (merge a b).mass • (merge a b).u = a.mass • a.u + b.mass • b.u :=
    (pairMass a b).momentum _ _
  have hm : (merge a b).mass = a.mass + b.mass := rfl
  simp only [relative, List.map_cons, List.sum_cons, hx, hu, ← add_assoc, merge_raw]
  rw [hm]
  abel

def jacobi : List Body → List (Space × Space)
  | a :: b :: L => coord a b :: jacobi (merge a b :: L)
  | [] => []
  | [_] => []
termination_by L => L.length

lemma jacobi_spec (L : List Body) :
    (jacobi L).length = L.length - 1 ∧ relative L = ((jacobi L).map term).sum := by
  induction L using jacobi.induct with
  | case1 a b L ih =>
    rw [jacobi, relative_merge, ih.2]
    simp [ih.1]
  | case2 => simp [jacobi, relative]
  | case3 a =>
    simp only [jacobi, relative, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, List.length_cons, List.length_nil]
    refine ⟨trivial, sub_eq_zero.mpr ?_⟩
    ext i j
    simp only [raw, biv, Matrix.of_apply, Matrix.smul_apply, PiLp.smul_apply, smul_eq_mul]
    have ha := a.pos
    field_simp

lemma relative_rank (L : List Body) : (relative L).rank ≤ 2 * (L.length - 1) := by
  rw [(jacobi_spec L).2, ← (jacobi_spec L).1]
  generalize jacobi L = y
  induction y with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, mul_add, mul_one, add_comm _ 2]
    exact (rank_add _ _).trans (Nat.add_le_add (rank_biv ..) ih)

variable {m : Fin 7 → ℝ} (hm : ∀ i, 0 < m i) (q u : Config (Fin 7))

def body (i : Fin 7) : Body := ⟨m i, hm i, q i, u i⟩

def bodies := (Finset.univ : Finset (Fin 7)).toList.map (body hm q u)

lemma bodies_length : (bodies hm q u).length = 7 := by simp [bodies]

lemma spin_eq : spin m q u = relative (bodies hm q u) := by
  simp only [relative, bodies, List.map_map, Finset.sum_map_toList]
  rfl

/-- Six actual Jacobi bivectors in the physical initial data. -/
theorem six_jacobi :
    (jacobi (bodies hm q u)).length = 6 ∧
      spin m q u = ((jacobi (bodies hm q u)).map term).sum := by
  rw [spin_eq hm]
  simpa only [bodies_length] using jacobi_spec (bodies hm q u)

include hm in
lemma spin_rank_le : (spin m q u).rank ≤ 12 := by
  rw [spin_eq hm]
  simpa only [bodies_length] using relative_rank (bodies hm q u)


omit [Setting] in
private lemma peel {s : Finset (Fin 7)} {i : Fin 7} (hi : i ∈ s) :
    s.toList.Perm (i :: (s.erase i).toList) := by
  simpa only [Finset.insert_erase hi] using
    (Finset.toList_insert (Finset.notMem_erase i s))

omit [Setting] in
private lemma pair_first {i j : Fin 7} (hij : i ≠ j) :
    Finset.univ.toList.Perm (i :: j :: ((Finset.univ.erase i).erase j).toList) :=
  (peel (Finset.mem_univ i)).trans (.cons _ (peel (by simp [hij.symm])))

def joint (p : PairMass) (x y v w : Space) : Mat := biv (y - x) (p.μ • (w - v))

def binary (i j : Fin 7) := joint (massesAt hm i j) (q i) (q j) (u i) (u j)

def outer (i j k : Fin 7) : Mat :=
  let p := massesAt hm i j
  joint ⟨p.total, m k, p.total_pos, hm k⟩ (p.center (q i) (q j)) (q k)
    (p.center (u i) (u j)) (u k)

variable {i j k l : Fin 7}

lemma after_one (hij : i ≠ j) : (spin m q u - binary hm q u i j).rank ≤ 10 := by
  rw [spin_eq hm, bodies, relative_perm ((pair_first hij).map (body hm q u)),
    List.map_cons, List.map_cons, relative_merge]
  change (binary hm q u i j + relative _ - binary hm q u i j).rank ≤ _
  rw [add_sub_cancel_left]
  apply (relative_rank _).trans
  simp [Finset.card_erase_of_mem, hij.symm]

lemma after_triple (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (spin m q u - (binary hm q u i j + outer hm q u i j k)).rank ≤ 8 := by
  have h := (pair_first hij).trans (.cons _ (.cons _ (peel (i := k)
    (by simp [hik.symm, hjk.symm]))))
  rw [spin_eq hm, bodies, relative_perm (h.map (body hm q u))]
  simp only [List.map_cons, relative_merge]
  change (binary hm q u i j + (outer hm q u i j k + relative _) -
    (binary hm q u i j + outer hm q u i j k)).rank ≤ _
  rw [← add_assoc, add_sub_cancel_left]
  apply (relative_rank _).trans
  simp [Finset.card_erase_of_mem, hij.symm, hik.symm, hjk.symm]

lemma after_disjoint (hij : i ≠ j) (hkl : k ≠ l)
    (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    (spin m q u - (binary hm q u i j + binary hm q u k l)).rank ≤ 8 := by
  have h := (pair_first hij).trans (.cons _ (.cons _ ((peel (i := k)
    (by simp [hik.symm, hjk.symm])).trans (.cons _ (peel (i := l)
    (by simp [hil.symm, hjl.symm, hkl.symm]))))))
  rw [spin_eq hm, bodies, relative_perm (h.map (body hm q u))]
  simp only [List.map_cons]
  rw [relative_merge, relative_perm ((List.Perm.swap ..).trans
    (.cons _ (List.Perm.swap ..))), relative_merge]
  change (binary hm q u i j + (binary hm q u k l + relative _) -
    (binary hm q u i j + binary hm q u k l)).rank ≤ _
  rw [← add_assoc, add_sub_cancel_left]
  apply (relative_rank _).trans
  simp [Finset.card_erase_of_mem, hij.symm, hik.symm, hjk.symm, hil.symm, hjl.symm, hkl.symm]

end SixSeven.Seven

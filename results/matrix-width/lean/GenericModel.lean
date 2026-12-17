import Challenge
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Supported
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

namespace Width

/-- Map the scalar constants of a polynomial. -/
def Poly.map {K L : Type} (f : K → L) : Poly K → Poly L
  | .const a => .const (f a)
  | .var i => .var i
  | .add p q => .add (Poly.map f p) (Poly.map f q)
  | .mul p q => .mul (Poly.map f p) (Poly.map f q)

/-- The variable indices occurring in a polynomial (always finitely many). -/
def Poly.vars {K : Type} : Poly K → Finset ℕ
  | .const _ => ∅
  | .var i => {i}
  | .add p q => Poly.vars p ∪ Poly.vars q
  | .mul p q => Poly.vars p ∪ Poly.vars q

theorem Poly.map_map {K L M : Type} (f : K → L) (g : L → M) (p : Poly K) :
    (p.map f).map g = p.map (fun a => g (f a)) := by
  induction p with
  | const a => rfl
  | var i => rfl
  | add p q hp hq => simp only [Poly.map, hp, hq]
  | mul p q hp hq => simp only [Poly.map, hp, hq]

theorem Poly.map_id' {K : Type} (f : K → K) (hf : ∀ a, f a = a) (p : Poly K) :
    p.map f = p := by
  induction p with
  | const a => simp only [Poly.map, hf]
  | var i => rfl
  | add p q hp hq => simp only [Poly.map, hp, hq]
  | mul p q hp hq => simp only [Poly.map, hp, hq]

/-- Evaluation only reads the variables that occur. -/
theorem eval_congr_vars {K : Type} [Zero K] [One K] [Add K] [Mul K] {n : ℕ}
    (x y : ℕ → Mat K n) (p : Poly K) (h : ∀ k ∈ p.vars, x k = y k) :
    eval x p = eval y p := by
  induction p with
  | const a => rfl
  | var i => exact h i (by simp [Poly.vars])
  | add p q hp hq =>
    simp only [eval]
    rw [hp (fun k hk => h k (by simp [Poly.vars, hk])),
      hq (fun k hk => h k (by simp [Poly.vars, hk]))]
  | mul p q hp hq =>
    simp only [eval]
    rw [hp (fun k hk => h k (by simp [Poly.vars, hk])),
      hq (fun k hk => h k (by simp [Poly.vars, hk]))]

/-- Evaluation commutes with any ring homomorphism applied entrywise. -/
theorem eval_map_hom {K L : Type} [CommSemiring K] [CommSemiring L] (φ : K →+* L)
    {n : ℕ} (x : ℕ → Mat K n) (p : Poly K) :
    (fun i j => φ (eval x p i j)) = eval (fun k i j => φ (x k i j)) (p.map φ) := by
  induction p with
  | const a =>
    funext i j
    by_cases h : i = j <;> simp [eval, Poly.map, scalar, diag, h]
  | var k => rfl
  | add p q hp hq =>
    funext i j
    simp only [eval, Poly.map, map_add]
    rw [← hp, ← hq]
  | mul p q hp hq =>
    funext i j
    simp only [eval, Poly.map, prod, sum_eq_finset, map_sum, map_mul]
    rw [← hp, ← hq]

/-- A matrix is scalar iff its off-diagonal entries vanish and its diagonal is constant. -/
theorem scalar_iff_entries {S : Type} [CommRing S] {n : ℕ} (M : Mat S n) :
    (∃ c, M = scalar c) ↔ ∀ i j, (i ≠ j → M i j = 0) ∧ M i i = M j j := by
  constructor
  · rintro ⟨c, rfl⟩ i j
    exact ⟨fun h => by simp [scalar, diag, h], by simp [scalar, diag]⟩
  · intro h
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      exact ⟨0, funext fun i => i.elim0⟩
    · refine ⟨M ⟨0, hn⟩ ⟨0, hn⟩, funext fun i => funext fun j => ?_⟩
      by_cases hij : i = j
      · subst hij
        simpa [scalar, diag] using (h i ⟨0, hn⟩).2
      · simpa [scalar, diag, hij] using (h i j).1 hij

namespace GenericModel
open MvPolynomial

/-- Variable `(k, i, j)` is entry `(i, j)` of the `k`-th generic matrix. Countable. -/
abbrev Var (n : ℕ) := ℕ × Fin n × Fin n
abbrev R (n : ℕ) := MvPolynomial (Var n) ℂ

example (n : ℕ) : Countable (Var n) := inferInstance

variable {n : ℕ}

/-- The `k`-th generic matrix. -/
noncomputable def genVar (n : ℕ) (k : ℕ) : Mat (R n) n := fun i j => X (k, i, j)

/-- Generic evaluation of a polynomial. -/
noncomputable def gen (n : ℕ) (p : Poly ℂ) : Mat (R n) n := eval (genVar n) (p.map C)

/-- An assignment of matrices as a point of the variable space, and back. -/
def pt (x : ℕ → Mat ℂ n) : Var n → ℂ := fun v => x v.1 v.2.1 v.2.2
def unpt {L : Type} (σ : Var n → L) : ℕ → Mat L n := fun k i j => σ (k, i, j)

@[simp] theorem pt_unpt (σ : Var n → ℂ) : pt (unpt σ) = σ := rfl
@[simp] theorem unpt_pt (x : ℕ → Mat ℂ n) : unpt (pt x) = x := rfl

/-- Specialization to any commutative ℂ-algebra. -/
theorem spec {L : Type} [CommRing L] [Algebra ℂ L] (σ : Var n → L) (p : Poly ℂ) :
    (fun i j => aeval σ (gen n p i j)) = eval (unpt σ) (p.map (algebraMap ℂ L)) := by
  have h := eval_map_hom (aeval σ).toRingHom (genVar n) (p.map C)
  have h1 : (fun k i j => (aeval σ).toRingHom (genVar n k i j)) = unpt σ := by
    funext k i j
    simp [genVar, unpt]
  have h2 : (p.map C).map (aeval σ).toRingHom = p.map (algebraMap ℂ L) := by
    rw [Poly.map_map]
    congr 1
    funext a
    simp
  rw [h1, h2] at h
  exact h

/-- Specialization to ℂ recovers ordinary evaluation. -/
theorem spec_complex (x : ℕ → Mat ℂ n) (p : Poly ℂ) :
    (fun i j => MvPolynomial.eval (pt x) (gen n p i j)) = eval x p := by
  have h := spec (L := ℂ) (pt x) p
  rw [unpt_pt, Poly.map_id' _ (fun a => by simp)] at h
  rw [← h]
  funext i j
  simp

theorem spec_complex_apply (x : ℕ → Mat ℂ n) (p : Poly ℂ) (i j : Fin n) :
    MvPolynomial.eval (pt x) (gen n p i j) = eval x p i j :=
  congrFun (congrFun (spec_complex x p) i) j

/-- Determinants commute with specialization. -/
theorem spec_det (x : ℕ → Mat ℂ n) (p : Poly ℂ) :
    MvPolynomial.eval (pt x) (Matrix.det (Matrix.of (gen n p))) =
      Matrix.det (Matrix.of (eval x p)) := by
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [RingHom.mapMatrix_apply, spec_complex_apply]

/-- Two elements of `R n` agree iff they agree at every point. -/
theorem eq_iff_points (f g : R n) :
    f = g ↔ ∀ x : ℕ → Mat ℂ n, MvPolynomial.eval (pt x) f = MvPolynomial.eval (pt x) g :=
  ⟨fun h _ => h ▸ rfl, fun h => MvPolynomial.funext fun σ => h (unpt σ)⟩

theorem gen_eq_iff (p q : Poly ℂ) :
    gen n p = gen n q ↔ ∀ x : ℕ → Mat ℂ n, eval x p = eval x q := by
  constructor
  · intro h x
    rw [← spec_complex, ← spec_complex, h]
  · intro h
    funext i j
    rw [eq_iff_points]
    intro x
    rw [spec_complex_apply, spec_complex_apply, h]

theorem gen_eq_zero_iff (p : Poly ℂ) :
    gen n p = scalar 0 ↔ ∀ x : ℕ → Mat ℂ n, eval x p = scalar 0 := by
  have h0 : gen n (.const 0) = scalar 0 := by
    funext i j
    simp [gen, Poly.map, eval]
  rw [← h0, gen_eq_iff]
  rfl

theorem gen_scalar_iff (p : Poly ℂ) :
    (∃ c : R n, gen n p = scalar c) ↔
      ∀ x : ℕ → Mat ℂ n, ∃ c : ℂ, eval x p = scalar c := by
  simp only [scalar_iff_entries]
  constructor
  · intro h x i j
    rw [← spec_complex_apply, ← spec_complex_apply, ← spec_complex_apply]
    exact ⟨fun hij => by rw [(h i j).1 hij, map_zero], by rw [(h i j).2]⟩
  · intro h i j
    refine ⟨fun hij => ?_, ?_⟩
    · rw [eq_iff_points]
      intro x
      rw [spec_complex_apply, map_zero]
      exact (h x i j).1 hij
    · rw [eq_iff_points]
      intro x
      rw [spec_complex_apply, spec_complex_apply]
      exact (h x i j).2

theorem noncentral_iff (p : Poly ℂ) :
    Noncentral n p ↔ ¬ ∃ c : R n, gen n p = scalar c := by
  rw [gen_scalar_iff]
  constructor
  · rintro ⟨A, ⟨x, rfl⟩, hA⟩ h
    exact hA (h x)
  · intro h
    push Not at h
    obtain ⟨x, hx⟩ := h
    exact ⟨eval x p, ⟨x, rfl⟩, fun ⟨c, hc⟩ => hx c hc⟩

/-- Finitely many nonzero elements of `R n` have a common nonvanishing point. -/
theorem exists_common {ι : Type} (s : Finset ι) (f : ι → R n) (hf : ∀ t ∈ s, f t ≠ 0) :
    ∃ x : ℕ → Mat ℂ n, ∀ t ∈ s, MvPolynomial.eval (pt x) (f t) ≠ 0 := by
  have hp : (∏ t ∈ s, f t) ≠ 0 := Finset.prod_ne_zero_iff.mpr hf
  by_contra hc
  push Not at hc
  apply hp
  rw [eq_iff_points]
  intro x
  obtain ⟨t, ht, h0⟩ := hc x
  rw [map_prod, map_zero]
  exact Finset.prod_eq_zero ht h0

/-- A witness entry for noncentrality: nonzero generically, and wherever it does not vanish
    the specialized value is not scalar. -/
theorem noncentral_witness (p : Poly ℂ) (h : Noncentral n p) :
    ∃ w : R n, w ≠ 0 ∧ ∀ x : ℕ → Mat ℂ n, MvPolynomial.eval (pt x) w ≠ 0 →
      ¬ ∃ c : ℂ, eval x p = scalar c := by
  rw [noncentral_iff, scalar_iff_entries] at h
  push Not at h
  obtain ⟨i, j, hij⟩ := h
  by_cases off : i ≠ j ∧ gen n p i j ≠ 0
  · refine ⟨gen n p i j, off.2, fun x hx hs => hx ?_⟩
    rw [scalar_iff_entries] at hs
    rw [spec_complex_apply]
    exact (hs i j).1 off.1
  · have hd : gen n p i i - gen n p j j ≠ 0 := by
      intro h0
      exact hij (fun hne => by_contra fun h1 => off ⟨hne, h1⟩) (sub_eq_zero.mp h0)
    refine ⟨gen n p i i - gen n p j j, hd, fun x hx hs => hx ?_⟩
    rw [scalar_iff_entries] at hs
    rw [map_sub, spec_complex_apply, spec_complex_apply, (hs i j).2, sub_self]

/-- A witness entry for not vanishing identically. -/
theorem nonzero_witness (p : Poly ℂ) (h : ∃ x : ℕ → Mat ℂ n, eval x p ≠ scalar 0) :
    ∃ w : R n, w ≠ 0 ∧ ∀ x : ℕ → Mat ℂ n, MvPolynomial.eval (pt x) w ≠ 0 →
      eval x p ≠ scalar 0 := by
  have hg : gen n p ≠ scalar 0 := by
    rw [Ne, gen_eq_zero_iff]
    push Not
    exact h
  have : ∃ i j, gen n p i j ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hg
    funext i j
    simp [hc i j, scalar, diag]
  obtain ⟨i, j, hw⟩ := this
  refine ⟨gen n p i j, hw, fun x hx he => hx ?_⟩
  rw [spec_complex_apply, he]
  simp [scalar, diag]

/-- One assignment serving finitely many conditions at once: noncentral polynomials stay
    noncentral, polynomials not identically zero stay nonzero, and nonzero elements of
    `R n` (e.g. determinants or trace expressions) do not vanish. -/
theorem exists_common_spec {a b c : ℕ} (nc : Fin a → Poly ℂ) (hnc : ∀ t, Noncentral n (nc t))
    (nz : Fin b → Poly ℂ) (hnz : ∀ t, ∃ x : ℕ → Mat ℂ n, eval x (nz t) ≠ scalar 0)
    (f : Fin c → R n) (hf : ∀ t, f t ≠ 0) :
    ∃ x : ℕ → Mat ℂ n,
      (∀ t, ¬ ∃ c : ℂ, eval x (nc t) = scalar c) ∧
      (∀ t, eval x (nz t) ≠ scalar 0) ∧
      (∀ t, MvPolynomial.eval (pt x) (f t) ≠ 0) := by
  choose w1 hw1 hs1 using fun t => noncentral_witness (n := n) (nc t) (hnc t)
  choose w2 hw2 hs2 using fun t => nonzero_witness (n := n) (nz t) (hnz t)
  let g : Fin a ⊕ Fin b ⊕ Fin c → R n
    | .inl t => w1 t
    | .inr (.inl t) => w2 t
    | .inr (.inr t) => f t
  obtain ⟨x, hx⟩ := exists_common Finset.univ g (by
    rintro (t | t | t) _
    · exact hw1 t
    · exact hw2 t
    · exact hf t)
  exact ⟨x, fun t => hs1 t x (hx (.inl t) (Finset.mem_univ _)),
    fun t => hs2 t x (hx (.inr (.inl t)) (Finset.mem_univ _)),
    fun t => hx (.inr (.inr t)) (Finset.mem_univ _)⟩

/-- Each generic entry involves only the generic matrices named in the expression. -/
theorem gen_supported (p : Poly ℂ) (i j : Fin n) :
    gen n p i j ∈ supported ℂ {v : Var n | v.1 ∈ p.vars} := by
  induction p generalizing i j with
  | const a =>
    by_cases h : i = j
    · simp only [gen, Poly.map, eval, scalar, diag, h, ite_true]
      rw [← MvPolynomial.algebraMap_eq]
      exact Subalgebra.algebraMap_mem _ a
    · simp [gen, Poly.map, eval, scalar, diag, h]
  | var k =>
    exact X_mem_supported.mpr (by simp [Poly.vars])
  | add p q hp hq =>
    have sp := supported_mono (R := ℂ)
      (show {v : Var n | v.1 ∈ p.vars} ⊆ {v | v.1 ∈ (Poly.add p q).vars} from
        fun v hv => by simp only [Set.mem_ofPred_eq, Poly.vars, Finset.mem_union] at hv ⊢; exact Or.inl hv)
    have sq := supported_mono (R := ℂ)
      (show {v : Var n | v.1 ∈ q.vars} ⊆ {v | v.1 ∈ (Poly.add p q).vars} from
        fun v hv => by simp only [Set.mem_ofPred_eq, Poly.vars, Finset.mem_union] at hv ⊢; exact Or.inr hv)
    exact Subalgebra.add_mem _ (sp (hp i j)) (sq (hq i j))
  | mul p q hp hq =>
    have sp := supported_mono (R := ℂ)
      (show {v : Var n | v.1 ∈ p.vars} ⊆ {v | v.1 ∈ (Poly.mul p q).vars} from
        fun v hv => by simp only [Set.mem_ofPred_eq, Poly.vars, Finset.mem_union] at hv ⊢; exact Or.inl hv)
    have sq := supported_mono (R := ℂ)
      (show {v : Var n | v.1 ∈ q.vars} ⊆ {v | v.1 ∈ (Poly.mul p q).vars} from
        fun v hv => by simp only [Set.mem_ofPred_eq, Poly.vars, Finset.mem_union] at hv ⊢; exact Or.inr hv)
    show eval (genVar n) (Poly.mul (p.map C) (q.map C)) i j ∈ _
    simp only [eval, prod, sum_eq_finset]
    exact Subalgebra.sum_mem _ fun k _ => Subalgebra.mul_mem _ (sp (hp i k)) (sq (hq k j))

end GenericModel
end Width

/-- info: 'Width.GenericModel.spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Width.GenericModel.spec

/-- info: 'Width.GenericModel.spec_det' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Width.GenericModel.spec_det

/-- info: 'Width.GenericModel.gen_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Width.GenericModel.gen_eq_iff

/-- info: 'Width.GenericModel.gen_scalar_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Width.GenericModel.gen_scalar_iff

/-- info: 'Width.GenericModel.gen_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Width.GenericModel.gen_eq_zero_iff

/-- info: 'Width.GenericModel.noncentral_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Width.GenericModel.noncentral_iff

/-- info: 'Width.GenericModel.exists_common_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Width.GenericModel.exists_common_spec

/-- info: 'Width.GenericModel.gen_supported' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Width.GenericModel.gen_supported

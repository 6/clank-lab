import DW.Defs

/-!
# Basic definitions for the spaces at distinct nodes
-/

open Polynomial

namespace DW

section Basic
variable {K : Type} [Field K]

/-- Multiplication by `X + c` at node `s`. -/
def mulXc (c s : K) (g : K × K) : K × K :=
  ((1 - 4 * s + s ^ 2 + c) * g.1 + g.2, -s ^ 2 * g.1 + c * g.2)

/-- `d_c(s) = (v + c)(X + c s)`. -/
def dd (c s : K) : K := s + c * (1 - 4 * s + s ^ 2) + c ^ 2 * s

theorem dd_comm (c s : K) : dd c s = dd s c := by unfold dd; ring

/-- Multiplication by `(v + c)⁻¹`. -/
noncomputable def ainv (c s : K) (g : K × K) : K × K := (dd c s)⁻¹ • mulXc (c * s) s g

theorem act_mulXc {c s : K} (hs : s ≠ 0) (g : K × K) :
    act c s (mulXc (c * s) s g) = dd c s • g := by
  obtain ⟨p, q⟩ := g
  simp only [act, mulXc, dd, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

theorem mulXc_act {c s : K} (hs : s ≠ 0) (g : K × K) :
    mulXc (c * s) s (act c s g) = dd c s • g := by
  obtain ⟨p, q⟩ := g
  simp only [act, mulXc, dd, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  constructor <;> field_simp <;> ring

theorem act_add (c s : K) (g h : K × K) : act c s (g + h) = act c s g + act c s h := by
  obtain ⟨p, q⟩ := g; obtain ⟨p', q'⟩ := h
  simp only [act, Prod.mk_add_mk, Prod.mk.injEq]; constructor <;> ring

theorem act_smul (c s k : K) (g : K × K) : act c s (k • g) = k • act c s g := by
  obtain ⟨p, q⟩ := g
  simp only [act, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; constructor <;> ring

theorem act_zero (c s : K) : act c s 0 = 0 := by
  simpa using act_smul c s 0 0

theorem act_eq (c s : K) (g : K × K) : act c s g = act 0 s g + c • g := by
  obtain ⟨p, q⟩ := g
  simp only [act, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq]; constructor <;> ring

theorem act_comm (c c' s : K) (g : K × K) : act c s (act c' s g) = act c' s (act c s g) := by
  obtain ⟨p, q⟩ := g
  simp only [act, Prod.mk.injEq]; constructor <;> ring

theorem mulXc_add (c s : K) (g h : K × K) : mulXc c s (g + h) = mulXc c s g + mulXc c s h := by
  obtain ⟨p, q⟩ := g; obtain ⟨p', q'⟩ := h
  simp only [mulXc, Prod.mk_add_mk, Prod.mk.injEq]; constructor <;> ring

theorem mulXc_smul (c s k : K) (g : K × K) : mulXc c s (k • g) = k • mulXc c s g := by
  obtain ⟨p, q⟩ := g
  simp only [mulXc, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]; constructor <;> ring

theorem act_ainv {c s : K} (hs : s ≠ 0) (hd : dd c s ≠ 0) (g : K × K) :
    act c s (ainv c s g) = g := by
  rw [ainv, act_smul, act_mulXc hs, smul_smul, inv_mul_cancel₀ hd, one_smul]

theorem ainv_act {c s : K} (hs : s ≠ 0) (hd : dd c s ≠ 0) (g : K × K) :
    ainv c s (act c s g) = g := by
  rw [ainv, mulXc_act hs, smul_smul, inv_mul_cancel₀ hd, one_smul]

theorem act_inj {c s : K} (hs : s ≠ 0) (hd : dd c s ≠ 0) {g h : K × K}
    (e : act c s g = act c s h) : g = h := by
  rw [← ainv_act hs hd g, e, ainv_act hs hd h]

/-- `act` as a linear map. -/
def actL (c s : K) : K × K →ₗ[K] K × K where
  toFun := act c s
  map_add' := act_add c s
  map_smul' := act_smul c s

/-- `mulXc` as a linear map. -/
def mulXcL (c s : K) : K × K →ₗ[K] K × K where
  toFun := mulXc c s
  map_add' := mulXc_add c s
  map_smul' := mulXc_smul c s

@[simp] theorem actL_apply (c s : K) (g : K × K) : actL c s g = act c s g := rfl
@[simp] theorem mulXcL_apply (c s : K) (g : K × K) : mulXcL c s g = mulXc c s g := rfl

/-- `del` as a linear map. -/
def delL (a : ℕ → K) (b : ℕ) : (ℕ → K × K) →ₗ[K] (ℕ → K × K) where
  toFun := del a b
  map_add' g h := by
    funext i; simp only [del, Pi.add_apply]; split_ifs <;> simp [act_add]
  map_smul' k g := by
    funext i; simp only [del, Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp [act_smul]

@[simp] theorem delL_apply (a : ℕ → K) (b : ℕ) (g : ℕ → K × K) : delL a b g = del a b g := rfl

theorem del_comm (a : ℕ → K) (b c : ℕ) (g : ℕ → K × K) :
    del a b (del a c g) = del a c (del a b g) := by
  funext i; simp only [del]; split_ifs <;> simp [act_zero, act_comm]

/-- `v` on the nodes of `T`. -/
noncomputable def vOn (a : ℕ → K) (T : Finset ℕ) : ℕ → K × K :=
  fun i => if i ∈ T then act 0 (a i) (0, 1) else 0

/-- `v²` on the nodes of `T`. -/
noncomputable def v2On (a : ℕ → K) (T : Finset ℕ) : ℕ → K × K :=
  fun i => if i ∈ T then act 0 (a i) (act 0 (a i) (0, 1)) else 0

theorem del_oneOn (a : ℕ → K) (b : ℕ) (T : Finset ℕ) :
    del a b (oneOn T) = vOn a (T.erase b) + a b • oneOn (T.erase b) := by
  funext i
  simp only [del, oneOn, vOn, Pi.add_apply, Pi.smul_apply, Finset.mem_erase]
  by_cases hi : i = b
  · simp [hi]
  · by_cases hT : i ∈ T
    · simp [hi, hT, act_eq (a b)]
    · simp [hi, hT, act_zero]

theorem del_vOn (a : ℕ → K) (b : ℕ) (T : Finset ℕ) :
    del a b (vOn a T) = v2On a (T.erase b) + a b • vOn a (T.erase b) := by
  funext i
  simp only [del, vOn, v2On, Pi.add_apply, Pi.smul_apply, Finset.mem_erase]
  by_cases hi : i = b
  · simp [hi]
  · by_cases hT : i ∈ T
    · simp [hi, hT, act_eq (a b) (a i) (act 0 (a i) (0, 1))]
    · simp [hi, hT, act_zero]

/-- Functions supported on `T`. -/
def suppOn (T : Finset ℕ) : Submodule K (ℕ → K × K) where
  carrier := {g | ∀ i ∉ T, g i = 0}
  add_mem' hg hh i hi := by simp [hg i hi, hh i hi]
  zero_mem' _ _ := rfl
  smul_mem' k g hg i hi := by simp [hg i hi]

instance suppOn_fd (T : Finset ℕ) : FiniteDimensional K (suppOn (K := K) T) := by
  let f : (suppOn (K := K) T) →ₗ[K] (T → K × K) :=
    { toFun := fun g i => (g : ℕ → K × K) i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hf : Function.Injective f := by
    intro g h e
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ T
    · exact congrFun e ⟨i, hi⟩
    · rw [g.2 i hi, h.2 i hi]
  exact Module.Finite.of_injective f hf

theorem oneOn_mem_suppOn (T : Finset ℕ) : oneOn (K := K) T ∈ suppOn T := by
  intro i hi; simp [oneOn, hi]

theorem vOn_mem_suppOn (a : ℕ → K) (T : Finset ℕ) : vOn a T ∈ suppOn T := by
  intro i hi; simp [vOn, hi]

theorem v2On_mem_suppOn (a : ℕ → K) (T : Finset ℕ) : v2On a T ∈ suppOn T := by
  intro i hi; simp [v2On, hi]

theorem del_mem_suppOn (a : ℕ → K) (b : ℕ) {T : Finset ℕ} {g : ℕ → K × K}
    (hg : g ∈ suppOn T) : del a b g ∈ suppOn (T.erase b) := by
  intro i hi
  simp only [del]
  split_ifs with h
  · rfl
  · rw [Finset.mem_erase, not_and_or, not_not] at hi
    rcases hi with hi | hi
    · exact absurd hi h
    · rw [hg i hi, act_zero]

/-- `A_T = G_T ⊕ ⟨1⟩`. -/
def AS (G : Finset ℕ → Submodule K (ℕ → K × K)) (T : Finset ℕ) : Submodule K (ℕ → K × K) :=
  G T ⊔ Submodule.span K {oneOn T}

/-- The polynomial condition of `Spaces.deg`. -/
def DegOK (a : ℕ → K) (T : Finset ℕ) (g : ℕ → K × K) : Prop :=
  ∃ p q : Polynomial K,
    p.natDegree ≤ T.card - 2 ∧ q.natDegree ≤ T.card - 2 ∧
    (∀ i ∈ T, g i = (p.eval (a i), q.eval (a i))) ∧
    q.coeff 0 = (∏ i ∈ T, -a i) * p.coeff (T.card - 2)

/-- The properties of `Spaces` (other than `det`) at one set `T`. -/
structure GoodAt (a : ℕ → K) (G : Finset ℕ → Submodule K (ℕ → K × K)) (T : Finset ℕ) :
    Prop where
  supp : G T ≤ suppOn T
  dim : T.Nonempty → Module.finrank K (G T) + 1 = T.card
  one : T.Nonempty → oneOn T ∉ G T
  del : 2 ≤ T.card → ∀ b ∈ T, Submodule.map (delL a b) (G T) = AS G (T.erase b)
  deg : 2 ≤ T.card → ∀ g ∈ G T, DegOK a T g

/-- The nodes as a polynomial's roots. -/
noncomputable def PT (a : ℕ → K) (T : Finset ℕ) : Polynomial K := ∏ i ∈ T, (X - C (a i))

end Basic

section Small
variable {K : Type} [Field K]

/-- Polynomials in the nodes with nonzero constant term are nonzero. -/
theorem Generic.ne_zero_of_const {a : ℕ → K} (h : Generic a) (P : MvPolynomial ℕ ℤ)
    (hP : MvPolynomial.constantCoeff P ≠ 0) : MvPolynomial.aeval a P ≠ 0 := by
  obtain ⟨O, k, _, _, π, hπ⟩ := h.small
  choose hm hz using hπ
  let a' : ℕ → O := fun l => ⟨a l, hm l⟩
  have e1 : MvPolynomial.aeval a P = O.subtype (MvPolynomial.aeval a' P) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
    congr 1
  have e2 : π (MvPolynomial.aeval a' P) = ((MvPolynomial.constantCoeff P : ℤ) : k) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_comp_left]
    have : (π ∘ a') = fun _ => 0 := funext fun l => hz l
    rw [this]
    rw [MvPolynomial.eval₂_zero'_apply]
    rw [show (π.comp (algebraMap ℤ O)) = Int.castRingHom k from Subsingleton.elim _ _]
    rfl
  intro h0
  rw [e1] at h0
  have h1 : MvPolynomial.aeval a' P = 0 :=
    O.subtype_injective (by rw [h0, map_zero])
  rw [h1, map_zero] at e2
  exact hP (by exact_mod_cast e2.symm)

end Small

end DW

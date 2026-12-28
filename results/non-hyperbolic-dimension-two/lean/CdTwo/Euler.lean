import CdTwo.Comp

/-!
The cells of the levels of the cover, counted up to the kernel `N` of the height
homomorphism, and the choice of a component and a level with alternating sum above one.
-/

open Finset

namespace CdTwo

variable {ι : Type} [LinearOrder ι]

/-- The number of cubes of dimension `k`. -/
noncomputable def num (X : Cx ι) (k : ℕ) : ℕ := Nat.card {c : X.Cube // (X.col c).card = k}

namespace Based

variable {X : Cx ι} (B : Based X)

/-- Orbits of `k`-cubes of the cover that cross level `t`: a cube below and the height of a lift. -/
def Cr (t : ℤ) (k : ℕ) : Type := {q : X.Cube × ℤ // (X.col q.1).card = k ∧
  (∃ a, Multiplicative.toAdd (B.φ a) = q.2) ∧ q.2 + B.pot (B.lv q.1) ≤ t ∧
  t < q.2 + B.pot (B.lv q.1) + k}

/-- Heights of the deck group are the multiples of one positive number, at most the number of
vertices. -/
lemma period [Finite X.Cube] (D : ConeData X false) : ∃ h : ℕ, 0 < h ∧ h ≤ num X 0 ∧
    ∀ m : ℤ, (∃ a, Multiplicative.toAdd (B.φ a) = m) ↔ (h : ℤ) ∣ m := by
  classical
  -- follow outgoing edges from the base point
  let V := {c : X.Cube // (X.col c).card = 0}
  have hD : ∀ v : V, X.col (D.ap v.1) = {D.o v.1} ∧ X.d false (D.o v.1) (D.ap v.1) = v.1 := by
    rintro ⟨v, hv⟩
    have hv : X.col v = ∅ := card_eq_zero.mp hv
    have hn : ¬ D.In v := fun h => by have := (D.a₃ v h).1; rw [hv] at this; simp at this
    obtain ⟨-, h2, h3, -⟩ := D.a₁ v hn
    exact ⟨by rw [h2, hv]; rfl, h3⟩
  let nx : V → V := fun v => ⟨X.d true (D.o v.1) (D.ap v.1), by
    rw [X.col_d _ _ _ (by rw [(hD v).1]; simp), (hD v).1]; simp⟩
  let v : ℕ → V := fun j => nx^[j] ⟨B.b, by rw [B.b_col]; rfl⟩
  have hv : ∀ j, v (j + 1) = nx (v j) := fun j => Function.iterate_succ_apply' _ _ _
  have ex : ∀ j : ℕ, ∃ a, Multiplicative.toAdd (B.φ a) = B.pot (v 0).1 + j - B.pot (v j).1 := by
    intro j
    induction j with
    | zero => exact ⟨1, by rw [map_one]; simp⟩
    | succ j ih =>
      obtain ⟨a, ha⟩ := ih
      refine ⟨a * B.g (D.ap (v j).1), ?_⟩
      rw [MonoidHom.map_mul, toAdd_mul, ha, B.φ_g (hD (v j)).1, (hD (v j)).2, hv]
      show _ = _ - B.pot (X.d true _ _)
      push_cast; ring
  obtain ⟨i, j, hij, hvv⟩ : ∃ i j : Fin (Nat.card V + 1), i < j ∧ v i = v j := by
    have : ¬ Function.Injective fun i : Fin (Nat.card V + 1) => v i := fun h => by
      have := Nat.card_le_card_of_injective _ h
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at this; omega
    simp only [Function.Injective, not_forall] at this
    obtain ⟨i, j, h, hne⟩ := this
    rcases lt_or_gt_of_ne hne with hl | hl
    · exact ⟨i, j, hl, h⟩
    · exact ⟨j, i, hl, h.symm⟩
  let S : AddSubgroup ℤ :=
    { carrier := {m | ∃ a, Multiplicative.toAdd (B.φ a) = m}
      zero_mem' := ⟨1, by rw [map_one]; rfl⟩
      add_mem' := by rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact ⟨a * b, by rw [MonoidHom.map_mul, toAdd_mul]⟩
      neg_mem' := by rintro _ ⟨a, rfl⟩; exact ⟨a⁻¹, by rw [MonoidHom.map_inv, toAdd_inv]⟩ }
  have hl : ((j : ℕ) - (i : ℕ) : ℤ) ∈ S := by
    obtain ⟨a, ha⟩ := ex i
    obtain ⟨b, hb⟩ := ex j
    have := S.sub_mem ⟨b, rfl⟩ ⟨a, rfl⟩
    rw [ha, hb, hvv] at this
    convert this using 1; ring
  obtain ⟨g, hg⟩ := Int.subgroup_cyclic S
  have hS : ∀ m, m ∈ S ↔ g ∣ m := fun m => by
    rw [hg, AddSubgroup.mem_closure_singleton]
    constructor
    · rintro ⟨n, rfl⟩; exact ⟨n, by rw [smul_eq_mul, mul_comm]⟩
    · rintro ⟨n, rfl⟩; exact ⟨n, by rw [smul_eq_mul, mul_comm]⟩
  have hij : (i : ℕ) < (j : ℕ) := hij
  have hjV : (j : ℕ) ≤ Nat.card V := by have := j.2; omega
  have hd : (g.natAbs : ℤ) ∣ ((j : ℕ) - (i : ℕ) : ℤ) := Int.natAbs_dvd.mpr ((hS _).mp hl)
  have hle := Int.le_of_dvd (by omega) hd
  refine ⟨g.natAbs, ?_, ?_, fun m => (hS m).trans Int.natAbs_dvd.symm⟩
  · rcases Nat.eq_zero_or_pos g.natAbs with h0 | h0
    · rw [h0, Nat.cast_zero, zero_dvd_iff] at hd; omega
    · exact h0
  · show _ ≤ Nat.card V; omega

variable {B}

/-- Over one period, each `k`-cube is counted `k` times. -/
lemma period_sum [Finite X.Cube] {h : ℕ} (h0 : 0 < h)
    (hh : ∀ m : ℤ, (∃ a, Multiplicative.toAdd (B.φ a) = m) ↔ (h : ℤ) ∣ m) (k : ℕ) :
    (∀ t : Fin h, Finite (B.Cr (t : ℕ) k)) ∧
      ∑ t : Fin h, Nat.card (B.Cr (t : ℕ) k) = k * num X k := by
  have h0' : (0 : ℤ) < h := by omega
  let e : (Σ t : Fin h, B.Cr (t : ℕ) k) ≃ {c : X.Cube // (X.col c).card = k} × Fin k :=
    { toFun := fun p => (⟨p.2.1.1, p.2.2.1⟩,
        ⟨((p.1 : ℕ) - (p.2.1.2 + B.pot (B.lv p.2.1.1)) : ℤ).toNat, by
          have := p.2.2.2.2; omega⟩)
      invFun := fun p => ⟨⟨((B.pot (B.lv p.1.1) + (p.2 : ℕ)) % (h : ℤ)).toNat, by
          have := Int.emod_nonneg (B.pot (B.lv p.1.1) + (p.2 : ℕ)) h0'.ne'
          have := Int.emod_lt_of_pos (B.pot (B.lv p.1.1) + (p.2 : ℕ)) h0'
          omega⟩,
        ⟨(p.1.1, -(h * ((B.pot (B.lv p.1.1) + (p.2 : ℕ)) / (h : ℤ)))), p.1.2,
          (hh _).mpr ((dvd_mul_right _ _).neg_right), by
          have := Int.emod_nonneg (B.pot (B.lv p.1.1) + (p.2 : ℕ)) h0'.ne'
          have := Int.emod_add_mul_ediv (B.pot (B.lv p.1.1) + (p.2 : ℕ)) h
          have := p.2.2
          show _ ≤ ((Int.toNat _ : ℕ) : ℤ) ∧ ((Int.toNat _ : ℕ) : ℤ) < _
          constructor <;> simp only [] <;> omega⟩⟩
      left_inv := by
        rintro ⟨⟨t, ht⟩, ⟨⟨c, m⟩, hc, hm, h1, h2⟩⟩
        obtain ⟨q, rfl⟩ := (hh m).mp hm
        have h1 : (h : ℤ) * q + B.pot (B.lv c) ≤ (t : ℕ) := h1
        have h2 : ((t : ℕ) : ℤ) < h * q + B.pot (B.lv c) + k := h2
        have e1 : B.pot (B.lv c) + (((t : ℤ) - (h * q + B.pot (B.lv c))).toNat : ℤ) =
            t + h * (-q) := by rw [Int.toNat_of_nonneg (by omega)]; ring
        have e2 : (t + h * (-q) : ℤ) % h = t := by
          rw [Int.add_mul_emod_self_left]; exact Int.emod_eq_of_lt (by omega) (by omega)
        have e3 : (t + h * (-q) : ℤ) / h = -q := by
          rw [Int.add_mul_ediv_left _ _ h0'.ne', Int.ediv_eq_zero_of_lt (by omega) (by omega),
            zero_add]
        have a1 : ((B.pot (B.lv c) + (((t : ℤ) - (h * q + B.pot (B.lv c))).toNat : ℤ)) %
            (h : ℤ)).toNat = t := by rw [e1, e2]; rfl
        have a2 : -((h : ℤ) * ((B.pot (B.lv c) + (((t : ℤ) - (h * q + B.pot (B.lv c))).toNat : ℤ)) /
            (h : ℤ))) = h * q := by rw [e1, e3]; ring
        refine Sigma.subtype_ext (Fin.ext a1) (Prod.ext rfl a2)
      right_inv := by
        rintro ⟨⟨c, hc⟩, ⟨j, hj⟩⟩
        refine Prod.ext rfl (Fin.ext ?_)
        have := Int.emod_nonneg (B.pot (B.lv c) + (j : ℕ)) h0'.ne'
        have := Int.emod_add_mul_ediv (B.pot (B.lv c) + (j : ℕ)) h
        show (((Int.toNat ((B.pot (B.lv c) + (j : ℕ)) % h) : ℕ) : ℤ) -
          (-(h * ((B.pot (B.lv c) + (j : ℕ)) / h)) + B.pot (B.lv c)) : ℤ).toNat = j
        omega }
  have hf : Finite (Σ t : Fin h, B.Cr (t : ℕ) k) := Finite.of_equiv _ e.symm
  have hf' : ∀ t : Fin h, Finite (B.Cr (t : ℕ) k) := fun t =>
    Finite.of_injective (fun q => (⟨t, q⟩ : Σ t : Fin h, B.Cr (t : ℕ) k)) fun a b h => by simpa using h
  refine ⟨hf', ?_⟩
  rw [← Nat.card_sigma, Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin k),
    Fintype.card_fin, mul_comm]; rfl

variable (B)

/-- Some level has alternating sum above one, if there are enough edges and cubes. -/
theorem exists_level [Finite X.Cube] (D : ConeData X false)
    (hc : 2 * num X 2 + num X 0 < num X 1 + 3 * num X 3) :
    ∃ t : ℤ, (∀ k, Finite (B.Cr t k)) ∧
      1 + Nat.card (B.Cr t 2) < Nat.card (B.Cr t 1) + Nat.card (B.Cr t 3) := by
  obtain ⟨h, h0, hV, hh⟩ := B.period D
  by_contra hn
  have hn : ∀ t : Fin h, Nat.card (B.Cr (t : ℕ) 1) + Nat.card (B.Cr (t : ℕ) 3) ≤
      1 + Nat.card (B.Cr (t : ℕ) 2) := fun t => by
    by_contra h1
    exact hn ⟨(t : ℕ), fun k => (period_sum h0 hh k).1 t, not_le.mp h1⟩
  have := sum_le_sum fun t (_ : t ∈ (univ : Finset (Fin h))) => hn t
  rw [sum_add_distrib, sum_add_distrib, (period_sum h0 hh 1).2, (period_sum h0 hh 2).2,
    (period_sum h0 hh 3).2] at this
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
  omega

end Based

/-! ### Choosing a component -/

lemma Reach.trans {X : Cx ι} {a b c : X.Cube} {w w'} (h : Reach X a b w) (h' : Reach X b c w') :
    Reach X a c (w * w') := by
  induction h' with
  | nil => rwa [mul_one]
  | up he _ ih => rw [← mul_assoc]; exact .up he ih
  | down he _ ih => rw [← mul_assoc]; exact .down he ih

lemma Reach.symm {X : Cx ι} {a b : X.Cube} {w} (h : Reach X a b w) : ∃ w', Reach X b a w' := by
  induction h with
  | nil => exact ⟨1, .nil⟩
  | up he _ ih => obtain ⟨w', h'⟩ := ih; exact ⟨_, (Reach.down he .nil).trans h'⟩
  | down he _ ih => obtain ⟨w', h'⟩ := ih; exact ⟨_, (Reach.up he .nil).trans h'⟩

/-- An inequality between cube counts holds in some component. -/
theorem exists_comp {X : Cx ι} [Finite X.Cube] (L : Low X)
    (hc : 2 * num X 2 + num X 0 < num X 1 + 3 * num X 3) :
    ∃ b, X.col b = ∅ ∧ 2 * num (comp L b) 2 + num (comp L b) 0 <
      num (comp L b) 1 + 3 * num (comp L b) 3 := by
  classical
  let s : Setoid X.Cube :=
    { r := fun c c' => ∃ w, Reach X (L.lv c) (L.lv c') w
      iseqv := ⟨fun _ => ⟨1, .nil⟩, fun ⟨_, h⟩ => h.symm, fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.trans h'⟩⟩ }
  have : Fintype (Quotient s) := Fintype.ofFinite _
  by_contra hn
  push Not at hn
  have key : ∀ k, num X k = ∑ q : Quotient s, num (comp L (L.lv q.out)) k := by
    intro k
    have e1 : {c : X.Cube // (X.col c).card = k} ≃
        Σ q : Quotient s, {c : (comp L (L.lv q.out)).Cube // ((comp L (L.lv q.out)).col c).card = k} :=
      (Equiv.sigmaFiberEquiv fun c : {c : X.Cube // (X.col c).card = k} =>
        (Quotient.mk s c.1)).symm.trans (Equiv.sigmaCongrRight fun q =>
        { toFun := fun c => ⟨⟨c.1.1, by
            have : s q.out c.1.1 := Quotient.exact ((Quotient.out_eq q).trans c.2.symm)
            exact this⟩, c.1.2⟩
          invFun := fun c => ⟨⟨c.1.1, c.2⟩, by
            have : s q.out c.1.1 := c.1.2
            exact (Quotient.sound this).symm.trans (Quotient.out_eq q)⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl })
    unfold num
    rw [Nat.card_congr e1, Nat.card_sigma]
  have := sum_le_sum fun q (_ : q ∈ (univ : Finset (Quotient s))) => hn _ (L.lv_col q.out)
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← key, ← key, ← key, ← key] at this
  omega

end CdTwo

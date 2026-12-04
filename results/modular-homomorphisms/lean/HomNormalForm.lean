import HomCoefficient

namespace HomTransfer

universe u v w

variable {σ : Signature.{u}} {X : Type v} {n : ℕ}

/-- A finite representative stores its vertex type and the actual interpreted relations. -/
structure Template (σ : Signature.{u}) where
  Vertex : Type w
  [fintype : Fintype Vertex]
  [decEq : DecidableEq Vertex]
  relations : Relations σ Vertex

attribute [instance] Template.fintype Template.decEq

abbrev Template.Omitted (T : Template σ) :=
  ↥((Finset.univ : Finset T.Vertex).powerset.erase ∅)


/-- The representative for each nonempty omission is supplied with its actual relational
isomorphism. Its position is strictly smaller than the source position. -/
structure RepresentativeTable (σ : Signature.{u}) (n : ℕ) where
  template : Fin n → Template.{u, w} σ
  representative : (i : Fin n) → (template i).Omitted → Fin n
  before : ∀ i omitted, (representative i omitted).val < i.val
  inducedIso : ∀ i (omitted : (template i).Omitted),
    Iso (induced (template i).relations (Finset.univ \ omitted.1))
      (template (representative i omitted)).relations
  distinct : ∀ i j, Nonempty (Iso (template i).relations (template j).relations) → i = j

namespace RepresentativeTable

variable (tab : RepresentativeTable σ n)

noncomputable def homCount (S : Relations σ X) (i : Fin n) : ℤ :=
  Nat.card (Hom S (tab.template i).relations)

noncomputable def period (q : ℕ) (i : Fin n) : ℕ :=
  coefficientPeriod q (Nat.card (Iso (tab.template i).relations (tab.template i).relations))

noncomputable def evaluation (S : Relations σ X) (c : Fin n → ℤ) : ℤ :=
  ∑ i, c i * tab.homCount S i

/-- The signed Möbius weights of all omissions assigned to one representative are added. -/
noncomputable def mergedWeight (i j : Fin n) : ℤ :=
  ∑ omitted : (tab.template i).Omitted,
    if tab.representative i omitted = j then (-1 : ℤ) ^ omitted.1.card else 0

private noncomputable def homIsoEquiv {A B : Type w} {T : Relations σ A} {U : Relations σ B}
    (S : Relations σ X) (e : Iso T U) : Hom S T ≃ Hom S U :=
  Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl X) e.1) (by
    intro f
    change Preserves S T f ↔ Preserves S U (e.1 ∘ f)
    constructor
    · exact fun h r t ht => (e.2 r (f ∘ t)).2 (h r t ht)
    · exact fun h r t ht => (e.2 r (f ∘ t)).1 (h r t ht))

theorem omitted_vertex_card_lt (i : Fin n) (omitted : (tab.template i).Omitted) :
    Nat.card (tab.template (tab.representative i omitted)).Vertex <
      Nat.card (tab.template i).Vertex := by
  rw [← Nat.card_congr (tab.inducedIso i omitted).1]
  exact properContribution_card_lt omitted.2

private theorem mergedWeight_eq_zero (i j : Fin n) (h : i.val ≤ j.val) :
    tab.mergedWeight i j = 0 := by
  unfold mergedWeight
  apply Finset.sum_eq_zero
  intro omitted _
  have hne : tab.representative i omitted ≠ j := by
    intro he
    have := tab.before i omitted
    rw [he] at this
    omega
  rw [if_neg hne]

theorem evaluation_mergedWeight (S : Relations σ X) (i : Fin n) :
    tab.evaluation S (tab.mergedWeight i) = properContribution S (tab.template i).relations := by
  classical
  unfold evaluation mergedWeight
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
  unfold properContribution
  conv_rhs => rw [← Finset.sum_attach]
  apply Finset.sum_congr rfl
  intro omitted _
  have hcard := Nat.card_congr (homIsoEquiv S (tab.inducedIso i omitted))
  rw [homCount, ← hcard]

def canonical (q : ℕ) (a : ℤ) : ℕ := (a % (q : ℤ)).toNat

private theorem canonical_coe {q : ℕ} (hq : 0 < q) (a : ℤ) :
    (canonical q a : ℤ) = a % (q : ℤ) := by
  unfold canonical
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (ne_of_gt (Int.natCast_pos.mpr hq)))

/-- Replace one coefficient and add the resulting signed carries to its smaller representatives. -/
noncomputable def step (q : ℕ) (i : Fin n) (c : Fin n → ℤ) (j : Fin n) : ℤ :=
  let a := canonical q (c i)
  let p := tab.period q i
  c j + (if j = i then (a % p : ℕ) - c i else 0) -
    ((p * (a / p) : ℕ) : ℤ) * tab.mergedWeight i j

theorem step_self (q : ℕ) (i : Fin n) (c : Fin n → ℤ) :
    tab.step q i c i = (canonical q (c i) % tab.period q i : ℕ) := by
  simp only [step, if_true, mergedWeight_eq_zero tab i i le_rfl, mul_zero, sub_zero]
  ring

theorem step_unchanged_later (q : ℕ) (i j : Fin n) (c : Fin n → ℤ)
    (h : i.val < j.val) : tab.step q i c j = c j := by
  have hne : j ≠ i := by
    intro he
    subst j
    exact (Nat.lt_irrefl _) h
  simp [step, hne, mergedWeight_eq_zero tab i j h.le]

private theorem step_evaluation_eq (S : Relations σ X) (q : ℕ) (i : Fin n) (c : Fin n → ℤ) :
    let a := canonical q (c i)
    let p := tab.period q i
    tab.evaluation S (tab.step q i c) = tab.evaluation S c +
      ((a % p : ℕ) - c i) * tab.homCount S i -
        ((p * (a / p) : ℕ) : ℤ) * properContribution S (tab.template i).relations := by
  have hw := evaluation_mergedWeight tab S i
  unfold evaluation at hw
  simp only [step, evaluation, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, mul_assoc, ← Finset.mul_sum,
    hw]

theorem step_evaluation (S : Relations σ X) [Fintype X] {q : ℕ} (hq : 0 < q)
    (i : Fin n) (c : Fin n → ℤ) :
    Int.ModEq (q : ℤ) (tab.evaluation S (tab.step q i c)) (tab.evaluation S c) := by
  let a := canonical q (c i)
  let p := tab.period q i
  let k := p * (a / p)
  let h := tab.homCount S i
  let b := properContribution S (tab.template i).relations
  let r := tab.evaluation S c - c i * h
  have hcanon : Int.ModEq (q : ℤ) (a : ℤ) (c i) := by
    change Int.ModEq (q : ℤ) (canonical q (c i) : ℤ) (c i)
    rw [canonical_coe hq]
    exact Int.mod_modEq _ _
  have hn : Int.ModEq (q : ℤ) ((a : ℤ) * h) ((a % p : ℕ) * h - (k : ℤ) * b) :=
    normalize_coefficient S (tab.template i).relations q a
  have hstep : tab.evaluation S (tab.step q i c) =
      r + ((a % p : ℕ) * h - (k : ℤ) * b) := by
    rw [step_evaluation_eq]
    dsimp only [a, p, k, h, b, r]
    ring
  rw [hstep, show tab.evaluation S c = r + c i * h by dsimp [r]; ring]
  exact (Int.ModEq.refl r).add (hn.symm.trans (hcanon.mul_right h))

def InRange (q : ℕ) (c : Fin n → ℤ) (i : Fin n) : Prop :=
  0 ≤ c i ∧ c i < (tab.period q i : ℤ)

theorem step_range {q : ℕ} (hq : 0 < q) (i : Fin n) (c : Fin n → ℤ) :
    tab.InRange q (tab.step q i c) i := by
  unfold InRange
  rw [step_self]
  exact ⟨Int.natCast_nonneg _, Int.ofNat_lt.mpr (Nat.mod_lt _
    (coefficientPeriod_pos hq _))⟩

/-- Structurally recursive descent through the first k entries, from largest position to zero. -/
noncomputable def sweep (tab : RepresentativeTable σ n) (q : ℕ) :
    (k : ℕ) → k ≤ n → (Fin n → ℤ) → Fin n → ℤ
  | 0, _, c => c
  | k + 1, hk, c => sweep tab q k (Nat.le_of_succ_le hk) (tab.step q ⟨k, hk⟩ c)

theorem sweep_later (q : ℕ) (k : ℕ) (hk : k ≤ n) (c : Fin n → ℤ)
    (j : Fin n) (hj : k ≤ j.val) : tab.sweep q k hk c j = c j := by
  induction k generalizing c with
  | zero => rfl
  | succ k ih =>
      rw [sweep, ih _ _ (Nat.le_of_succ_le hj)]
      exact step_unchanged_later tab q ⟨k, hk⟩ j c hj

theorem sweep_range {q : ℕ} (hq : 0 < q) (k : ℕ) (hk : k ≤ n) (c : Fin n → ℤ)
    (j : Fin n) (hj : j.val < k) : tab.InRange q (tab.sweep q k hk c) j := by
  induction k generalizing c with
  | zero => omega
  | succ k ih =>
      rw [sweep]
      by_cases hlt : j.val < k
      · exact ih (Nat.le_of_succ_le hk) _ hlt
      · have hjk : j = ⟨k, hk⟩ := Fin.ext (by change j.val = k; omega)
        subst j
        unfold InRange
        rw [sweep_later tab q k (Nat.le_of_succ_le hk) _ _ le_rfl]
        exact step_range tab hq _ _

theorem sweep_evaluation (S : Relations σ X) [Fintype X] {q : ℕ} (hq : 0 < q)
    (k : ℕ) (hk : k ≤ n) (c : Fin n → ℤ) :
    Int.ModEq (q : ℤ) (tab.evaluation S (tab.sweep q k hk c)) (tab.evaluation S c) := by
  induction k generalizing c with
  | zero => exact Int.ModEq.refl _
  | succ k ih =>
      rw [sweep]
      exact (ih (Nat.le_of_succ_le hk) _).trans (step_evaluation tab S hq ⟨k, hk⟩ c)

/-- The full descending sweep preserves the count modulo q and all output coefficients lie in
their canonical ranges. The proof takes explicit induced isomorphisms as its finite table data. -/
theorem sweep_normal_form (S : Relations σ X) [Fintype X] {q : ℕ} (hq : 0 < q)
    (c : Fin n → ℤ) :
    let out := tab.sweep q n le_rfl c
    Int.ModEq (q : ℤ) (tab.evaluation S out) (tab.evaluation S c) ∧
      ∀ i, tab.InRange q out i :=
  ⟨sweep_evaluation tab S hq n le_rfl c, fun i => sweep_range tab hq n le_rfl c i i.isLt⟩

theorem step_fixed_of_range {q : ℕ} (hq : 0 < q) (i : Fin n) (c : Fin n → ℤ)
    (hi : tab.InRange q c i) : tab.step q i c = c := by
  have hpq : tab.period q i ≤ q := Nat.div_le_self _ _
  have hiq : c i < (q : ℤ) := hi.2.trans_le (Int.ofNat_le.mpr hpq)
  have ha : (canonical q (c i) : ℤ) = c i :=
    (canonical_coe hq _).trans (Int.emod_eq_of_lt hi.1 hiq)
  have hb : canonical q (c i) < tab.period q i := Int.ofNat_lt.mp (by rw [ha]; exact hi.2)
  funext j
  simp [step, Nat.mod_eq_of_lt hb, Nat.div_eq_of_lt hb, ha]

theorem sweep_fixed_of_ranges {q : ℕ} (hq : 0 < q) (k : ℕ) (hk : k ≤ n) (c : Fin n → ℤ)
    (hr : ∀ i, tab.InRange q c i) : tab.sweep q k hk c = c := by
  induction k with
  | zero => rfl
  | succ k ih =>
      rw [sweep, step_fixed_of_range tab hq ⟨k, hk⟩ c (hr _)]
      exact ih (Nat.le_of_succ_le hk)

def unitCoefficient (j : Fin n) (i : Fin n) : ℤ := if i = j then 1 else 0

/-- When q does not divide the automorphism count, a unit input is already normalized. -/
theorem sweep_unit_stable {q : ℕ} (hq : 0 < q) (j : Fin n)
    (hndvd : ¬ q ∣ Nat.card (Iso (tab.template j).relations (tab.template j).relations)) :
    tab.sweep q n le_rfl (unitCoefficient j) = unitCoefficient j := by
  have hp : 0 < tab.period q j := coefficientPeriod_pos hq _
  have hne : tab.period q j ≠ 1 := by
    intro he
    have hd := coefficientPeriod_mul_dvd q
      (Nat.card (Iso (tab.template j).relations (tab.template j).relations))
    change q ∣ tab.period q j * _ at hd
    rw [he, one_mul] at hd
    exact hndvd hd
  have hlt : 1 < tab.period q j := by omega
  apply sweep_fixed_of_ranges tab hq
  intro i
  by_cases e : i = j
  · subst i
    unfold InRange
    simp only [unitCoefficient, if_true]
    exact ⟨by norm_num, Int.ofNat_lt.mpr hlt⟩
  · unfold InRange
    simp only [unitCoefficient, if_neg e]
    exact ⟨le_rfl, Int.natCast_pos.mpr (coefficientPeriod_pos hq _)⟩

theorem sweep_unit_stable_prime_power {p a v u : ℕ} (hp : Nat.Prime p) (hva : v < a)
    (j : Fin n)
    (haut : Nat.card (Iso (tab.template j).relations (tab.template j).relations) = p^v * u)
    (hu : ¬ p ∣ u) :
    tab.sweep (p^a) n le_rfl (unitCoefficient j) = unitCoefficient j := by
  apply sweep_unit_stable tab (pow_pos hp.pos _) j
  rw [haut]
  intro hd
  apply hu
  have hdiv : p^(v+1) ∣ p^v * u :=
    (pow_dvd_pow p (Nat.succ_le_of_lt hva)).trans hd
  rw [pow_succ] at hdiv
  exact Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos _) hdiv

end RepresentativeTable

end HomTransfer

#print axioms HomTransfer.RepresentativeTable.omitted_vertex_card_lt
#print axioms HomTransfer.RepresentativeTable.evaluation_mergedWeight
#print axioms HomTransfer.RepresentativeTable.sweep_normal_form
#print axioms HomTransfer.RepresentativeTable.sweep_unit_stable_prime_power

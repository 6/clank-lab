import Tau.Statement

namespace TauNewton

open AddMonoidAlgebra

abbrev Point := ℤ × ℤ
abbrev Laurent (K : Type*) [Field K] := AddMonoidAlgebra K Point
abbrev FactorIndex (m : ℕ) := Fin m ⊕ Fin m

variable {K : Type*} [Field K]

def Exposes (S : Finset Point) (p w : Point) : Prop :=
  ∀ q ∈ S, q ≠ p → wt w p < wt w q

def Along (h : Laurent K) (d : Point) : Prop :=
  ∃ a : Point, ∀ p ∈ h.coeff.support, ∃ k : ℤ, p = a + k • d

def Admissible {ι : Type*} (d : ι → Point) (w : Point) : Prop :=
  ∀ i, wt w (d i) ≠ 0

def signature {ι : Type*} (d : ι → Point) (w : Point) : ι → Bool :=
  fun i => decide (0 < wt w (d i))

open Classical in
noncomputable def signatures {ι : Type*} [Fintype ι] (d : ι → Point) :
    Finset (ι → Bool) :=
  Finset.univ.filter fun σ => ∃ w, Admissible d w ∧ signature d w = σ

def oriented {ι : Type*} (d : ι → Point) (σ : ι → Bool) (i : ι) : Point :=
  if σ i then d i else -d i

/-- The slope, with a separate value for vertical directions. -/
def slope (d : Point) : Option ℚ :=
  if d.1 = 0 then none else some ((d.2 : ℚ) / (d.1 : ℚ))

open Classical in
noncomputable def minPoint (h : Laurent K) (w : Point) : Point :=
  if hn : h.coeff.support.Nonempty then
    (Finset.exists_min_image h.coeff.support (wt w) hn).choose
  else 0

noncomputable def endpoint {ι : Type*} (d : ι → Point) (σ : ι → Bool)
    (h : ι → Laurent K) (i : ι) : Point :=
  minPoint (h i) (oriented d σ i)

noncomputable def normalized {ι : Type*} (d : ι → Point) (σ : ι → Bool)
    (h : ι → Laurent K) (i : ι) : Laurent K :=
  let e := endpoint d σ h i
  single (-e) (((h i).coeff e)⁻¹) * h i

def slopeSet {ι : Type*} [Fintype ι] (d : ι → Point) : Finset (Option ℚ) :=
  Finset.univ.image fun i => slope (d i)

open Classical in
noncomputable def slopeWeight {ι : Type*} (d : ι → Point) (σ : ι → Bool)
    (s : Option ℚ) : Point :=
  if hs : ∃ i, slope (d i) = s then oriented d σ hs.choose else 0

noncomputable def endpointSum {ι : Type*} [Fintype ι]
    (d : ι → Point) (σ : ι → Bool) (h : ι → Laurent K) (e : Fin m → ι) : Point :=
  ∑ j, endpoint d σ h (e j)

noncomputable def slopeProduct {ι : Type*} (d : ι → Point) (σ : ι → Bool)
    (h : ι → Laurent K) (e : Fin m → ι) (s : Option ℚ) : Laurent K :=
  ∏ j ∈ Finset.univ.filter (fun j => slope (d (e j)) = s), normalized d σ h (e j)

open Classical in
noncomputable def candidates {m : ℕ} (d : FactorIndex m → Point)
    (σ : FactorIndex m → Bool) (f g : Fin m → Laurent K) : Finset Point :=
  let h := Sum.elim f g
  let a := endpointSum d σ h Sum.inl
  let b := endpointSum d σ h Sum.inr
  let diff := fun s => slopeProduct d σ h Sum.inl s - slopeProduct d σ h Sum.inr s
  insert a (insert b (((slopeSet d).filter fun s => diff s ≠ 0).image
    fun s => a + minPoint (diff s) (slopeWeight d σ s)))

structure Inputs : Prop where
  expose :
    ∀ {ι : Type} [Fintype ι] (d : ι → Point), (∀ i, d i ≠ 0) →
      ∀ S p, IsVertex S p → ∃ w, Admissible d w ∧ Exposes S p w
  sectors :
    ∀ {ι : Type} [Fintype ι] (d : ι → Point), (∀ i, d i ≠ 0) →
      (signatures d).card ≤ max 1 (2 * Fintype.card ι)
  candidate :
    ∀ {m : ℕ} (d : FactorIndex m → Point) (f g : Fin m → Laurent K),
      (∀ i, d i ≠ 0) → (∀ i, Along (Sum.elim f g i) (d i)) →
      ∀ p w, Admissible d w →
        p ∈ ((∏ j, f j) + ∏ j, g j).coeff.support →
        Exposes ((∏ j, f j) + ∏ j, g j).coeff.support p w →
        p ∈ candidates d (signature d w) f g
  candidateCard :
    ∀ {m : ℕ} (d : FactorIndex m → Point) σ (f g : Fin m → Laurent K),
      (candidates d σ f g).card ≤ 2 * m + 2

theorem exists_along (h : Laurent K) (hh : IsCollinear h) :
    ∃ d : Point, d ≠ 0 ∧ Along h d := by
  obtain ⟨a, d, hd⟩ := hh
  by_cases hz : d = 0
  · refine ⟨(1, 0), by decide, a, ?_⟩
    intro p hp
    obtain ⟨k, hk⟩ := hd p hp
    refine ⟨0, ?_⟩
    simpa [hz] using hk
  · exact ⟨d, hz, a, hd⟩

theorem main_of_inputs (inputs : Inputs (K := K)) : Claim (K := K) := by
  classical
  intro m f g hf hg
  let h : FactorIndex m → Laurent K := Sum.elim f g
  have hcol (i : FactorIndex m) : IsCollinear (h i) := by
    cases i with
    | inl j => exact hf j
    | inr j => exact hg j
  choose d hd halong using fun i => exists_along (h i) (hcol i)
  let F : Laurent K := (∏ j, f j) + ∏ j, g j
  let S := F.coeff.support
  let U := (signatures d).biUnion fun σ => candidates d σ f g
  have hsubset : S.filter (IsVertex S) ⊆ U := by
    intro p hp
    have hpv := (Finset.mem_filter.mp hp).2
    obtain ⟨w, hw, hex⟩ := inputs.expose d hd S p hpv
    refine Finset.mem_biUnion.mpr ⟨signature d w, ?_, ?_⟩
    · simp only [signatures, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨w, hw, rfl⟩
    · exact inputs.candidate d f g hd halong p w hw hpv.1 hex
  have hsectors : (signatures d).card ≤ max 1 (4 * m) := by
    simpa [FactorIndex, Fintype.card_sum, Fintype.card_fin, Nat.mul_add,
      show 2 * m + 2 * m = 4 * m by omega] using inputs.sectors d hd
  change (S.filter (IsVertex S)).card ≤ _
  calc
    _ ≤ U.card := Finset.card_le_card hsubset
    _ ≤ ∑ σ ∈ signatures d, (candidates d σ f g).card := Finset.card_biUnion_le
    _ ≤ ∑ _σ ∈ signatures d, (2 * m + 2) :=
      Finset.sum_le_sum fun σ _ => inputs.candidateCard d σ f g
    _ = (signatures d).card * (2 * m + 2) := by simp
    _ ≤ max 1 (4 * m) * (2 * m + 2) := Nat.mul_le_mul_right _ hsectors
    _ ≤ 8 * m ^ 2 + 8 * m + 2 := by
      cases m with
      | zero => decide
      | succ m =>
        rw [max_eq_right (by omega : 1 ≤ 4 * (m + 1))]
        nlinarith

end TauNewton

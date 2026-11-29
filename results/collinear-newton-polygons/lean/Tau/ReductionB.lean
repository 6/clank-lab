import Tau.StatementB
import Tau.MarksB
import Tau.Proof

namespace TauNewton

variable {K : Type*} [Field K]

def Separates (M : Finset Point) (w : Point) : Prop :=
  Set.InjOn (wt w) (M : Set Point)

def Wins (M : Finset Point) (w q : Point) : Prop :=
  0 < wt w q ∧ ∀ r ∈ M, 0 < wt w r → wt w q ≤ wt w r

open Classical in
noncomputable def envelopePairs {ι : Type*} [Fintype ι] (d : ι → Point)
    (M : Finset Point) : Finset ((ι → Bool) × Point) :=
  ((signatures d).product M).filter fun x =>
    ∃ w : Point, Admissible d w ∧ w.1 ≠ 0 ∧ Separates M w ∧
      signature d w = x.1 ∧ Wins M w x.2

/-- The finite planar lower-envelope bound needed for Claim B. -/
def EnvelopeBound : Prop :=
  ∀ {ι : Type} [Fintype ι] (d : ι → Point), (∀ i, d i ≠ 0) →
    ∀ M : Finset Point, (envelopePairs d M).card ≤ 8 * M.card + 4 * Fintype.card ι + 4

theorem expose_separating {ι : Type} [Fintype ι] (d : ι → Point) (hd : ∀ i, d i ≠ 0)
    (M S : Finset Point) (p : Point) (hp : IsVertex S p) :
    ∃ w, Admissible d w ∧ w.1 ≠ 0 ∧ Separates M w ∧ Exposes S p w := by
  classical
  let D := insert (1, 0) (Finset.univ.image d ∪
    (((M.product M).image fun qr => qr.1 - qr.2).erase 0))
  have hdD (u : D) : (u : Point) ≠ 0 := by
    intro he
    have hu := u.property
    rw [he] at hu
    simp only [D, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_erase] at hu
    rcases hu with h | ⟨i, _, hi⟩ | ⟨hh, _⟩
    · exact (by decide : (0 : Point) ≠ (1, 0)) h
    · exact hd i hi
    · exact hh rfl
  obtain ⟨w, hw, hExp⟩ := expose_input (fun u : D => (u : Point)) hdD S p hp
  refine ⟨w, fun i => hw ⟨d i, Finset.mem_insert_of_mem
    (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩))⟩, ?_, ?_, hExp⟩
  · simpa [wt] using hw ⟨(1, 0), Finset.mem_insert_self _ _⟩
  · intro q hq r hr he
    by_contra hne
    have hm : q - r ∈ D := Finset.mem_insert_of_mem (Finset.mem_union_right _
      (Finset.mem_erase.mpr ⟨sub_ne_zero.mpr hne, Finset.mem_image.mpr
        ⟨(q, r), Finset.mem_product.mpr ⟨hq, hr⟩, rfl⟩⟩))
    exact (hw ⟨q - r, hm⟩) (by change wt w (q - r) = 0; rw [wt_sub_point, he, sub_self])

theorem mainB_of_envelope (envelope : EnvelopeBound) : ClaimB (K := K) := by
  classical
  intro m f g hf hg
  by_cases hm : m = 0
  · subst m
    simpa using (claim (K := K) 0 f g hf hg)
  let h : FactorIndex m → Laurent K := Sum.elim f g
  have hcol (i : FactorIndex m) : IsCollinear (h i) := by
    cases i with
    | inl j => exact hf j
    | inr j => exact hg j
  choose d hd ha using fun i => exists_along (h i) (hcol i)
  let S := ((∏ j, f j) + ∏ j, g j).coeff.support
  let M := globalMarks d f g
  let a := fun σ => endpointSum d σ h Sum.inl
  let b := fun σ => endpointSum d σ h Sum.inr
  let E := (signatures d).image a ∪ (signatures d).image b
  let C := (envelopePairs d M).image fun x => a x.1 + x.2
  have hsub : S.filter (IsVertex S) ⊆ E ∪ C := by
    intro p hp
    have hpv := (Finset.mem_filter.mp hp).2
    obtain ⟨w, hw, hx, hsep, hex⟩ := expose_separating d hd M S p hpv
    have hsig : signature d w ∈ signatures d := by
      simp only [signatures, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨w, hw, rfl⟩
    rcases candidate_global d f g hd ha p w hw hpv.1 hex with he | he | ⟨q, hq, he, hwin⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image.mpr ⟨_, hsig, he.symm⟩))
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨_, hsig, he.symm⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(signature d w, q),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hsig, hq⟩, w, hw, hx, hsep, rfl, hwin⟩,
        he.symm⟩)
  have hdcard : Fintype.card (FactorIndex m) = 2 * m := by simp [FactorIndex, two_mul]
  have hs : (signatures d).card ≤ 4 * m := by
    have h := sectors_input d hd
    rw [hdcard, show 2 * (2 * m) = 4 * m by omega, max_eq_right (by omega : 1 ≤ 4 * m)] at h
    exact h
  have hE : E.card ≤ 8 * m := by
    have ha : ((signatures d).image a).card ≤ (signatures d).card := Finset.card_image_le
    have hb : ((signatures d).image b).card ≤ (signatures d).card := Finset.card_image_le
    exact (Finset.card_union_le _ _).trans (by omega)
  have hC : C.card ≤ 8 * M.card + 4 * (2 * m) + 4 :=
    Finset.card_image_le.trans (by simpa [hdcard] using envelope d hd M)
  have hM : M.card ≤ 4 * m := card_globalMarks d f g
  change (S.filter (IsVertex S)).card ≤ _
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

end TauNewton

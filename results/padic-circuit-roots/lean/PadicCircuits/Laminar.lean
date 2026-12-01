import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Topology.MetricSpace.Defs

/-! Counting the distinct clusters of a finite family of p-adic centers. -/

namespace LocalFewnomial

variable {α : Type*} [DecidableEq α]

/-- Members of a laminar family which share an element are comparable. -/
def IsLaminar (F : Finset (Finset α)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, (∃ y ∈ A, y ∈ B) → A ⊆ B ∨ B ⊆ A

/-- Among nonempty clusters remaining after removal of a singleton, at
most one cluster can have its trace present as a second distinct member. -/
private theorem double_trace_card (T : Finset (Finset α)) (x : α)
    (hn : ∀ A ∈ T, A.Nonempty) (hl : IsLaminar T) :
    (T.filter fun A => x ∈ A ∧ A.erase x ∈ T).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro A hA B hB
  obtain ⟨hAT, hxA, hAe⟩ := Finset.mem_filter.mp hA
  obtain ⟨hBT, hxB, hBe⟩ := Finset.mem_filter.mp hB
  have reverse (S V : Finset α) (hST : S ∈ T) (hxS : x ∈ S)
      (hSe : S.erase x ∈ T) (hVe : V.erase x ∈ T) (hSV : S ⊆ V) : V ⊆ S := by
    obtain ⟨y, hy⟩ := hn _ hSe
    obtain ⟨hyx, hyS⟩ := Finset.mem_erase.mp hy
    have hyV : y ∈ V.erase x := Finset.mem_erase.mpr ⟨hyx, hSV hyS⟩
    rcases hl S hST (V.erase x) hVe ⟨y, hyS, hyV⟩ with h | h
    · exact (Finset.notMem_erase x V (h hxS)).elim
    · intro z hz
      by_cases he : z = x
      · simpa [he] using hxS
      · exact h (Finset.mem_erase.mpr ⟨he, hz⟩)
  rcases hl A hAT B hBT ⟨x, hxA, hxB⟩ with h | h
  · exact Finset.Subset.antisymm h (reverse A B hAT hxA hAe hBe h)
  · exact Finset.Subset.antisymm (reverse B A hBT hxB hBe hAe h) h

/-- A laminar family of nonempty subsets of a nonempty finite ground set
has at most twice the size of the ground set minus one members. -/
theorem laminar_family_card (U : Finset α) (F : Finset (Finset α)) (hU : U.Nonempty)
    (hn : ∀ A ∈ F, A.Nonempty) (hsub : ∀ A ∈ F, A ⊆ U) (hl : IsLaminar F) :
    F.card + 1 ≤ 2 * U.card := by
  classical
  induction U using Finset.strongInductionOn generalizing F with
  | _ U ih =>
    obtain ⟨x, hx⟩ := hU
    by_cases hnext : (U.erase x).Nonempty
    · let T := F.erase {x}
      let double := fun A : Finset α => x ∈ A ∧ A.erase x ∈ T
      let good := T.filter fun A => ¬ double A
      let traces := good.image fun A => A.erase x
      have hTF : T ⊆ F := Finset.erase_subset _ _
      have hgT : good ⊆ T := Finset.filter_subset _ _
      have hd : (T.filter double).card ≤ 1 :=
        double_trace_card T x (fun A h => hn A (hTF h))
          (fun A hA B hB => hl A (hTF hA) B (hTF hB))
      have hinj : Set.InjOn (fun A : Finset α => A.erase x) (good : Set (Finset α)) := by
        intro A hA B hB he
        obtain ⟨hAT, hAg⟩ := Finset.mem_filter.mp hA
        obtain ⟨hBT, hBg⟩ := Finset.mem_filter.mp hB
        by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
        · have hh := congrArg (insert x) he
          simpa [Finset.insert_erase hxA, Finset.insert_erase hxB] using hh
        · have hh : A.erase x = B := he.trans (Finset.erase_eq_of_notMem hxB)
          exact (hAg ⟨hxA, hh ▸ hBT⟩).elim
        · have hh : B.erase x = A := he.symm.trans (Finset.erase_eq_of_notMem hxA)
          exact (hBg ⟨hxB, hh ▸ hAT⟩).elim
        · simpa [Finset.erase_eq_of_notMem hxA, Finset.erase_eq_of_notMem hxB] using he
      have herase {A : Finset α} (hA : A ∈ good) : (A.erase x).Nonempty := by
        apply Finset.nonempty_iff_ne_empty.mpr
        intro he
        rcases (Finset.erase_eq_empty_iff A x).mp he with he | he
        · exact (hn A (hTF (hgT hA))).ne_empty he
        · exact (Finset.mem_erase.mp (hgT hA)).1 he
      have monotone {A B : Finset α} (hab : A ⊆ B) : A.erase x ⊆ B.erase x := by
        intro y hy
        obtain ⟨hxy, hyA⟩ := Finset.mem_erase.mp hy
        exact Finset.mem_erase.mpr ⟨hxy, hab hyA⟩
      have hnt : ∀ A ∈ traces, A.Nonempty := by
        intro A hA
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
        exact herase hB
      have hst : ∀ A ∈ traces, A ⊆ U.erase x := by
        intro A hA
        obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hA
        exact monotone (hsub B (hTF (hgT hB)))
      have hlt : IsLaminar traces := by
        intro A hA B hB hinter
        obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
        obtain ⟨D, hD, rfl⟩ := Finset.mem_image.mp hB
        obtain ⟨y, hyC, hyD⟩ := hinter
        have h := hl C (hTF (hgT hC)) D (hTF (hgT hD))
          ⟨y, Finset.mem_of_mem_erase hyC, Finset.mem_of_mem_erase hyD⟩
        exact h.imp monotone monotone
      have hrec := ih (U.erase x) (Finset.erase_ssubset hx) traces hnext hnt hst hlt
      have ht : traces.card = good.card := Finset.card_image_of_injOn hinj
      have hp : (T.filter double).card + good.card = T.card :=
        Finset.card_filter_add_card_filter_not double
      have hUcard := Finset.card_erase_add_one hx
      have hFcard : F.card ≤ T.card + 1 := by
        by_cases hxF : {x} ∈ F
        · exact (Finset.card_erase_add_one hxF).symm.le
        · simp [T, Finset.erase_eq_of_notMem hxF]
      omega
    · have hsmall : U = {x} := by
        rcases (Finset.erase_eq_empty_iff U x).mp
          (Finset.not_nonempty_iff_eq_empty.mp hnext) with h | h
        · simp [h] at hx
        · exact h
      have hF : F ⊆ {{x}} := by
        intro A hA
        apply Finset.mem_singleton.mpr
        apply (hn A hA).subset_singleton_iff.mp
        simpa [hsmall] using hsub A hA
      have hcard := Finset.card_le_card hF
      simp only [Finset.card_singleton] at hcard
      simp [hsmall]
      omega

/-- All nonempty traces of closed balls on the finite set of centers. -/
noncomputable def closedBallClusters {K : Type*} [MetricSpace K] (U : Finset K) :
    Finset (Finset K) := by
  classical
  exact U.powerset.filter fun A => A.Nonempty ∧ ∃ (a : K) (r : ℝ), ∀ x,
    x ∈ A ↔ x ∈ U ∧ x ∈ Metric.closedBall a r

/-- At most `2m-1` distinct nonempty center clusters arise even when all
real radii and all centers in the ultrametric field extension are allowed. -/
theorem closedBall_clusters_card {K : Type*} [MetricSpace K] [IsUltrametricDist K]
    (U : Finset K) (hU : U.Nonempty) : (closedBallClusters U).card + 1 ≤ 2 * U.card := by
  classical
  apply laminar_family_card U _ hU
  · intro A hA
    exact (Finset.mem_filter.mp hA).2.1
  · intro A hA
    exact Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  · intro A hA B hB hover
    obtain ⟨a, r, ha⟩ := (Finset.mem_filter.mp hA).2.2
    obtain ⟨b, s, hb⟩ := (Finset.mem_filter.mp hB).2.2
    rcases IsUltrametricDist.closedBall_subset_trichotomy a b r s with hab | hba | hd
    · exact Or.inl fun x hx =>
        let ⟨hU, hball⟩ := (ha x).mp hx
        (hb x).mpr ⟨hU, hab hball⟩
    · exact Or.inr fun x hx =>
        let ⟨hU, hball⟩ := (hb x).mp hx
        (ha x).mpr ⟨hU, hba hball⟩
    · obtain ⟨x, hxA, hxB⟩ := hover
      exact (Set.disjoint_left.mp hd ((ha x).mp hxA).2 ((hb x).mp hxB).2).elim

/-- Removing the singleton clusters leaves at most `m-1` branching clusters. -/
theorem branching_clusters_card {K : Type*} [MetricSpace K] [IsUltrametricDist K] [DecidableEq K]
    (U : Finset K) (hU : U.Nonempty) :
    ((closedBallClusters U) \ (U.image fun x => {x})).card + 1 ≤ U.card := by
  classical
  have hsingle : (U.image fun x => {x}) ⊆ closedBallClusters U := by
    intro A hA
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
    simp only [closedBallClusters, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨Finset.singleton_subset_iff.mpr hx, Finset.singleton_nonempty x, x, 0, ?_⟩
    intro y
    simp only [Metric.closedBall_zero, Set.mem_singleton_iff, Finset.mem_singleton]
    exact ⟨fun h => ⟨h ▸ hx, h⟩, And.right⟩
  have hcard := closedBall_clusters_card U hU
  have hc := Finset.card_sdiff_add_card_eq_card hsingle
  have hi : (U.image fun x => ({x} : Finset K)).card = U.card :=
    Finset.card_image_of_injective _ (fun _ _ h => Finset.singleton_inj.mp h)
  omega

end LocalFewnomial

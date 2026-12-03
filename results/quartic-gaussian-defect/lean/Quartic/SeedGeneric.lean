import Quartic.SeedWitness
import Quartic.SeedRay

/-! The quartic cone Jacobian in every dimension and at every component count. -/

namespace QuarticSeed.Generic

open QuarticMinor

abbrev RowIndex (n : ℕ) := Fin (Witness.rows n).length
abbrev ColumnIndex (n k : ℕ) := Fin (Witness.columns n k).length

def rowAt (n : ℕ) (i : RowIndex n) : Witness.Quartet n :=
  (Witness.rows n).get i

def columnAt (n k : ℕ) (j : ColumnIndex n k) : Parameter n k :=
  (Witness.columns n k).get j

private def suffix {m : ℕ} (i : Fin m) : List (Fin m) :=
  (List.finRange m).filter (i ≤ ·)

private theorem mem_suffix {m : ℕ} {i j : Fin m} : j ∈ suffix i ↔ i ≤ j := by
  simp [suffix]

theorem row_mem_iff {n : ℕ} (i j h l : Fin (n + 1)) :
    (i, j, h, l) ∈ Witness.rows n ↔ i ≤ j ∧ j ≤ h ∧ h ≤ l := by
  change (i, j, h, l) ∈ (List.finRange (n + 1)).flatMap (fun i =>
    (suffix i).flatMap fun j =>
      (suffix j).flatMap fun h =>
        (suffix h).map fun l => (i, j, h, l)) ↔ _
  simp only [List.mem_flatMap, List.mem_map, List.mem_finRange, true_and, mem_suffix,
    Prod.mk.injEq]
  aesop

private theorem mem_covariance_row {n : ℕ} {i : Fin n} {s : Slot n} :
    s ∈ (List.finRange n).filterMap (fun j =>
      if h : i ≤ j then some (.covariance ⟨(i, j), h⟩) else none) ↔
      ∃ (j : Fin n) (h : i ≤ j), s = .covariance ⟨(i, j), h⟩ := by
  constructor
  · intro hs
    obtain ⟨j, _, hj⟩ := List.mem_filterMap.mp hs
    split at hj
    · exact ⟨j, ‹i ≤ j›, (Option.some.inj hj).symm⟩
    · cases hj
  · rintro ⟨j, h, rfl⟩
    exact List.mem_filterMap.mpr ⟨j, List.mem_finRange j, by simp [h]⟩

theorem slot_mem {n : ℕ} (s : Slot n) : s ∈ Witness.slots n := by
  cases s with
  | weight => simp [Witness.slots]
  | mean i => simp [Witness.slots]
  | covariance ij =>
    obtain ⟨⟨i, j⟩, h⟩ := ij
    exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr
      (List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        mem_covariance_row.mpr ⟨j, h, rfl⟩⟩))))

theorem column_mem {n k : ℕ} (s : Parameter n k) : s ∈ Witness.columns n k := by
  obtain ⟨c, s⟩ := s
  exact List.mem_flatMap.mpr ⟨c, List.mem_finRange c, List.mem_map.mpr ⟨s, slot_mem s, rfl⟩⟩

/-- Disjoint blocks are indexed by a coordinate recoverable from each element. -/
private theorem nodup_blocks {α β : Type*} {l : List α} {f : α → List β}
    (hl : l.Nodup) (hf : ∀ a, (f a).Nodup) (key : β → α)
    (hkey : ∀ {a b}, b ∈ f a → key b = a) :
    (l.flatMap f).Nodup :=
  List.nodup_flatMap.mpr ⟨fun a _ => hf a, hl.imp fun h _ hb hb' =>
    h ((hkey hb).symm.trans (hkey hb'))⟩

theorem rows_nodup (n : ℕ) : (Witness.rows n).Nodup := by
  change ((List.finRange (n + 1)).flatMap fun i =>
    (suffix i).flatMap fun j =>
      (suffix j).flatMap fun h =>
        (suffix h).map fun l => (i, j, h, l)).Nodup
  have suffix_nodup (i : Fin (n + 1)) : (suffix i).Nodup :=
    (List.nodup_finRange (n + 1)).filter _
  refine nodup_blocks (List.nodup_finRange (n + 1)) ?_ Prod.fst ?_
  · intro i
    refine nodup_blocks (suffix_nodup i) ?_ (fun r => r.2.1) ?_
    · intro j
      refine nodup_blocks (suffix_nodup j) ?_ (fun r => r.2.2.1) ?_
      · intro h
        exact (suffix_nodup h).map fun _ _ e => congrArg (fun r => r.2.2.2) e
      · intro _ _ hu
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hu
        rfl
    · intro _ _ hu
      obtain ⟨_, _, hl⟩ := List.mem_flatMap.mp hu
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
      rfl
  · intro _ _ hu
    obtain ⟨_, _, hh⟩ := List.mem_flatMap.mp hu
    obtain ⟨_, _, hl⟩ := List.mem_flatMap.mp hh
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
    rfl

private def covarianceRow {n : ℕ} (i : Fin n) : List (Slot n) :=
  (List.finRange n).filterMap fun j =>
    if h : i ≤ j then some (.covariance ⟨(i, j), h⟩) else none

private theorem covarianceRow_nodup {n : ℕ} (i : Fin n) : (covarianceRow i).Nodup := by
  apply List.Nodup.filterMap _ (List.nodup_finRange n)
  intro j j' b hj hj'
  change b ∈ (if h : i ≤ j then some (.covariance ⟨(i, j), h⟩) else none) at hj
  change b ∈ (if h : i ≤ j' then some (.covariance ⟨(i, j'), h⟩) else none) at hj'
  split at hj <;> split at hj' <;> simp_all
  exact congrArg (fun ij => ij.val.2) (Slot.covariance.inj (hj.trans hj'.symm))

theorem slots_nodup (n : ℕ) : (Witness.slots n).Nodup := by
  change (.weight :: ((List.finRange n).map Slot.mean ++
    (List.finRange n).flatMap covarianceRow)).Nodup
  have hcov (i : Fin n) (s : Slot n) (hs : s ∈ covarianceRow i) :
      ∃ (j : Fin n) (h : i ≤ j), s = .covariance ⟨(i, j), h⟩ :=
    mem_covariance_row.mp hs
  have hseparate : ∀ s ∈ (List.finRange n).flatMap covarianceRow,
      ∃ ij, s = Slot.covariance ij := by
    intro s hs
    obtain ⟨i, _, hsi⟩ := List.mem_flatMap.mp hs
    obtain ⟨j, h, rfl⟩ := hcov i s hsi
    exact ⟨⟨(i, j), h⟩, rfl⟩
  rw [List.nodup_cons, List.nodup_append]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨_, _, h⟩ := List.mem_map.mp hs
      cases h
    · obtain ⟨_, h⟩ := hseparate _ hs
      cases h
  · exact (List.nodup_finRange n).map fun _ _ heq => Slot.mean.inj heq
  · classical
    apply List.nodup_flatMap.mpr
    refine ⟨fun i _ => covarianceRow_nodup i, (List.nodup_finRange n).imp ?_⟩
    intro i i' h s hs hs'
    obtain ⟨j, h₁, rfl⟩ := hcov i s hs
    obtain ⟨j', h₂, heq⟩ := hcov i' _ hs'
    exact h (congrArg (fun ij => ij.val.1) (Slot.covariance.inj heq))
  · intro s hs t ht h
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hs
    obtain ⟨_, rfl⟩ := hseparate _ ht
    cases h

theorem columns_nodup (n k : ℕ) : (Witness.columns n k).Nodup := by
  exact nodup_blocks (List.nodup_finRange k)
    (fun c => (slots_nodup n).map fun _ _ h => congrArg Prod.snd h)
    Prod.fst (fun h => by
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp h
      rfl)

noncomputable section

/-- Differentiate each ordinary homogeneous phase coefficient with respect to
each weight, mean or symmetric covariance coordinate. Pass to the fraction
field of the parameter ring to take generic rank. -/
def jacobian (n k : ℕ) :
    Matrix (RowIndex n) (ColumnIndex n k) (RationalFunctions (Parameter n k)) :=
  fun i j => toRationalFunctions (jacobianEntry (Witness.exponents (rowAt n i)) (columnAt n k j))

/-- Nullity of the unrestricted-weight quartic cone Jacobian. -/
def nullity (n k : ℕ) : ℕ := (Witness.columns n k).length - (jacobian n k).rank

theorem nullity_eq_finrank_ker (n k : ℕ) :
    nullity n k =
      Module.finrank (RationalFunctions (Parameter n k))
        (LinearMap.ker (jacobian n k).mulVecLin) := by
  have h := LinearMap.finrank_range_add_finrank_ker (jacobian n k).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  change (jacobian n k).rank + _ = _ at h
  unfold nullity
  omega

/-- The concrete witness and the generic Jacobian use the same polynomials,
with the length proofs transporting each finite index. -/
theorem seed_matrix_eq :
    (jacobian 8 11).submatrix (finCongr Witness.rows_length).symm
        (finCongr Witness.columns_length).symm =
      Witness.jacobian.map toRationalFunctions := by
  ext i j
  rfl

theorem seed_rank_eq :
    (jacobian 8 11).rank = (Witness.jacobian.map toRationalFunctions).rank := by
  rw [← seed_matrix_eq, Matrix.rank_submatrix]

theorem seed_nullity_le_one (h : Witness.RecordedDeterminant) :
    nullity 8 11 ≤ 1 := by
  simpa only [nullity, Witness.columns_length, seed_rank_eq] using
    Witness.corank_of_recorded_determinant h

/-- Apply the numerical ray induction to the actual generic cone Jacobian. -/
theorem first_ray (seed : Witness.RecordedDeterminant)
    (lift : ∀ n k, k * (n + 1) ≤ (n + 2).choose 3 →
      nullity (n + 1) (k + 1) ≤ nullity n k)
    (forced : ∀ n, 8 ≤ n → ((n + 3) - (n + 1)).choose 2 ≤ nullity n (n + 3))
    (n : ℕ) (hn : 8 ≤ n) : nullity n (n + 3) = 1 :=
  first_ray_of_lift nullity (seed_nullity_le_one seed) lift forced n hn

end

end QuarticSeed.Generic

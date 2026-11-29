import TauExt.StatementC

namespace TauNewton

abbrev PointC := ℤ × ℤ

abbrev LaurentC (K : Type*) [Field K] := AddMonoidAlgebra K PointC

/-- The lattice coordinates based at `a`. -/
def gridC (u v a z : PointC) : PointC := a + z.1 • u + z.2 • v

theorem gridC_injective {u v : PointC} (h : u.1 * v.2 - u.2 * v.1 ≠ 0)
    (a : PointC) : Function.Injective (gridC u v a) := by
  intro z t he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  simp only [gridC, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at hx hy
  simp only [zsmul_eq_mul] at hx hy
  apply Prod.ext
  · have hz : (z.1 - t.1) * (u.1 * v.2 - u.2 * v.1) = 0 := by
      linear_combination v.2 * hx - v.1 * hy
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right h)
  · have hz : (z.2 - t.2) * (u.1 * v.2 - u.2 * v.1) = 0 := by
      linear_combination u.1 * hy - u.2 * hx
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right h)

theorem wt_gridC (w u v a z : PointC) :
    wt w (gridC u v a z) = wt w a + wt (wt w u, wt w v) z := by
  simp only [wt, gridC, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd]
  simp only [zsmul_eq_mul, Int.cast_id]
  ring

/-- Change the sign of a coordinate when selecting a quadrant. -/
def signedC (neg : Bool) (x : ℤ) : ℤ := if neg then -x else x

def ExposedInC (S : Finset PointC) (σ : Bool × Bool) (p : PointC) : Prop :=
  p ∈ S ∧ ∃ w : PointC, 0 < signedC σ.1 w.1 ∧ 0 < signedC σ.2 w.2 ∧
    ∀ q ∈ S, q ≠ p → wt w p < wt w q

/-- Coefficients of one product in its lattice chart. -/
structure GridFormC {K : Type*} [Field K] (u v : PointC) (P : LaurentC K) where
  base : PointC
  g : ℤ → K
  h : ℤ → K
  coeff_grid : ∀ z, P.coeff (gridC u v base z) = g z.1 * h z.2
  coeff_off : ∀ p, (∀ z, gridC u v base z ≠ p) → P.coeff p = 0

/-- Coset pieces of the support in local lattice coordinates. -/
structure CosetPiecesC {K : Type*} [Field K] (u v : PointC) (F : LaurentC K) (k : ℕ) where
  count : ℕ
  size : Fin count → ℕ
  base : Fin count → PointC
  piece : Fin count → Finset PointC
  g : (i : Fin count) → Fin (size i) → ℤ → K
  h : (i : Fin count) → Fin (size i) → ℤ → K
  support_eq : ∀ i z, z ∈ piece i ↔ ∑ j : Fin (size i), g i j z.1 * h i j z.2 ≠ 0
  image_subset : ∀ i, (piece i).image (gridC u v (base i)) ⊆ F.coeff.support
  cover : F.coeff.support ⊆ Finset.univ.biUnion
    (fun i => (piece i).image (gridC u v (base i)))
  total : ∑ i, size i = k

structure InputsC (K : Type*) [Field K] : Prop where
  exposure : ∀ S p, IsVertex S p → ∃ σ, ExposedInC S σ p
  quadrant : ∀ (S T : Finset PointC) (σ : Bool × Bool),
    (∀ p ∈ T, ExposedInC S σ p) →
    Set.InjOn (fun p => signedC σ.1 p.1) (↑T : Set PointC) ∧
    ∀ p ∈ T, ∀ q ∈ T, signedC σ.1 p.1 < signedC σ.1 q.1 → (p.1, q.2) ∉ S
  triangular : ∀ (T : Finset PointC) (key : PointC → ℤ) (k : ℕ)
    (g h : Fin k → ℤ → K), Set.InjOn key (↑T : Set PointC) →
    (∀ p ∈ T, ∑ j, g j p.1 * h j p.2 ≠ 0) →
    (∀ p ∈ T, ∀ q ∈ T, key p < key q → ∑ j, g j p.1 * h j q.2 = 0) →
    T.card ≤ k
  products : ∀ (u v : PointC), u.1 * v.2 - u.2 * v.1 ≠ 0 →
    ∀ (m : ℕ) (f : Fin m → LaurentC K),
      (∀ j, IsParallelTo (f j) u ∨ IsParallelTo (f j) v) →
      Nonempty (GridFormC u v (∏ j, f j))
  cosets : ∀ (u v : PointC), u.1 * v.2 - u.2 * v.1 ≠ 0 →
    ∀ (k : ℕ) (P : Fin k → LaurentC K), (∀ i, GridFormC u v (P i)) →
      Nonempty (CosetPiecesC u v (∑ i, P i) k)

variable {K : Type*} [Field K]

open Classical in
theorem vertices_of_separableC (inputs : InputsC K) (S : Finset PointC)
    (k : ℕ) (g h : Fin k → ℤ → K)
    (hs : ∀ z, z ∈ S ↔ ∑ j, g j z.1 * h j z.2 ≠ 0) :
    (S.filter (IsVertex S)).card ≤ 4 * k := by
  classical
  let T (σ : Bool × Bool) := S.filter (ExposedInC S σ)
  have hT (σ : Bool × Bool) : (T σ).card ≤ k := by
    have hmem : ∀ p ∈ T σ, ExposedInC S σ p := fun p hp => (Finset.mem_filter.mp hp).2
    obtain ⟨hinj, hcross⟩ := inputs.quadrant S (T σ) σ hmem
    apply inputs.triangular (T σ) (fun p => signedC σ.1 p.1) k g h hinj
    · exact fun p hp => (hs p).mp (hmem p hp).1
    · intro p hp q hq hlt
      by_contra hn
      exact hcross p hp q hq hlt ((hs (p.1, q.2)).mpr hn)
  calc
    (S.filter (IsVertex S)).card ≤ (Finset.univ.biUnion T).card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨σ, hσ⟩ := inputs.exposure S p (Finset.mem_filter.mp hp).2
      exact Finset.mem_biUnion.mpr ⟨σ, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hσ.1, hσ⟩⟩
    _ ≤ ∑ σ, (T σ).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Bool × Bool, k := Finset.sum_le_sum fun σ _ => hT σ
    _ = 4 * k := by simp [Fintype.card_prod]

theorem InputsC.main_of_inputs (inputs : InputsC K) : ClaimC (K := K) := by
  classical
  intro u v huv k m f hf
  let P (i : Fin k) := ∏ j, f i j
  let F := ∑ i, P i
  let forms (i : Fin k) : GridFormC u v (P i) :=
    Classical.choice (inputs.products u v huv (m i) (f i) (hf i))
  obtain ⟨D⟩ := inputs.cosets u v huv k P forms
  let localVertices (i : Fin D.count) := (D.piece i).filter (IsVertex (D.piece i))
  let globalVertices (i : Fin D.count) := (localVertices i).image (gridC u v (D.base i))
  change numVertices F ≤ _
  unfold numVertices
  calc
    _ ≤ (Finset.univ.biUnion globalVertices).card := by
      apply Finset.card_le_card
      intro p hp
      obtain ⟨hs, _, w, hw⟩ := Finset.mem_filter.mp hp
      obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp (D.cover hs)
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
      refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨z, ?_, rfl⟩⟩
      refine Finset.mem_filter.mpr ⟨hz, hz, (wt w u, wt w v), ?_⟩
      intro t ht hne
      have ht' := D.image_subset i (Finset.mem_image.mpr ⟨t, ht, rfl⟩)
      have hlt := hw _ ht' (fun he => hne (gridC_injective huv _ he))
      simpa only [wt_gridC, add_lt_add_iff_left] using hlt
    _ ≤ ∑ i, (globalVertices i).card := Finset.card_biUnion_le
    _ ≤ ∑ i, (localVertices i).card :=
      Finset.sum_le_sum fun _ _ => Finset.card_image_le
    _ ≤ ∑ i, 4 * D.size i := Finset.sum_le_sum fun i _ =>
      vertices_of_separableC inputs _ _ _ _ (D.support_eq i)
    _ = 4 * k := by
      rw [← Finset.mul_sum, D.total]

end TauNewton

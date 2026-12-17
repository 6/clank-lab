import Frame
import Nets

open scoped Classical

namespace LineCase

noncomputable section

universe u
variable {X : Type u} [MetricSpace X] {F : Finset X} {P : ℕ} {K : ℝ} {f : X → ℝ}

theorem scaffold (hF : 1 < F.card) (e : ℝ) (he : 0 < e) (he' : e ≤ 1/16)
    (hk : 4 ≤ K) (U' : ℝ → X → X → Prop)
    (nest : ∀ r : ℝ, 0 < r → ∀ c z : X, dist c z ≤ r → ∀ x, U' (r/2) c x → U' r z x)
    (cent : ∀ r : ℝ, 0 < r → ∀ c x : X, dist x c < 4*r → U' r c x)
    (bdry : ∀ r : ℝ, 0 < r → ∀ c x y : X, dist x y < 2*r → U' r c x → ¬ U' r c y → 4*r ≤ dist (f x) (f c))
    (rad : ∀ r : ℝ, 0 < r → ∀ c x : X, U' r c x → dist x c ≤ K*r)
    (pack : ∀ r : ℝ, 0 < r → (∃ a b : X, r ≤ dist a b) → ∀ x : X, ∀ S : Finset X,
       (∀ c ∈ S, dist x c ≤ (2*K+2)*r) →
       (∀ c ∈ S, ∀ z ∈ S, c ≠ z → e*r ≤ dist c z) → S.card ≤ P) :
    ∃ D : Frame X f F P K, (∀ i, D.U i = U' (D.s i)) ∧ (∀ i, D.S i ⊆ F) ∧
      (∀ i < D.N, ∀ x ∈ F, ∃ c ∈ D.S i, dist x c < e*D.s i) ∧
      (∀ i, ∃ a b : X, D.s i ≤ dist a b) := by
  obtain ⟨s, N, hspos, hsucc, ⟨a, ha, b, hb, hab⟩, hcut, _, hdiam, hsadd, hsanti⟩ :=
    scales F hF
  have hfar (i : ℕ) : ∃ a b : X, s i ≤ dist a b :=
    ⟨a, b, (hsanti (Nat.zero_le i)).trans hab⟩
  have hnets (i : ℕ) := net F (mul_pos he (hspos i))
  choose T hTF hTsep hTcover using hnets
  let S (i : ℕ) : Finset X := if i < N then T i else ∅
  have hends (i : ℕ) (hi : N ≤ i) : S i = ∅ := by
    simp [S, not_lt.mpr hi]
  have hSF (i : ℕ) : S i ⊆ F := by
    by_cases hi : i < N
    · simpa [S, hi] using hTF i
    · simp [S, hi]
  have hsep (i : ℕ) : ∀ c ∈ S i, ∀ z ∈ S i, c ≠ z → e*s i ≤ dist c z := by
    by_cases hi : i < N
    · simpa [S, hi] using hTsep i
    · simp [S, hi]
  have hcover (i : ℕ) (hi : i < N) : ∀ x ∈ F, ∃ c ∈ S i, dist x c < e*s i := by
    simpa [S, hi] using hTcover i
  have hactive (i : ℕ) (x : X) (hx : x ∈ S (i+1)) : i < N := by
    by_contra! h
    have hempty := hends (i+1) (by omega)
    rw [hempty] at hx
    exact Finset.notMem_empty x hx
  have hnearest (i : ℕ) (x : X) (hx : x ∈ S (i+1)) :
      ∃ c ∈ S i, ∀ z ∈ S i, dist x c ≤ dist x z := by
    obtain ⟨z, hz, _⟩ := hcover i (hactive i x hx) x (hSF _ hx)
    exact Finset.exists_min_image (S i) (fun c => dist x c) ⟨z, hz⟩
  let par (i : ℕ) (x : X) : X :=
    if h : x ∈ S (i+1) then Classical.choose (hnearest i x h) else x
  have hpar (i : ℕ) (x : X) (hx : x ∈ S (i+1)) :
      par i x ∈ S i ∧ ∀ z ∈ S i, dist x (par i x) ≤ dist x z := by
    simpa only [par, dite_eq_left hx] using Classical.choose_spec (hnearest i x hx)
  have hshift (i : ℕ) (x : X) (hx : x ∈ S (i+1)) : dist x (par i x) ≤ s i := by
    obtain ⟨z, hz, hdist⟩ := hcover i (hactive i x hx) x (hSF _ hx)
    have hle : e*s i ≤ s i := by
      calc
        e*s i ≤ 1*s i := mul_le_mul_of_nonneg_right (by linarith) (hspos i).le
        _ = s i := one_mul _
    exact ((hpar i x hx).2 z hz).trans (hdist.le.trans hle)
  let D : Frame X f F P K :=
    { N := N
      s := s
      pos := hspos
      anti := hsanti
      scale := hsadd
      cut := hcut
      S := S
      ends := hends
      par := par
      parent := fun i x hx => (hpar i x hx).1
      shift := hshift
      U := fun i => U' (s i)
      nested := by
        intro i c hc x hx
        apply nest (s i) (hspos i) c (par i c) (hshift i c hc) x
        rwa [← hsucc]
      central := fun i c _ x => cent (s i) (hspos i) c x
      boundary := fun i c _ x y => bdry (s i) (hspos i) c x y
      rad := fun i c _ x => rad (s i) (hspos i) c x
      top := by
        intro x hx c hc
        calc
          dist x c ≤ s 0 := hdiam x hx c (hSF 0 hc)
          _ = 1*s 0 := (one_mul _).symm
          _ ≤ K*s 0 := mul_le_mul_of_nonneg_right (by linarith) (hspos 0).le
      packing := by
        intro x _ i
        apply pack (s i) (hspos i) (hfar i) x
        · intro c hc
          exact (Finset.mem_filter.mp hc).2
        · intro c hc z hz hcz
          exact hsep i c (Finset.mem_filter.mp hc).1 z (Finset.mem_filter.mp hz).1 hcz }
  exact ⟨D, fun _ => rfl, hSF, hcover, hfar⟩

end

end LineCase

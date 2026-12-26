import Hurwitz.Realize

/-! Transport of lifts along straight segments. -/

open Metric Set Filter Complex Topology

set_option linter.unusedSectionVars false

namespace CaseFree

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
variable (S : Inv V)

namespace Inv

/-- A compact convex subset of the regular set has a convex open neighbourhood in it. -/
lemma exists_convex_nhd {K : Set (Fin S.n → ℂ)} (hK : IsCompact K) (hc : Convex ℝ K)
    (hr : ∀ p ∈ K, S.Reg p) :
    ∃ C, IsOpen C ∧ Convex ℝ C ∧ K ⊆ C ∧ ∀ p ∈ C, S.Reg p := by
  obtain ⟨δ, hδ, h⟩ := hK.exists_thickening_subset_open S.isOpen_reg hr
  exact ⟨thickening δ K, isOpen_thickening, hc.thickening δ, self_subset_thickening hδ K,
    fun p hp => h hp⟩

/-- Lifts of the identity over a compact convex set. -/
lemma exists_lift {K : Set (Fin S.n → ℂ)} (hK : IsCompact K) (hc : Convex ℝ K)
    (hr : ∀ p ∈ K, S.Reg p) {x : V} (hx : S.f x ∈ K) :
    ∃ L : (Fin S.n → ℂ) → V, ContinuousOn L K ∧ L (S.f x) = x ∧ ∀ p ∈ K, S.f (L p) = p := by
  obtain ⟨C, ho, hCc, hKC, hCr⟩ := S.exists_convex_nhd hK hc hr
  obtain ⟨L, h1, h2, h3⟩ := S.lift_exists ho hCc (φ := id) continuousOn_id hCr (hKC hx) rfl
  exact ⟨L, h1.mono hKC, h2, fun p hp => h3 p (hKC hp)⟩

lemma isCompact_seg (p q : Fin S.n → ℂ) : IsCompact (segment ℝ p q) := by
  rw [← convexHull_pair]; exact (Set.toFinite _).isCompact_convexHull ℝ

open Classical in
/-- Transport of `x` along the segment from `f x` to `q`. -/
noncomputable def tr (x : V) (q : Fin S.n → ℂ) : V :=
  if h : ∀ p ∈ segment ℝ (S.f x) q, S.Reg p then
    (S.exists_lift (S.isCompact_seg _ _) (convex_segment _ _) h
      (left_mem_segment ℝ (S.f x) q)).choose q
  else x

/-- A lift over a convex set computes the transport. -/
lemma tr_lift {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {C : Set A} (hc : Convex ℝ C)
    {φ : A → Fin S.n → ℂ} (hφ : ∀ u v : A, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → s + t = 1 →
      φ (s • u + t • v) = s • φ u + t • φ v) (hφc : ContinuousOn φ C)
    (hr : ∀ a ∈ C, S.Reg (φ a)) {e : A → V} (he : ContinuousOn e C)
    (hf : ∀ a ∈ C, S.f (e a) = φ a) {u v : A} (hu : u ∈ C) (hv : v ∈ C) :
    S.tr (e u) (φ v) = e v := by
  have himg : ∀ p ∈ segment ℝ (S.f (e u)) (φ v), S.Reg p := by
    rw [hf u hu]
    rintro p ⟨s, t, hs, ht, hst, rfl⟩
    rw [← hφ u v s t hs ht hst]
    exact hr _ (hc hu hv hs ht hst)
  rw [tr, dite_eq_left himg]
  set H := S.exists_lift (S.isCompact_seg _ _) (convex_segment _ _) himg
    (left_mem_segment ℝ (S.f (e u)) (φ v))
  obtain ⟨h1, h2, h3⟩ := H.choose_spec
  set L := H.choose
  have hsub : segment ℝ u v ⊆ C := hc.segment_subset hu hv
  have hmaps : ∀ a ∈ segment ℝ u v, φ a ∈ segment ℝ (S.f (e u)) (φ v) := by
    rintro a ⟨s, t, hs, ht, hst, rfl⟩
    rw [hφ u v s t hs ht hst, hf u hu]; exact ⟨s, t, hs, ht, hst, rfl⟩
  have key := S.lift_unique (convex_segment u v).isPreconnected (e := e) (e' := fun a => L (φ a))
    (he.mono hsub) (h1.comp (hφc.mono hsub) hmaps)
    (fun a ha => by rw [hf a (hsub ha)]; exact hr a (hsub ha))
    (fun a ha => by rw [hf a (hsub ha), h3 _ (hmaps a ha)]) (left_mem_segment ℝ u v)
    (by rw [← hf u hu, h2]) v (right_mem_segment ℝ u v)
  exact key.symm

/-- Lifts over a compact convex set in the target. -/
lemma tr_of_lift {K : Set (Fin S.n → ℂ)} (hc : Convex ℝ K)
    (hr : ∀ p ∈ K, S.Reg p) {L : (Fin S.n → ℂ) → V} (hL : ContinuousOn L K)
    (hf : ∀ p ∈ K, S.f (L p) = p) {p q : Fin S.n → ℂ} (hp : p ∈ K) (hq : q ∈ K) :
    S.tr (L p) q = L q :=
  S.tr_lift hc (φ := id) (fun _ _ _ _ _ _ _ => rfl) continuousOn_id hr hL hf hp hq

variable {S}

/-- All points of a convex hull are regular. -/
def Free (S : Inv V) (s : Set (Fin S.n → ℂ)) : Prop := ∀ p ∈ convexHull ℝ s, S.Reg p

lemma Free.mono {s t : Set (Fin S.n → ℂ)} (h : S.Free t) (hst : s ⊆ t) : S.Free s :=
  fun p hp => h p (convexHull_mono hst hp)

lemma tr_f {x : V} {q : Fin S.n → ℂ} (h : S.Free {S.f x, q}) : S.f (S.tr x q) = q := by
  obtain ⟨L, h1, h2, h3⟩ := S.exists_lift (x := x) (K := convexHull ℝ {S.f x, q})
    ((Set.toFinite _).isCompact_convexHull ℝ) (convex_convexHull ℝ _) h
    (subset_convexHull ℝ _ (by simp))
  have hq : q ∈ convexHull ℝ {S.f x, q} := subset_convexHull ℝ _ (by simp)
  have := S.tr_of_lift (convex_convexHull ℝ _) h h1 h3 (p := S.f x)
    (subset_convexHull ℝ _ (by simp)) hq
  rw [h2] at this
  rw [this, h3 q hq]

lemma tr_tr {x : V} {q r : Fin S.n → ℂ} (h : S.Free {S.f x, q, r}) :
    S.tr (S.tr x q) r = S.tr x r := by
  obtain ⟨L, h1, h2, h3⟩ := S.exists_lift (x := x) (K := convexHull ℝ {S.f x, q, r})
    ((Set.toFinite _).isCompact_convexHull ℝ) (convex_convexHull ℝ _) h
    (subset_convexHull ℝ _ (by simp))
  have hx : S.f x ∈ convexHull ℝ {S.f x, q, r} := subset_convexHull ℝ _ (by simp)
  have hq : q ∈ convexHull ℝ {S.f x, q, r} := subset_convexHull ℝ _ (by simp)
  have hr : r ∈ convexHull ℝ {S.f x, q, r} := subset_convexHull ℝ _ (by simp)
  have e1 := S.tr_of_lift (convex_convexHull ℝ _) h h1 h3 hx hq
  have e2 := S.tr_of_lift (convex_convexHull ℝ _) h h1 h3 hx hr
  have e3 := S.tr_of_lift (convex_convexHull ℝ _) h h1 h3 hq hr
  rw [h2] at e1 e2
  rw [e1, e2, e3]

lemma tr_smul {x : V} {q : Fin S.n → ℂ} (h : S.Free {S.f x, q}) {g : V ≃ₗᵢ[ℂ] V} (hg : g ∈ S.W) :
    S.tr (g x) q = g (S.tr x q) := by
  obtain ⟨L, h1, h2, h3⟩ := S.exists_lift (x := x) (K := convexHull ℝ {S.f x, q})
    ((Set.toFinite _).isCompact_convexHull ℝ) (convex_convexHull ℝ _) h
    (subset_convexHull ℝ _ (by simp))
  have hx : S.f x ∈ convexHull ℝ {S.f x, q} := subset_convexHull ℝ _ (by simp)
  have hq : q ∈ convexHull ℝ {S.f x, q} := subset_convexHull ℝ _ (by simp)
  have e1 := S.tr_of_lift (convex_convexHull ℝ _) h h1 h3 hx hq
  have e2 := S.tr_of_lift (convex_convexHull ℝ _) h (L := fun p => g (L p))
    (g.continuous.comp_continuousOn h1) (fun p hp => by rw [S.inv g hg, h3 p hp]) hx hq
  rw [h2] at e1 e2
  rw [e1, e2]

/-- The point `z` of the line through `a`. -/
def pt (S : Inv V) (a : Fin S.n → ℂ) (z : ℂ) : Fin S.n → ℂ := a + z • S.b

/-- The parameters `(a, z)` over which a family of lines is regular. -/
lemma pt_affine (u v : (Fin S.n → ℂ) × ℂ) (s t : ℝ) (_ : 0 ≤ s) (_ : 0 ≤ t) (_ : s + t = 1) :
    S.pt (s • u + t • v).1 (s • u + t • v).2 = s • S.pt u.1 u.2 + t • S.pt v.1 v.2 := by
  funext i
  simp [pt]; ring

lemma pt_cont : Continuous fun u : (Fin S.n → ℂ) × ℂ => S.pt u.1 u.2 := by
  unfold pt; fun_prop

lemma free_of_convex {C : Set ((Fin S.n → ℂ) × ℂ)} (hc : Convex ℝ C)
    (hr : ∀ u ∈ C, S.Reg (S.pt u.1 u.2)) {s : Set (Fin S.n → ℂ)}
    (hs : ∀ p ∈ s, ∃ u ∈ C, S.pt u.1 u.2 = p) : S.Free s := by
  have h1 : Convex ℝ ((fun u : (Fin S.n → ℂ) × ℂ => S.pt u.1 u.2) '' C) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ α β hα hβ hαβ
    exact ⟨α • u + β • v, hc hu hv hα hβ hαβ, pt_affine u v α β hα hβ hαβ⟩
  intro p hp
  obtain ⟨u, hu, rfl⟩ := convexHull_min (fun p hp => hs p hp) h1 hp
  exact hr u hu

end Inv

end CaseFree

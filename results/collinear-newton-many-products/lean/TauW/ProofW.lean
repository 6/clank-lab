import TauW.ChainW

/-! Induction on the number of directions and the coefficient extension for Claim W. -/

namespace TauNewton.W

open AddMonoidAlgebra

private def turn (d : Point) : Point := (-d.2, d.1)

private theorem turn_ne_zero {d : Point} (hd : d ≠ 0) : turn d ≠ 0 := by
  intro h
  exact hd (Prod.ext (congrArg Prod.snd h) (neg_eq_zero.mp (congrArg Prod.fst h)))

private theorem parallel_turn {d p : Point} (hp : wt d p = 0) : Parallel (turn d) p := by
  change -d.2 * p.2 = d.1 * p.1
  unfold wt at hp
  linarith

def directionBound : ℕ → ℕ → ℕ
  | 0, a => a
  | s + 1, a => max a (2 * chainBound (directionBound s) a 1)

private theorem list_support_le {R : Type*} [CommRing R] (l : List (Poly R))
    (h : ∀ g ∈ l, Monomial g) : l.sum.coeff.support.card ≤ l.length := by
  classical
  induction l with
  | nil => simp
  | cons g l ih =>
    obtain ⟨p, c, rfl⟩ := h g (List.mem_cons_self ..)
    have hsub : (single p c + l.sum).coeff.support ⊆ {p} ∪ l.sum.coeff.support := by
      intro x hx
      rw [coeff_add] at hx
      rcases Finset.mem_union.mp (Finsupp.support_add hx) with hx | hx
      · exact Finset.mem_union_left _ (Finsupp.support_single_subset hx)
      · exact Finset.mem_union_right _ hx
    simp only [List.sum_cons, List.length_cons]
    calc
      _ ≤ ({p} ∪ l.sum.coeff.support).card := Finset.card_le_card hsub
      _ ≤ ({p} : Finset Point).card + l.sum.coeff.support.card := Finset.card_union_le _ _
      _ ≤ l.length + 1 := by
        have hlen := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
        simp only [Finset.card_singleton]
        omega

private theorem Product.monomial {R : Type*} [CommRing R] {g : Poly R}
    (hg : Product ∅ g) : Monomial g := by
  induction hg with
  | one => exact ⟨0, 1, one_def⟩
  | cons hf _ ih =>
    have hf' : Monomial _ := hf.resolve_right (by simp)
    obtain ⟨p, c, rfl⟩ := hf'
    obtain ⟨q, e, rfl⟩ := ih
    exact ⟨p + q, c * e, single_mul_single _ _ _ _⟩

private theorem empty_bound {R : Type*} [CommRing R] {a : ℕ} {g : Poly R}
    (hg : SumOf ∅ a g) : (vertices g).card ≤ a := by
  obtain ⟨l, hl, h, rfl⟩ := hg
  have hsub : vertices l.sum ⊆ l.sum.coeff.support := fun _ hp => (mem_vertices.mp hp).1
  exact (Finset.card_le_card hsub).trans ((list_support_le l
    (fun f hf => (h f hf).monomial)).trans hl)

private theorem split_list {R : Type*} [CommRing R] (Q : Powers R) (D : Finset Point)
    (d : Point) (l : List (Poly R)) (hl : ∀ f ∈ l, Product D f) :
    ∃ L : List (Poly R × Poly R), L.length = l.length ∧ weighted L = l.sum ∧
      (∀ bg ∈ L, shift Q d bg.1 = bg.1) ∧
      (∀ bg ∈ L, Product (D.erase d) bg.2) := by
  induction l with
  | nil => exact ⟨[], rfl, rfl, by simp, by simp⟩
  | cons f l ih =>
    obtain ⟨b, g, hb, hg, hfg⟩ := (hl f (List.mem_cons_self ..)).split Q (d := d)
    obtain ⟨L, hlen, hsum, hfix, hprod⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    refine ⟨(b, g) :: L, by simp [hlen], ?_, ?_, ?_⟩
    · change b * g + weighted L = f + l.sum
      rw [hsum, hfg]
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hb
      · exact hfix x hx
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hg
      · exact hprod x hx

private theorem direction_step {R : Type*} [CommRing R] [IsDomain R]
    (Q : Powers R) {D : Finset Point} {d : Point} (hd : d ≠ 0)
    (B : ℕ → ℕ) (hB : ∀ n (g : Poly R), SumOf (D.erase d) n g → (vertices g).card ≤ B n)
    {a : ℕ} {f : Poly R} (hf : SumOf D a f) :
    (vertices f).card ≤ 2 * chainBound B a 1 := by
  classical
  obtain ⟨l, hl, hprod, rfl⟩ := hf
  obtain ⟨L, hlen, hsum, hfix, hprod'⟩ := split_list Q D d l hprod
  rw [← hsum]
  obtain ⟨E, hE, hcount⟩ := chain Q d (D.erase d) B hB a 1 L (hlen ▸ hl) hfix
    (fun bg hbg => (hprod' bg hbg).sumOf)
  let z := turn d
  let E' := insert z E
  have hE' : ∀ x ∈ E', x ≠ 0 := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact turn_ne_zero hd
    · exact hE x hx
  let U (v : Point) : Set Point := {w | Avoids E' w ∧ 0 < wt w v}
  have hcover : vertices (weighted L) ⊆
      exposed (U z) (weighted L) ∪ exposed (U (-z)) (weighted L) := by
    intro p hp
    obtain ⟨w, hw, he⟩ := expose_avoids hE' hp
    rcases lt_or_gt_of_ne (hw z (Finset.mem_insert_self _ _)) with hneg | hpos
    · exact Finset.mem_union_right _
        (mem_exposed.mpr ⟨w, ⟨hw, by rwa [wt_neg_point, neg_pos]⟩, he⟩)
    · exact Finset.mem_union_left _ (mem_exposed.mpr ⟨w, ⟨hw, hpos⟩, he⟩)
  have hco (v : Point) (hv : ∀ x, wt d x = 0 → Parallel v x) :
      (exposed (U v) (weighted L)).card ≤ chainBound B a 1 :=
    hcount (U v) v hv (fun _ hw => hw.1.mono (Finset.subset_insert _ _)) (fun _ hw => hw.2)
  calc
    _ ≤ (exposed (U z) (weighted L) ∪ exposed (U (-z)) (weighted L)).card :=
      Finset.card_le_card hcover
    _ ≤ (exposed (U z) (weighted L)).card + (exposed (U (-z)) (weighted L)).card :=
      Finset.card_union_le _ _
    _ ≤ _ := by
      rw [two_mul]
      exact Nat.add_le_add (hco z (fun _ h => parallel_turn h))
        (hco (-z) (fun _ h => parallel_neg_left.mpr (parallel_turn h)))

/-- Over every domain with an infinite-order shift, the same bound works. -/
theorem bound {R : Type*} [CommRing R] [IsDomain R] (Q : Powers R)
    {s a : ℕ} {D : Finset Point} (hD : D.card ≤ s) (hn : ∀ d ∈ D, d ≠ 0)
    {g : Poly R} (hg : SumOf D a g) : (vertices g).card ≤ directionBound s a := by
  classical
  induction s generalizing a D g with
  | zero =>
    have he : D = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hD)
    subst D
    exact empty_bound hg
  | succ s ih =>
    rcases D.eq_empty_or_nonempty with rfl | ⟨d, hd⟩
    · exact (empty_bound hg).trans (le_max_left _ _)
    have hD' : (D.erase d).card ≤ s := by
      have h := Finset.card_erase_add_one hd
      omega
    have hB : ∀ n (f : Poly R), SumOf (D.erase d) n f → (vertices f).card ≤ directionBound s n :=
      fun _ _ h => ih hD' (fun z hz => hn z (Finset.mem_of_mem_erase hz)) h
    exact (direction_step Q (hn d hd) _ hB hg).trans (le_max_right _ _)

private theorem SumOf.finset_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (D : Finset Point) (g : ι → Poly R) (hg : ∀ i ∈ s, Product D (g i)) :
    SumOf D s.card (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp, by simp⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, add_comm s.card]
    exact (hg i (Finset.mem_insert_self i s)).sumOf.add
      (ih fun j hj => hg j (Finset.mem_insert_of_mem hj))

private theorem level_turn {K : Type*} [Field K] {f : Laurent K} {d : Point}
    (hf : Along f d) : Level (turn d) f := by
  obtain ⟨a, h⟩ := hf
  refine ⟨wt (turn d) a, fun p hp => ?_⟩
  obtain ⟨n, rfl⟩ := h p hp
  have ho : wt d (turn d) = 0 := by simp only [wt, turn]; ring
  rw [wt_add_point, wt_comm_point _ (n • d), wt_smul_weight, ho, mul_zero, add_zero]

private noncomputable def laurentPowers (K : Type*) [Field K] : Powers (LaurentPolynomial K) where
  atInt := LaurentPolynomial.T
  zero := LaurentPolynomial.T_zero
  add := LaurentPolynomial.T_add
  injective := fun _ _ h => WithBot.coe_injective (by
    simpa only [LaurentPolynomial.degree_T] using congrArg LaurentPolynomial.degree h)

private theorem support_map {R S : Type*} [CommRing R] [CommRing S] (F : R →+* S)
    (hF : Function.Injective F) (g : Poly R) :
    (AddMonoidAlgebra.mapRingHom Point F g).coeff.support = g.coeff.support := by
  ext p
  simp only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mapRingHom]
  exact not_congr ⟨fun h => hF (h.trans (map_zero F).symm), fun h => (congrArg F h).trans (map_zero F)⟩

/-- Transfer a uniform direction bound to the degree-free statement over fields. -/
theorem claim_of_bound
    (hbound : ∀ {R : Type} [CommRing R] [IsDomain R], Powers R →
      ∀ {s a : ℕ} {D : Finset Point}, D.card ≤ s → (∀ d ∈ D, d ≠ 0) →
      ∀ {g : Poly R}, SumOf D a g → (vertices g).card ≤ directionBound s a) : ClaimW := by
  classical
  refine ⟨fun k m => directionBound (k * m) k, ?_⟩
  intro K _ k m f hf
  let F := AddMonoidAlgebra.mapRingHom Point (LaurentPolynomial.C (R := K))
  have hsupport (g : Poly K) : (F g).coeff.support = g.coeff.support :=
    support_map _ (RingHom.injective _) g
  choose d hd hline using fun i j => exists_along (f i j) (hf i j)
  let D := (Finset.univ : Finset (Fin k × Fin m)).image fun ij => turn (d ij.1 ij.2)
  have hD : D.card ≤ k * m := by
    simpa [D, Fintype.card_prod] using
      (Finset.card_image_le (s := (Finset.univ : Finset (Fin k × Fin m)))
        (f := fun ij => turn (d ij.1 ij.2)))
  have hn : ∀ u ∈ D, u ≠ 0 := by
    intro u hu
    obtain ⟨ij, _, rfl⟩ := Finset.mem_image.mp hu
    exact turn_ne_zero (hd ij.1 ij.2)
  have hprod (i : Fin k) : Product D (∏ j, F (f i j)) := by
    apply Product.prod
    intro j _
    have hlev : Level (turn (d i j)) (F (f i j)) := by
      simpa only [Level, hsupport] using level_turn (hline i j)
    exact Or.inr ⟨turn (d i j), Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩, hlev⟩
  have hs : SumOf D k (∑ i, ∏ j, F (f i j)) := by
    simpa only [Finset.card_univ, Fintype.card_fin] using
      (SumOf.finset_sum Finset.univ D _ fun i _ => hprod i)
  have hc := hbound (laurentPowers K) hD hn hs
  let g := ∑ i, ∏ j, f i j
  have hmap : F g = ∑ i, ∏ j, F (f i j) := by simp only [g, map_sum, map_prod]
  have hv : (vertices (F g)).card = numVertices g := by
    change (vertices (F g)).card = (g.coeff.support.filter (IsVertex g.coeff.support)).card
    congr 1
    ext p
    rw [mem_vertices, hsupport, Finset.mem_filter]
    exact ⟨fun hp => ⟨hp.1, hp⟩, And.right⟩
  rwa [← hmap, hv] at hc

end TauNewton.W

theorem TauNewton.claimW : TauNewton.ClaimW :=
  TauNewton.W.claim_of_bound TauNewton.W.bound

import Triangle

namespace TwoAnchors
open Finset
open scoped Classical

theorem bigCell {V W : Type} [DecidableEq W] (S : Finset V)
    (T : Finset W) (hnt : T.Nonempty) (f : V → W) (maps : ∀ x ∈ S, f x ∈ T) :
    ∃ w ∈ T, ∃ U ⊆ S, (∀ x ∈ U, f x = w) ∧ S.card ≤ U.card * T.card := by
  obtain ⟨w, hw, hm⟩ := exists_max_image T (fun v => (S.filter fun x => f x = v).card) hnt
  exact ⟨w, hw, S.filter fun x => f x = w, filter_subset _ _, fun _ h => (mem_filter.mp h).2,
    card_le_mul_card_image_of_maps_to maps _ hm⟩

variable {V : Type} {S : Finset V} {R : Ranks V} {t : ℕ}

abbrev Paint (V : Type) := V → V → Bool → Finset V
variable {K : Paint V} {a b c : V}

noncomputable def middle (R : Ranks V) (K : Paint V) (t : ℕ) (a b : V) (v : Bool) :=
  (K a b v).filter fun i => ∀ d, t ≤ ((K a b v).filter (R.charge a b d i)).card

def Good (R : Ranks V) (K : Paint V) (t : ℕ) (a b : V) :=
  ∃ v, t ≤ (middle R K t a b v).card

def Covered (S : Finset V) (K : Paint V) (t : ℕ) :=
  ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (S \ (K a b false ∪ K a b true)).card ≤ 3*t

def Thin (R : Ranks V) (K : Paint V) (t : ℕ) (a b : V) (i : V) (p : Bool × Bool) :=
  i ∈ K a b p.1 ∧ ((K a b p.1).filter (R.charge a b p.2 i)).card ≤ t

theorem absent (hcov : (S \ (K a b false ∪ K a b true)).card ≤ 3*t)
    (h : ¬Good R K t a b) :
    ∃ (B : Finset V) (p : V → Bool × Bool), B.card ≤ 5*t ∧
    ∀ i ∈ S, i ∉ B → Thin R K t a b i (p i) := by
  let A := S \ (K a b false ∪ K a b true)
  let B := A ∪ (middle R K t a b false ∪ middle R K t a b true)
  have size (v) : (middle R K t a b v).card ≤ t :=
    le_of_not_ge (fun hh => h ⟨v, hh⟩)
  have bound : B.card ≤ 5*t := by
    have hb := (card_union_le A _).trans (Nat.add_le_add hcov
      ((card_union_le _ _).trans (Nat.add_le_add (size false) (size true))))
    exact hb.trans (by omega)
  have point (i) : ∃ p, i ∈ S → i ∉ B → Thin R K t a b i p := by
    by_cases hh : i ∈ S ∧ i ∉ B
    · have ni := hh.2
      simp only [B, A, mem_union, mem_sdiff, hh.1, true_and, not_or] at ni
      have ni₁ : i ∈ K a b false ∨ i ∈ K a b true := by tauto
      have aux (v) (hv : i ∈ K a b v) (nm : i ∉ middle R K t a b v) :
          ∃ p, Thin R K t a b i p := by
        have hh' : ¬ ∀ d, t ≤ ((K a b v).filter (R.charge a b d i)).card :=
          fun all => nm (mem_filter.mpr ⟨hv, all⟩)
        obtain ⟨d, hd⟩ := not_forall.mp hh'
        exact ⟨(v,d), hv, le_of_not_ge hd⟩
      have ex := ni₁.elim (fun hf => aux false hf ni.2.1) (fun ht => aux true ht ni.2.2)
      obtain ⟨p, hp⟩ := ex
      exact ⟨p, fun _ _ => hp⟩
    · exact ⟨(false,false), fun h₁ h₂ => (hh ⟨h₁,h₂⟩).elim⟩
  choose p hp using point
  exact ⟨B,p,bound,hp⟩

theorem Thin.bound {W : Finset V} {p : Bool × Bool}
    (h : ∀ i ∈ W, Thin R K t a b i p) :
    ∀ i ∈ W, (W.filter (R.charge a b p.2 i)).card ≤ t := by
  have sub : W ⊆ K a b p.1 := fun i hi => (h i hi).1
  exact fun i hi => (card_le_card (filter_subset_filter _ sub)).trans (h i hi).2

/-- Among the three ordered pairs ab, ac, bc, one has t colored
    middles, each with t agreeing partners on both sides in that color. -/
theorem three_anchors (hcov : Covered S K t) (size : 2048*t ≤ S.card) (pos : 0 < t)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Good R K t a b ∨ Good R K t a c ∨ Good R K t b c := by
  by_contra! neg
  obtain ⟨B, f, sb, hf⟩ := absent (hcov a ha b hb ab) neg.1
  obtain ⟨C, g, sc, hg⟩ := absent (hcov a ha c hc ac) neg.2.1
  obtain ⟨D, l, sd, hl⟩ := absent (hcov b hb c hc bc) neg.2.2
  let Z := S \ (B ∪ C ∪ D)
  have cnt := (card_le_card_sdiff_add_card (s := S) (t := B ∪ C ∪ D)).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add sb sc)) sd)) _)
  change S.card ≤ Z.card + _ at cnt
  let key := fun i => (R.parity a b c i, f i, g i, l i)
  obtain ⟨⟨_,u,v,w⟩, _, W, sub, he, large⟩ :=
    bigCell Z univ univ_nonempty key (fun _ _ => mem_univ _)
  simp only [card_univ, Fintype.card_prod, Fintype.card_bool] at large
  simp only [key, Prod.mk.injEq] at he
  have thin (i) (hi : i ∈ W) :
      Thin R K t a b i u ∧ Thin R K t a c i v ∧ Thin R K t b c i w := by
    obtain ⟨hi', hn⟩ := mem_sdiff.mp (sub hi)
    simp only [mem_union, not_or] at hn
    obtain ⟨_, h₁, h₂, h₃⟩ := he i hi
    rw [← h₁, ← h₂, ← h₃]
    exact ⟨hf _ hi' hn.1.1, hg _ hi' hn.1.2, hl _ hi' hn.2⟩
  have cover (i) (hi : i ∈ W) (j) (hj : j ∈ W) (hne : i ≠ j) :
      (R.charge a b u.2 i j ∨ R.charge a b u.2 j i) ∨
      (R.charge a c v.2 i j ∨ R.charge a c v.2 j i) ∨
      (R.charge b c w.2 i j ∨ R.charge b c w.2 j i) :=
    (R.triangle a b c i j ((he i hi).1.trans (he j hj).1.symm)).imp
      (R.charged u.2 hne) (Or.imp (R.charged v.2 hne) (R.charged w.2 hne))
  have small := low_degree _ _ _ cover (Thin.bound fun i hi => (thin i hi).1)
    (Thin.bound fun i hi => (thin i hi).2.1) (Thin.bound fun i hi => (thin i hi).2.2)
  omega

theorem outside {B : Finset V} (h : B.card < S.card) : ∃ x ∈ S, x ∉ B := by
  by_contra! hn
  exact h.not_ge (card_le_card (show S ⊆ B from fun x hx => hn x hx))

noncomputable def goodRows (S : Finset V) (R : Ranks V) (K : Paint V) (t : ℕ) (a : V) :=
  S.filter fun x => a ≠ x ∧ Good R K t a x

theorem center (R : Ranks V) (hcov : Covered S K t)
    (size : 2048*t ≤ S.card) (pos : 0 < t) :
    ∃ a ∈ S, S.card ≤ 4*(goodRows S R K t a).card := by
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
  by_contra! hn
  have sa := hn a ha
  have pick (x) : (insert x (goodRows S R K t x)).card ≤
      (goodRows S R K t x).card + 1 := card_insert_le _ _
  obtain ⟨b, hb, nb⟩ := outside (S := S) ((pick a).trans_lt (by omega))
  have sb := hn b hb
  have su := (card_union_le _ _).trans (Nat.add_le_add (pick a) (pick b))
  obtain ⟨c, hc, nc⟩ := outside (su.trans_lt (show _ < S.card by omega))
  simp only [mem_union, mem_insert, not_or] at nb nc
  have ab := Ne.symm nb.1
  have ac := Ne.symm nc.1.1
  have bc := Ne.symm nc.2.1
  rcases three_anchors (R := R) hcov size pos ha hb hc ab ac bc with h | h | h
  · exact nb.2 (mem_filter.mpr ⟨hb, ab, h⟩)
  · exact nc.1.2 (mem_filter.mpr ⟨hc, ac, h⟩)
  · exact nc.2.2 (mem_filter.mpr ⟨hc, bc, h⟩)

def MidEdge (R : Ranks V) (K : Paint V) (t : ℕ) (o : V) (v : Bool) (x b : V) :=
  b ∈ middle R K t o x v

theorem focus (R : Ranks V) (hcov : Covered S K t)
    (sub : ∀ o ∈ S, ∀ x ∈ S, o ≠ x → ∀ v, K o x v ⊆ S)
    (size : 2048*t ≤ S.card) (pos : 0 < t) :
    ∃ o ∈ S, ∃ b ∈ S, ∃ (v : Bool) (X : Finset V), X ⊆ S ∧ t ≤ 8*X.card ∧
      ∀ x ∈ X, o ≠ x ∧ b ∈ middle R K t o x v := by
  obtain ⟨o, ho, cnt⟩ := center R hcov size pos
  let G := goodRows S R K t o
  have hg (x) (hx : x ∈ G) : x ∈ S ∧ o ≠ x ∧ Good R K t o x := mem_filter.mp hx
  have ex (x) : ∃ v, x ∈ G → t ≤ (middle R K t o x v).card := by
    by_cases h : x ∈ G
    · obtain ⟨v,hv⟩ := (hg x h).2.2
      exact ⟨v, fun _ => hv⟩
    · exact ⟨false, fun hh => (h hh).elim⟩
  choose f hf using ex
  obtain ⟨v, _, Y, hy, he, sy⟩ := bigCell G univ univ_nonempty f (fun _ _ => mem_univ _)
  rw [card_univ, Fintype.card_bool] at sy
  have count : S.card ≤ 8*Y.card := by change S.card ≤ 4*G.card at cnt; omega
  let E := MidEdge R K t o v
  have many (x) (hx : x ∈ Y) : t ≤ (S.filter (E x)).card := by
    have hm := hf x (hy hx)
    rw [he x hx] at hm
    apply hm.trans
    apply card_le_card
    intro b hb
    have h := hg x (hy hx)
    exact mem_filter.mpr ⟨sub o ho x h.1 h.2.1 v (mem_filter.mp hb).1, hb⟩
  have avg : ∑ _b ∈ S, t ≤ ∑ b ∈ S, 8*(neighbors Y E b).card := by
    calc
      _ = S.card*t := sum_const_nat (fun _ _ => rfl)
      _ ≤ 8*Y.card*t := Nat.mul_le_mul_right _ count
      _ = 8*∑ _x ∈ Y, t := by rw [sum_const_nat (f := fun _ => t) (m := t)
        (fun _ _ => rfl), Nat.mul_assoc]
      _ ≤ 8*∑ x ∈ Y, (S.filter (E x)).card := Nat.mul_le_mul_left _ (sum_le_sum many)
      _ = _ := by
        rw [← mul_sum]
        congr 1
        exact incidence Y S E
  obtain ⟨b, hb, h⟩ := exists_le_of_sum_le ⟨o, ho⟩ avg
  refine ⟨o, ho, b, hb, v, neighbors Y E b, ?_, h, ?_⟩
  · exact (filter_subset _ _).trans (hy.trans (filter_subset _ _))
  intro x hx
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hx
  exact ⟨(hg x (hy h₁)).2.1, h₂⟩

#print axioms three_anchors
#print axioms focus
end TwoAnchors

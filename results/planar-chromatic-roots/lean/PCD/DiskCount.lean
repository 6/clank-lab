import PCD.Double
import PCD.DoubleSum

/-!
# A disk with the sign conditions gives a negative planar graph
-/

namespace PCD

open Finset

variable {V : Type} {G : SimpleGraph V} {l x r X : V}

/-- The number of colourings of `G` with given colours of the rim. -/
def RimCount (G : SimpleGraph V) (l x r X : V) (U B D : Polynomial ℝ) : Prop :=
  ∀ (n : ℕ) (L a R b : Fin n), L ≠ a → a ≠ R → R ≠ b → b ≠ L →
    (Nat.card {c : G.Coloring (Fin n) // c l = L ∧ c x = a ∧ c r = R ∧ c X = b} : ℝ) =
      D.eval (n : ℝ) + (if a = b then U.eval (n : ℝ) else 0) +
        (if L = R then B.eval (n : ℝ) - D.eval (n : ℝ) else 0)

/-- The colourings with given colours of the rim, as functions. -/
abbrev Rim (G : SimpleGraph V) (l x r X : V) {n : ℕ} (L a R b : Fin n) :=
  {c : V → Fin n // Proper G c ∧ c l = L ∧ c x = a ∧ c r = R ∧ c X = b}

lemma rim_card {U B D : Polynomial ℝ} (hc : RimCount G l x r X U B D)
    (hs : G.Adj l x ∧ G.Adj x r ∧ G.Adj r X ∧ G.Adj X l) {n : ℕ} (L a R b : Fin n) :
    (Nat.card (Rim G l x r X L a R b) : ℝ) =
      ext4 (D.eval (n : ℝ)) (U.eval (n : ℝ)) (B.eval (n : ℝ)) L a R b := by
  unfold ext4
  split_ifs with h h1 h2 h2 <;> first
  | (have e : Rim G l x r X L a R b ≃
        {c : G.Coloring (Fin n) // c l = L ∧ c x = a ∧ c r = R ∧ c X = b} :=
      { toFun := fun c => ⟨SimpleGraph.Coloring.mk c.1 fun {a b} h => c.2.1 a b h, c.2.2⟩
        invFun := fun c => ⟨c.1, fun _ _ h => c.1.valid h, c.2⟩
        left_inv := fun c => rfl
        right_inv := fun c => rfl }
     rw [Nat.card_congr e, hc n L a R b h.1 h.2.1 h.2.2.1 h.2.2.2]
     simp only [*, ite_true, ite_false])
  | (have : IsEmpty (Rim G l x r X L a R b) := by
       refine ⟨fun c => h ?_⟩
       obtain ⟨c, hp, rfl, rfl, rfl, rfl⟩ := c
       exact ⟨hp _ _ hs.1, hp _ _ hs.2.1, hp _ _ hs.2.2.1, hp _ _ hs.2.2.2⟩
     rw [Nat.card_of_isEmpty, Nat.cast_zero])

/-- Proper colourings of the double are pairs of colourings of the copies. -/
lemma double_proper (hne : l ≠ x ∧ l ≠ r ∧ l ≠ X ∧ x ≠ r ∧ x ≠ X ∧ r ≠ X) {n : ℕ}
    (c : V ⊕ New l x r → Fin n) :
    Proper (Double G l x r X) c ↔ Proper G (c ∘ Sum.inl) ∧ Proper G (c ∘ i2 l x r X) ∧
      c (Sum.inl x) ≠ c (i2 l x r X X) := by
  constructor
  · intro h
    refine ⟨fun a b hab => h _ _ ⟨fun e => hab.ne (Sum.inl_injective e), Or.inl (Or.inl
      ⟨a, b, hab, rfl, rfl⟩)⟩, fun a b hab => h _ _ ⟨fun e => hab.ne (i2_inj hne e),
      Or.inl (Or.inr (Or.inl ⟨a, b, hab, rfl, rfl⟩))⟩, h _ _ ⟨?_, Or.inl (Or.inr (Or.inr
      ⟨rfl, rfl⟩))⟩⟩
    rw [i2_X hne]; simp
  · rintro ⟨h1, h2, h3⟩ a b ⟨-, h⟩
    have key : ∀ a b, ((∃ u v, G.Adj u v ∧ a = Sum.inl u ∧ b = Sum.inl v) ∨
      (∃ u v, G.Adj u v ∧ a = i2 l x r X u ∧ b = i2 l x r X v) ∨
      (a = Sum.inl x ∧ b = i2 l x r X X)) → c a ≠ c b := by
      rintro a b (⟨u, v, huv, rfl, rfl⟩ | ⟨u, v, huv, rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact h1 u v huv
      · exact h2 u v huv
      · exact h3
    rcases h with h | h
    · exact key a b h
    · exact (key b a h).symm

/-- The colours of the five special vertices. -/
def five (l x r X : V) {n : ℕ} (c : V ⊕ New l x r → Fin n) (d : Fin n) :
    Fin n × Fin n × Fin n × Fin n × Fin n :=
  (c (Sum.inl l), c (Sum.inl r), c (Sum.inl x), c (Sum.inl X), d)

noncomputable def splitEquiv (hne : l ≠ x ∧ l ≠ r ∧ l ≠ X ∧ x ≠ r ∧ x ≠ X ∧ r ≠ X) {n : ℕ}
    (L R a b d : Fin n) (had : a ≠ d) :
    {c : V ⊕ New l x r → Fin n // Proper (Double G l x r X) c ∧
      five l x r X c (c (i2 l x r X X)) = (L, R, a, b, d)} ≃
    Rim G l x r X L a R b × Rim G l x r X L b R d where
  toFun c := by
    have h := (double_proper hne c.1).1 c.2.1
    have h2 := c.2.2
    simp only [five, Prod.mk.injEq] at h2
    exact ⟨⟨c.1 ∘ Sum.inl, h.1, h2.1, h2.2.2.1, h2.2.1, h2.2.2.2.1⟩,
      ⟨c.1 ∘ i2 l x r X, h.2.1, by simp only [Function.comp, i2_l hne]; exact h2.1,
        by simp only [Function.comp, i2_x]; exact h2.2.2.2.1,
        by simp only [Function.comp, i2_r hne]; exact h2.2.1, h2.2.2.2.2⟩⟩
  invFun s := by
    refine ⟨Sum.elim s.1.1 fun v => s.2.1 v, ?_⟩
    obtain ⟨⟨c1, p1, a1, a2, a3, a4⟩, ⟨c2, p2, b1, b2, b3, b4⟩⟩ := s
    have e : (Sum.elim c1 fun v : New l x r => c2 v) ∘ i2 l x r X = c2 := by
      funext v
      simp only [Function.comp]
      by_cases hv : v ≠ l ∧ v ≠ x ∧ v ≠ r
      · rw [i2_new hv]; rfl
      · by_cases h1 : v = l
        · subst h1; rw [i2_l hne]; exact a1.trans b1.symm
        by_cases h2 : v = x
        · subst h2; rw [i2_x]; exact a4.trans b2.symm
        by_cases h3 : v = r
        · subst h3; rw [i2_r hne]; exact a3.trans b3.symm
        exact absurd ⟨h1, h2, h3⟩ hv
    have eX := congrFun e X
    simp only [Function.comp] at eX
    refine ⟨(double_proper hne _).2 ⟨p1, by rw [e]; exact p2, ?_⟩, ?_⟩
    · exact fun q => had (a2.symm.trans (q.trans (eX.trans b4)))
    · simp only [five, eX, Sum.elim_inl, a1, a2, a3, a4, b4]
  left_inv c := by
    refine Subtype.ext (funext fun v => ?_)
    rcases v with v | v
    · rfl
    · change c.1 (i2 l x r X v) = _
      rw [i2_new v.2]
  right_inv s := by
    obtain ⟨⟨c1, p1, a1, a2, a3, a4⟩, ⟨c2, p2, b1, b2, b3, b4⟩⟩ := s
    refine Prod.ext (Subtype.ext rfl) (Subtype.ext (funext fun v => ?_))
    change (Sum.elim c1 fun v : New l x r => c2 v) (i2 l x r X v) = c2 v
    by_cases hv : v ≠ l ∧ v ≠ x ∧ v ≠ r
    · rw [i2_new hv]; rfl
    · by_cases h1 : v = l
      · subst h1; rw [i2_l hne]; exact a1.trans b1.symm
      by_cases h2 : v = x
      · subst h2; rw [i2_x]; exact a4.trans b2.symm
      by_cases h3 : v = r
      · subst h3; rw [i2_r hne]; exact a3.trans b3.symm
      exact absurd ⟨h1, h2, h3⟩ hv

/-- The chromatic polynomial of the double. -/
theorem double_count [Finite V] {U B D : Polynomial ℝ} (hc : RimCount G l x r X U B D)
    (hs : G.Adj l x ∧ G.Adj x r ∧ G.Adj r X ∧ G.Adj X l)
    (hne : l ≠ x ∧ l ≠ r ∧ l ≠ X ∧ x ≠ r ∧ x ≠ X ∧ r ≠ X) (n : ℕ) :
    (Nat.card ((Double G l x r X).Coloring (Fin n)) : ℝ) =
      n * (n - 1) * (n - 3) *
        ((U.eval (n : ℝ) + (n - 2) * D.eval (n : ℝ)) ^ 2 - U.eval (n : ℝ) ^ 2)
      + n * (n - 2) * ((U.eval (n : ℝ) + (n - 1) * B.eval (n : ℝ)) ^ 2 - U.eval (n : ℝ) ^ 2) := by
  classical
  rw [card_coloring, card_fiber _ (fun c => five l x r X c (c (i2 l x r X X))), ← sum_double]
  push_cast
  simp only [Fintype.sum_prod_type]
  refine sum_congr rfl fun L _ => sum_congr rfl fun R _ => sum_congr rfl fun a _ =>
    sum_congr rfl fun b _ => sum_congr rfl fun d _ => ?_
  by_cases had : a = d
  · have : IsEmpty {c : V ⊕ New l x r → Fin n // Proper (Double G l x r X) c ∧
        five l x r X c (c (i2 l x r X X)) = (L, R, a, b, d)} := by
      refine ⟨fun c => ?_⟩
      have h := ((double_proper hne c.1).1 c.2.1).2.2
      have h2 := c.2.2
      simp only [five, Prod.mk.injEq] at h2
      exact h (by rw [h2.2.2.1, h2.2.2.2.2, had])
    rw [Nat.card_of_isEmpty, Nat.cast_zero, ite_eq_left had]
  · rw [ite_eq_right had, Nat.card_congr (splitEquiv hne L R a b d had), Nat.card_prod]
    push_cast
    rw [rim_card hc hs, rim_card hc hs]

/-- Two copies of a disk with `u < 0`, `0 < v < -u` and `0 < e < -u` give a planar graph that is
negative at `q`. -/
theorem double_neg [Finite V] {U B D : Polynomial ℝ} {p : V → Plane} {γ : V → V → ℝ → Plane}
    (hd : InSquare G l x r X p γ) (hc : RimCount G l x r X U B D) {q : ℝ} (hq : 3 < q)
    (hu : U.eval q < 0) (hv : 0 < U.eval q + (q - 2) * D.eval q)
    (hv' : U.eval q + (q - 2) * D.eval q < -U.eval q)
    (he : 0 < U.eval q + (q - 1) * B.eval q)
    (he' : U.eval q + (q - 1) * B.eval q < -U.eval q) :
    ∃ (W : Type) (_ : Finite W) (H : SimpleGraph W) (P : Polynomial ℝ),
      IsPlanar H ∧ IsChromaticPolynomial H P ∧ P.eval q < 0 := by
  refine ⟨V ⊕ New l x r, inferInstance, Double G l x r X,
    Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 3) *
      ((U + (Polynomial.X - 2) * D) ^ 2 - U ^ 2) +
      Polynomial.X * (Polynomial.X - 2) * ((U + (Polynomial.X - 1) * B) ^ 2 - U ^ 2),
    hd.double_planar, ?_, ?_⟩
  · intro n
    rw [double_count hc hd.sides hd.ne n]
    simp
  · have h1 : (U.eval q + (q - 2) * D.eval q) ^ 2 - U.eval q ^ 2 < 0 := by nlinarith
    have h2 : (U.eval q + (q - 1) * B.eval q) ^ 2 - U.eval q ^ 2 < 0 := by nlinarith
    have h3 : 0 < q * (q - 1) * (q - 3) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    have h4 : 0 < q * (q - 2) := mul_pos (by linarith) (by linarith)
    have := mul_neg_of_pos_of_neg h3 h1
    have := mul_neg_of_pos_of_neg h4 h2
    simp
    linarith

end PCD

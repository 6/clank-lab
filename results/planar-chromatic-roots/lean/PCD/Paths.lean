import PCD.AddVertex

/-! # Putting many parallel paths next to an edge -/

namespace PCD

open Finset

/-- Proper colourings as functions. -/
def Proper {V : Type*} {q : ℕ} (G : SimpleGraph V) (c : V → Fin q) : Prop :=
  ∀ a b, G.Adj a b → c a ≠ c b

lemma card_fiber {A B : Type*} [Finite A] [Fintype B] (P : A → Prop) (f : A → B) :
    Nat.card {a // P a} = ∑ b, Nat.card {a // P a ∧ f a = b} := by
  rw [← Nat.card_sigma]
  exact Nat.card_congr ⟨fun a => ⟨f a, a, a.2, rfl⟩, fun s => ⟨s.2.1, s.2.2.1⟩, fun a => rfl, by
    rintro ⟨b, a, h, rfl⟩; rfl⟩

lemma card_congr_prop {A : Type*} {P Q : A → Prop} (h : ∀ a, P a ↔ Q a) :
    Nat.card {a // P a} = Nat.card {a // Q a} :=
  Nat.card_congr (Equiv.subtypeEquivRight h)

lemma card_eq_ite {A : Type*} (P : A → Prop) (a₀ : A) [Decidable (P a₀)] :
    Nat.card {a // P a ∧ a = a₀} = if P a₀ then 1 else 0 := by
  split_ifs with h
  · have : Unique {a // P a ∧ a = a₀} := ⟨⟨⟨a₀, h, rfl⟩⟩, fun x => Subtype.ext x.2.2⟩
    exact Nat.card_unique
  · have : IsEmpty {a // P a ∧ a = a₀} := ⟨fun x => h (x.2.2 ▸ x.2.1)⟩
    exact Nat.card_of_isEmpty

variable {R : Type*} [CommRing R]

/-- Colourings of the inner vertices of a path with `n + 1` edges, for equal and for different
colours at the ends. -/
def sd (x : R) : ℕ → R × R
  | 0 => (0, 1)
  | n + 1 => ((x - 1) * (sd x n).2, (sd x n).1 + (x - 2) * (sd x n).2)

lemma sd_map {S : Type*} [CommRing S] (f : R →+* S) (x : R) (n : ℕ) :
    sd (f x) n = (f (sd x n).1, f (sd x n).2) := by
  induction n with
  | zero => simp [sd]
  | succ n ih => simp [sd, ih, map_ofNat]

lemma sd_closed (x : R) (n : ℕ) :
    x * (sd x n).1 = (x - 1)^(n + 1) + (-1)^(n + 1) * (x - 1) ∧
      x * (sd x n).2 = (x - 1)^(n + 1) - (-1)^(n + 1) := by
  induction n with
  | zero => constructor <;> simp [sd]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · simp only [sd]; rw [pow_succ (x - 1) (n + 1), pow_succ (-1 : R) (n + 1)]
      linear_combination (x - 1) * h2
    · simp only [sd]; rw [pow_succ (x - 1) (n + 1), pow_succ (-1 : R) (n + 1)]
      linear_combination h1 + (x - 2) * h2

open Classical in
/-- `G` inside the drawn graph `H` can be extended, again inside a drawn graph that keeps the edges
of `H`, so that each proper colouring `c` of `G` has `w q (c u) (c v)` extensions. -/
def Ext {V : Type} (H G : SimpleGraph V) (u v : V) (w : (q : ℕ) → Fin q → Fin q → ℤ) : Prop :=
  ∃ (V' : Type) (_ : Finite V') (H' G' : SimpleGraph V') (p' : V' → Plane) (ι : V → V'),
    Straight H' p' ∧ G' ≤ H' ∧ (∀ a b, H.Adj a b → H'.Adj (ι a) (ι b)) ∧
      ∀ (q : ℕ) (c : V → Fin q),
        (Nat.card {c' : V' → Fin q // Proper G' c' ∧ c' ∘ ι = c} : ℤ)
          = if Proper G c then w q (c u) (c v) else 0

open Classical in
/-- Weight of a path with `n + 1` edges. -/
noncomputable def pw (n : ℕ) (q : ℕ) (a b : Fin q) : ℤ :=
  if a = b then (sd (q : ℤ) n).1 else (sd (q : ℤ) n).2

lemma pw_succ (n q : ℕ) (a b : Fin q) :
    (∑ t : Fin q, if t ≠ a then pw n q t b else 0) = pw (n + 1) q a b := by
  classical
  have h1 : ∀ t : Fin q, (if t ≠ a then pw n q t b else 0)
      = (sd (q : ℤ) n).2 + (if t = a then -(pw n q a b) else 0)
        + (if t = b then (sd (q : ℤ) n).1 - (sd (q : ℤ) n).2 else 0) := by
    intro t
    unfold pw
    by_cases h : t = a <;> by_cases h' : t = b
    · subst h; subst h'; simp; ring
    · subst h; simp [h']
    · subst h'; simp [h]
    · simp [h, h']
  rw [sum_congr rfl fun t _ => h1 t, sum_add_distrib, sum_add_distrib, sum_ite_eq' univ a,
    sum_ite_eq' univ b]
  simp only [mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  unfold pw
  by_cases h : a = b <;> simp [h, sd] <;> ring

theorem ext_path (n : ℕ) : ∀ (V : Type) [Finite V] (H G : SimpleGraph V) (p : V → Plane) (u v : V),
    Straight H p → G ≤ H → H.Adj u v → Ext H G u v (pw n) := by
  classical
  induction n with
  | zero =>
    intro V _ H G p u v hH hG huv
    refine ⟨V, inferInstance, H, G ⊔ SimpleGraph.edge u v, p, id, hH, ?_, fun a b h => h, ?_⟩
    · refine sup_le hG ?_
      intro a b hab
      rw [SimpleGraph.edge_adj] at hab
      rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv
      · exact huv.symm
    · intro q c
      simp only [Function.comp_id]
      rw [card_eq_ite]
      have h1 : Proper (G ⊔ SimpleGraph.edge u v) c ↔ Proper G c ∧ c u ≠ c v := by
        constructor
        · intro h
          refine ⟨fun a b hab => h a b (Or.inl hab), h u v (Or.inr ?_)⟩
          rw [SimpleGraph.edge_adj]; exact ⟨Or.inl ⟨rfl, rfl⟩, huv.ne⟩
        · rintro ⟨h1, h2⟩ a b (hab | hab)
          · exact h1 a b hab
          · rw [SimpleGraph.edge_adj] at hab
            rcases hab.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact h2
            · exact h2.symm
      by_cases hp : Proper G c <;> by_cases hc : c u = c v <;> simp [h1, hp, hc, pw, sd]
  | succ n ih =>
    intro V _ H G p u v hH hG huv
    obtain ⟨z, hz⟩ := hH.addVertex huv
    -- the old graph and the first edge of the path
    let G2 : SimpleGraph (Option V) :=
      { Adj := fun a b => match a, b with
          | some a, some b => G.Adj a b
          | none, some b => b = u
          | some a, none => a = u
          | none, none => False
        symm := ⟨by
          rintro (_ | a) (_ | b) h
          · exact h
          · exact h
          · exact h
          · exact SimpleGraph.Adj.symm (G := G) h⟩
        loopless := ⟨by
          rintro (_ | a) h
          · exact h
          · exact G.loopless.irrefl a h⟩ }
    have hG2 : G2 ≤ addV H u v := by
      rintro (_ | a) (_ | b) h
      · exact h
      · exact Or.inl h
      · exact Or.inl h
      · exact hG h
    obtain ⟨V', hV', H', G', p', ι, hH', hG', hι, hcount⟩ :=
      ih (Option V) (addV H u v) G2 _ none (some v) hz hG2 (Or.inr rfl)
    refine ⟨V', hV', H', G', p', ι ∘ some, hH', hG', fun a b h => hι (some a) (some b) h, ?_⟩
    intro q c
    rw [card_fiber _ (fun c' : V' → Fin q => c' (ι none))]
    have h1 : ∀ t : Fin q, Nat.card {c' : V' → Fin q //
        (Proper G' c' ∧ c' ∘ ι ∘ some = c) ∧ c' (ι none) = t}
        = Nat.card {c' : V' → Fin q // Proper G' c' ∧ c' ∘ ι = fun a => a.elim t c} := by
      intro t
      refine card_congr_prop fun c' => ?_
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨h1, funext ?_⟩
        rintro (_ | a)
        · exact h3
        · exact congrFun h2 a
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, funext fun a => congrFun h2 (some a)⟩, congrFun h2 none⟩
    simp only [h1]
    push_cast
    simp only [hcount]
    have h2 : ∀ t : Fin q, Proper G2 (fun a : Option V => a.elim t c) ↔ Proper G c ∧ t ≠ c u := by
      intro t
      constructor
      · intro h
        exact ⟨fun a b hab => h (some a) (some b) hab, h none (some u) rfl⟩
      · rintro ⟨h1, h2⟩ (_ | a) (_ | b) hab
        · exact False.elim hab
        · cases hab; exact h2
        · cases hab; exact h2.symm
        · exact h1 a b hab
    by_cases hp : Proper G c
    · rw [if_pos hp, ← pw_succ]
      refine sum_congr rfl fun t _ => ?_
      exact if_congr ((h2 t).trans ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩) rfl rfl
    · rw [if_neg hp]
      exact sum_eq_zero fun t _ => if_neg fun h => hp ((h2 t).1 h).1

/-- `m` parallel paths with `n + 1` edges each. -/
theorem ext_paths (n m : ℕ) {V : Type} [Finite V] {H G : SimpleGraph V} {p : V → Plane} {u v : V}
    (hH : Straight H p) (hG : G ≤ H) (huv : H.Adj u v) :
    Ext H G u v (fun q a b => pw n q a b ^ m) := by
  classical
  induction m with
  | zero =>
    refine ⟨V, inferInstance, H, G, p, id, hH, hG, fun a b h => h, fun q c => ?_⟩
    simp only [Function.comp_id, pow_zero]
    rw [card_eq_ite]
    by_cases hp : Proper G c <;> simp [hp]
  | succ m ih =>
    obtain ⟨V1, hV1, H1, G1, p1, ι1, hH1, hG1, hι1, hc1⟩ := ih
    obtain ⟨V2, hV2, H2, G2, p2, ι2, hH2, hG2, hι2, hc2⟩ :=
      ext_path n V1 H1 G1 p1 (ι1 u) (ι1 v) hH1 hG1 (hι1 u v huv)
    refine ⟨V2, hV2, H2, G2, p2, ι2 ∘ ι1, hH2, hG2, fun a b h => hι2 _ _ (hι1 _ _ h), ?_⟩
    intro q c
    have := Fintype.ofFinite V1
    rw [card_fiber _ (fun c' : V2 → Fin q => c' ∘ ι2)]
    have h1 : ∀ c1 : V1 → Fin q, (Nat.card {c' : V2 → Fin q //
        (Proper G2 c' ∧ c' ∘ ι2 ∘ ι1 = c) ∧ c' ∘ ι2 = c1} : ℤ)
        = pw n q (c u) (c v) * Nat.card {c' : V1 → Fin q // (Proper G1 c' ∧ c' ∘ ι1 = c) ∧ c' = c1} := by
      intro c1
      rw [card_eq_ite]
      by_cases hh : c1 ∘ ι1 = c
      · have e : Nat.card {c' : V2 → Fin q // (Proper G2 c' ∧ c' ∘ ι2 ∘ ι1 = c) ∧ c' ∘ ι2 = c1}
            = Nat.card {c' : V2 → Fin q // Proper G2 c' ∧ c' ∘ ι2 = c1} := by
          refine card_congr_prop fun c' => ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
          rw [← Function.comp_assoc, h.2, hh]
        rw [e, hc2]
        have eu : c1 (ι1 u) = c u := congrFun hh u
        have ev : c1 (ι1 v) = c v := congrFun hh v
        rw [eu, ev]
        by_cases hp : Proper G1 c1 <;> simp [hp, hh]
      · have : IsEmpty {c' : V2 → Fin q // (Proper G2 c' ∧ c' ∘ ι2 ∘ ι1 = c) ∧ c' ∘ ι2 = c1} :=
          ⟨fun x => hh (by rw [← x.2.2, Function.comp_assoc]; exact x.2.1.2)⟩
        rw [Nat.card_of_isEmpty]
        simp [hh]
    push_cast
    rw [sum_congr rfl fun c1 _ => h1 c1, ← mul_sum]
    have h2 := card_fiber (fun c' : V1 → Fin q => Proper G1 c' ∧ c' ∘ ι1 = c) (fun c' => c')
    have h3 := hc1 q c
    rw [h2] at h3
    push_cast at h3
    rw [h3]
    split_ifs <;> ring

/-- Colourings of the extended graph. -/
theorem ext_total {V : Type} [Finite V] {H G : SimpleGraph V} {u v : V} {n m : ℕ}
    (h : Ext H G u v (fun q a b => pw n q a b ^ m)) :
    ∃ (V' : Type) (_ : Finite V') (G' : SimpleGraph V') (p' : V' → Plane), Straight G' p' ∧
      ∀ q : ℕ, (Nat.card {c : V' → Fin q // Proper G' c} : ℤ)
        = (sd (q : ℤ) n).1 ^ m * Nat.card {c : V → Fin q // Proper G c ∧ c u = c v}
          + (sd (q : ℤ) n).2 ^ m * Nat.card {c : V → Fin q // Proper G c ∧ c u ≠ c v} := by
  classical
  obtain ⟨V', hV', H', G', p', ι, hH', hG', -, hc⟩ := h
  refine ⟨V', hV', G', p', hH'.mono hG', fun q => ?_⟩
  have := Fintype.ofFinite V
  rw [card_fiber _ (fun c' : V' → Fin q => c' ∘ ι)]
  push_cast
  simp only [hc]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Fintype.card_subtype,
    card_filter, card_filter]
  push_cast
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun c _ => ?_
  by_cases hp : Proper G c <;> by_cases he : c u = c v <;> simp [hp, he, pw]

lemma card_coloring {V : Type*} (G : SimpleGraph V) (q : ℕ) :
    Nat.card (G.Coloring (Fin q)) = Nat.card {c : V → Fin q // Proper G c} :=
  Nat.card_congr ⟨fun c => ⟨c, fun _ _ h => c.valid h⟩,
    fun c => SimpleGraph.Coloring.mk c.1 fun {a b} h => c.2 a b h, fun c => by ext; rfl, fun _ => rfl⟩

/-- Every condition on the pattern of a colouring is counted by a polynomial. -/
theorem exists_poly {V : Type*} [Finite V] (Q : Setoid V → Prop) :
    ∃ P : Polynomial ℝ, ∀ q : ℕ, P.eval (q : ℝ) = Nat.card {c : V → Fin q // Q (Setoid.ker c)} := by
  classical
  have hfin : Finite (Setoid V) :=
    Finite.of_injective (fun s : Setoid V => s.r) fun s t h => Setoid.ext fun a b => by
      have := congrFun (congrFun h a) b
      exact Iff.of_eq this
  have := Fintype.ofFinite (Setoid V)
  refine ⟨∑ s : Setoid V, if Q s then descPochhammer ℝ (Nat.card (Quotient s)) else 0, fun q => ?_⟩
  rw [Polynomial.eval_finset_sum, card_fiber _ (fun c : V → Fin q => Setoid.ker c)]
  push_cast
  refine sum_congr rfl fun s _ => ?_
  by_cases hs : Q s
  · rw [if_pos hs, descPochhammer_eval_eq_descFactorial]
    norm_cast
    have e : {c : V → Fin q // Q (Setoid.ker c) ∧ Setoid.ker c = s} ≃ (Quotient s ↪ Fin q) :=
      { toFun := fun c => ⟨Quotient.lift c.1 fun a b hab => by
            have h : (Setoid.ker c.1) a b := by rw [c.2.2]; exact hab
            exact h, by
          rintro ⟨a⟩ ⟨b⟩ hab
          refine Quotient.sound ?_
          have h : (Setoid.ker c.1) a b := hab
          rw [c.2.2] at h; exact h⟩
        invFun := fun f => ⟨fun a => f (Quotient.mk s a), by
          have h : Setoid.ker (fun a => f (Quotient.mk s a)) = s := by
            refine Setoid.ext fun a b => ?_
            constructor
            · intro h; exact Quotient.exact (f.injective h)
            · intro h; exact congrArg f (Quotient.sound h)
          exact ⟨by rw [h]; exact hs, h⟩⟩
        left_inv := fun c => rfl
        right_inv := fun f => by ext ⟨a⟩; rfl }
    have := Fintype.ofFinite (Quotient s)
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_embedding_eq, Fintype.card_fin]
  · rw [if_neg hs, Polynomial.eval_zero]
    have : IsEmpty {c : V → Fin q // Q (Setoid.ker c) ∧ Setoid.ker c = s} :=
      ⟨fun x => hs (x.2.2 ▸ x.2.1)⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

end PCD

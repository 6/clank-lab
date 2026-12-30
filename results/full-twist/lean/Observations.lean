/- Machine-checked proofs of the three hand observations in paper.tex:
   1. obs:braid-equality (Section 7): Cong (Artin n) agrees on in-range words with
      ordinary Artin braid equality in B_n (both by derivation erasure and as a group).
   2. obs:minimality (Section 1): factorizations of Δ_n² into B_{ij}^{±1} have length
      at least N = n(n-1)/2, with equality only for positive factors in which every
      edge ij of K_n occurs once (by exponent sum and linking numbers).
   3. obs:dual-lift (Section 1): c = s₁⋯s_{n-1} = (1 2 ⋯ n), and B_{ij} is the square
      of the unique braid above (ij) occurring in the Hurwitz orbit of (σ₁,...,σ_{n-1}). -/
import Challenge

namespace Observations
open Spokes
noncomputable section

/-! ## Part 1: `obs:braid-equality` (Section 7) -/

/-- Every letter in `w` has index in `{1, ..., n - 1}`. -/
def WordInRange (n : ℕ) (w : Word) : Prop :=
  ∀ x ∈ w, 1 ≤ x.1 ∧ x.1 < n

/-- Signed words over the `n - 1` Artin generators `σ₁, ..., σ_{n-1}` (0-indexed). -/
abbrev BWord (n : ℕ) := List (Fin (n - 1) × Bool)

/-- Positive generator `σ_{k+1}` as a typed braid word. -/
def bsig {n : ℕ} (k : Fin (n - 1)) : BWord n := [(k, true)]

/-- Ordinary Artin braid word congruence with cancellation and moves only in `1..n-1`. -/
inductive BraidCong (n : ℕ) : BWord n → BWord n → Prop
| refl (w) : BraidCong n w w
| symm {u v} : BraidCong n u v → BraidCong n v u
| trans {u v w} : BraidCong n u v → BraidCong n v w → BraidCong n u w
| ctxt (l r) {u v} : BraidCong n u v → BraidCong n (l ++ u ++ r) (l ++ v ++ r)
| cancel (k : Fin (n - 1)) (s : Bool) : BraidCong n [(k, s), (k, !s)] []
| far (i j : Fin (n - 1)) : i.1 + 1 < j.1 →
    BraidCong n (bsig i ++ bsig j) (bsig j ++ bsig i)
| near (i j : Fin (n - 1)) : j.1 = i.1 + 1 →
    BraidCong n (bsig i ++ bsig j ++ bsig i) (bsig j ++ bsig i ++ bsig j)

/-- Embed a typed braid word into `Spokes.Word` by `k ↦ k + 1`. -/
def embed {n : ℕ} (w : BWord n) : Word := w.map fun x => (x.1.1 + 1, x.2)

/-- Erase out-of-range letters and project to a typed braid word. -/
def project (n : ℕ) (w : Word) : BWord n :=
  w.filterMap fun x =>
    if h : 1 ≤ x.1 ∧ x.1 < n then some (⟨x.1 - 1, by omega⟩, x.2) else none

theorem embed_project {n : ℕ} {w : Word} (h : WordInRange n w) :
    embed (project n w) = w := by
  induction w with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨i, s⟩ := x
    have hx : 1 ≤ i ∧ i < n := h (i, s) (by simp)
    simp only [project, List.filterMap_cons, hx, and_self, ↓reduceDIte, embed, List.map_cons]
    exact congrArg₂ List.cons (Prod.ext (by dsimp; omega) rfl)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

/-- Erasing out-of-range letters maps every `Cong (Artin n)` proof to `BraidCong n`. -/
theorem project_cong {n : ℕ} {u v : Word} (h : Cong (Artin n) u v) :
    BraidCong n (project n u) (project n v) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | ctxt l r _ ih =>
    simpa only [project, List.filterMap_append] using BraidCong.ctxt (project n l) (project n r) ih
  | cancel i s =>
    by_cases hi : 1 ≤ i ∧ i < n
    · simp only [project, List.filterMap_cons, List.filterMap_nil, hi]
      exact .cancel ⟨i - 1, by omega⟩ s
    · simp only [project, List.filterMap_cons, List.filterMap_nil, hi]; exact .refl []
  | step h =>
    cases h with
    | far i j hi hij hj =>
      have hi' : 1 ≤ i ∧ i < n := ⟨hi, by omega⟩
      have hj' : 1 ≤ j ∧ j < n := ⟨by omega, hj⟩
      simp only [project, c, List.cons_append, List.nil_append, List.filterMap_cons,
        List.filterMap_nil, hi', hj']
      exact BraidCong.far ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩ (by dsimp; omega)
    | near i hi hn =>
      have hi' : 1 ≤ i ∧ i < n := ⟨hi, by omega⟩
      have hi1' : 1 ≤ i + 1 ∧ i + 1 < n := ⟨by omega, hn⟩
      simp only [project, c, List.cons_append, List.nil_append, List.filterMap_cons,
        List.filterMap_nil, hi', hi1']
      exact BraidCong.near ⟨i - 1, by omega⟩ ⟨i, by omega⟩ (by dsimp; omega)

/-- Every ordinary Artin move and in-range cancellation is valid in `Cong (Artin n)`. -/
theorem embed_cong {n : ℕ} {u v : BWord n} (h : BraidCong n u v) :
    Cong (Artin n) (embed u) (embed v) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | ctxt l r _ ih =>
    simpa only [embed, List.map_append] using Cong.ctxt (embed l) (embed r) ih
  | cancel k s => exact .cancel (k.1 + 1) s
  | far i j hij => exact .step (.far (i.1 + 1) (j.1 + 1) (by omega) (by omega) (by omega))
  | near i j hij =>
    have hnear : Cong (Artin n) (c (i.1 + 1) ++ c (i.1 + 1 + 1) ++ c (i.1 + 1))
        (c (i.1 + 1 + 1) ++ c (i.1 + 1) ++ c (i.1 + 1 + 1)) :=
      .step (.near (i.1 + 1) (by omega) (by omega))
    simpa only [embed, bsig, c, hij, List.cons_append, List.nil_append, List.map_cons,
      List.map_nil] using hnear

/-- `obs:braid-equality` (word level): on in-range words, `Cong (Artin n)` agrees with `BraidCong n`. -/
theorem obs_braid_equality_words {n : ℕ} {u v : Word}
    (hu : WordInRange n u) (hv : WordInRange n v) :
    Cong (Artin n) u v ↔ BraidCong n (project n u) (project n v) :=
  ⟨project_cong, fun h => by have he := embed_cong h; rwa [embed_project hu, embed_project hv] at he⟩

/-- The `n`-strand Artin braid group `B_n` as the quotient of `BWord n` by `BraidCong n`. -/
private def braidSetoid (n : ℕ) : Setoid (BWord n) :=
  ⟨BraidCong n, .mk BraidCong.refl (fun h => h.symm) (fun h1 h2 => h1.trans h2)⟩

def BraidGroup (n : ℕ) := Quotient (braidSetoid n)
def bq (n : ℕ) (w : BWord n) : BraidGroup n := Quotient.mk (braidSetoid n) w
def bRevInv {n : ℕ} (w : BWord n) : BWord n := w.reverse.map fun x => (x.1, !x.2)

private theorem bRevInv_cancel {n : ℕ} (w : BWord n) : BraidCong n (bRevInv w ++ w) [] := by
  induction w with
  | nil => exact .refl []
  | cons x l ih =>
    obtain ⟨k, s⟩ := x
    have hcons : bRevInv ((k, s) :: l) = bRevInv l ++ [(k, !s)] := by simp [bRevInv]
    rw [hcons]
    have s1 : BraidCong n (bRevInv l ++ [(k, !s), (k, s)] ++ l) (bRevInv l ++ [] ++ l) :=
      BraidCong.ctxt (bRevInv l) l (by simpa using BraidCong.cancel k (!s))
    simpa only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] using
      s1.trans (by simpa only [List.append_nil] using ih)

private instance (n : ℕ) : Monoid (BraidGroup n) where
  mul x y := Quotient.liftOn₂ x y (fun u v => bq n (u ++ v)) fun a b c d h1 h2 =>
    Quotient.sound (s := braidSetoid n) <|
      (show BraidCong n (a ++ b) (c ++ b) by simpa using BraidCong.ctxt [] b h1).trans
      (by simpa using BraidCong.ctxt c [] h2)
  one := bq n []
  mul_assoc x y z := Quotient.inductionOn₃ x y z fun u v w =>
    congrArg (bq n) (List.append_assoc u v w)
  one_mul x := Quotient.inductionOn x fun _ => rfl
  mul_one x := Quotient.inductionOn x fun u => congrArg (bq n) (List.append_nil u)

private theorem bq_inv {n : ℕ} (x : BraidGroup n) : ∃ y, y * x = 1 :=
  Quotient.inductionOn x fun w => ⟨bq n (bRevInv w), Quotient.sound (s := braidSetoid n) (bRevInv_cancel w)⟩

instance (n : ℕ) : Group (BraidGroup n) where
  inv x := (bq_inv x).choose
  inv_mul_cancel x := (bq_inv x).choose_spec

theorem bq_bRevInv {n : ℕ} (w : BWord n) : bq n (bRevInv w) = (bq n w)⁻¹ :=
  (inv_eq_of_mul_eq_one_left (Quotient.sound (s := braidSetoid n) (bRevInv_cancel w))).symm

def braidGen (n : ℕ) (k : Fin (n - 1)) : BraidGroup n := bq n (bsig k)
def braidEval (n : ℕ) (w : Word) : BraidGroup n := bq n (project n w)

theorem braidEval_append (n : ℕ) (u v : Word) :
    braidEval n (u ++ v) = braidEval n u * braidEval n v := by
  simp only [braidEval, project, List.filterMap_append]; rfl

theorem braidEval_revInv (n : ℕ) (w : Word) : braidEval n (revInv w) = (braidEval n w)⁻¹ := by
  have h : project n (revInv w) = bRevInv (project n w) := by
    induction w with
    | nil => rfl
    | cons x l ih =>
      obtain ⟨i, s⟩ := x
      rw [show revInv ((i, s) :: l) = revInv l ++ [(i, !s)] by simp [revInv],
        show project n (revInv l ++ [(i, !s)]) = project n (revInv l) ++ project n [(i, !s)] from
          List.filterMap_append, ih]
      by_cases hi : 1 ≤ i ∧ i < n <;> simp [project, bRevInv, hi]
  rw [braidEval, h, bq_bRevInv, braidEval]

theorem braidEval_conj (n : ℕ) (u v : Word) :
    braidEval n (conj u v) = braidEval n u * braidEval n v * (braidEval n u)⁻¹ := by
  simp only [conj, braidEval_append, braidEval_revInv]

theorem braidGen_far (n : ℕ) {i j : Fin (n - 1)} (h : i.1 + 1 < j.1) :
    Commute (braidGen n i) (braidGen n j) :=
  Quotient.sound (s := braidSetoid n) (BraidCong.far i j h)

theorem braidGen_near (n : ℕ) {i j : Fin (n - 1)} (h : j.1 = i.1 + 1) :
    braidGen n i * braidGen n j * braidGen n i = braidGen n j * braidGen n i * braidGen n j :=
  Quotient.sound (s := braidSetoid n) (BraidCong.near i j h)

/-- Universal property of `BraidGroup n` as the group presented by the Artin relations on `Fin (n - 1)`. -/
def braidLift {n : ℕ} {G : Type*} [Group G] (g : Fin (n - 1) → G)
    (hfar : ∀ {i j : Fin (n - 1)}, i.1 + 1 < j.1 → Commute (g i) (g j))
    (hnear : ∀ {i j : Fin (n - 1)}, j.1 = i.1 + 1 → g i * g j * g i = g j * g i * g j) :
    BraidGroup n →* G where
  toFun := Quotient.lift (fun w => (w.map fun x => if x.2 then g x.1 else (g x.1)⁻¹).prod) fun u v h => by
    change BraidCong n u v at h
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | ctxt l r _ ih => simp only [List.map_append, List.prod_append, ih]
    | cancel k s => cases s <;> simp
    | far i j hij => simpa [bsig] using (hfar hij).eq
    | near i j hij => simpa [bsig, mul_assoc] using hnear hij
  map_one' := rfl
  map_mul' x y := Quotient.inductionOn₂ x y fun u v => by
    change ((u ++ v).map _).prod = (u.map _).prod * (v.map _).prod
    simp only [List.map_append, List.prod_append]

theorem braidLift_unique {n : ℕ} {G : Type*} [Group G] (φ ψ : BraidGroup n →* G)
    (h : ∀ k : Fin (n - 1), φ (braidGen n k) = ψ (braidGen n k)) : φ = ψ := by
  ext x
  induction x using Quotient.inductionOn with
  | _ w =>
    change φ (bq n w) = ψ (bq n w)
    induction w with
    | nil => exact (map_one φ).trans (map_one ψ).symm
    | cons a l ih =>
      obtain ⟨k, s⟩ := a
      rw [show bq n ((k, s) :: l) = bq n [(k, s)] * bq n l from rfl, map_mul, map_mul, ih]
      congr 1
      cases s
      · rw [show bq n [(k, false)] = (braidGen n k)⁻¹ by
          simpa [bRevInv, braidGen, bsig] using bq_bRevInv (n := n) (bsig k), map_inv, map_inv, h k]
      · exact h k

/-- `obs:braid-equality` (group level): on in-range words, `Cong (Artin n)` agrees with equality in `B_n`. -/
theorem obs_braid_equality {n : ℕ} {u v : Word}
    (hu : WordInRange n u) (hv : WordInRange n v) :
    Cong (Artin n) u v ↔ braidEval n u = braidEval n v :=
  (obs_braid_equality_words hu hv).trans ⟨Quotient.sound (s := braidSetoid n), Quotient.exact⟩

private theorem wordInRange_append {n : ℕ} {u v : Word}
    (hu : WordInRange n u) (hv : WordInRange n v) : WordInRange n (u ++ v) := fun x hx =>
  (List.mem_append.mp hx).elim (hu x) (hv x)

private theorem wordInRange_conj {n : ℕ} {u v : Word}
    (hu : WordInRange n u) (hv : WordInRange n v) : WordInRange n (conj u v) :=
  wordInRange_append (wordInRange_append hu hv) fun x hx => by
    simp only [revInv, List.mem_map, List.mem_reverse] at hx
    obtain ⟨y, hy, rfl⟩ := hx; exact hu y hy

private theorem wordInRange_ascend {n lo len : ℕ} (h1 : 1 ≤ lo) (h2 : lo + len ≤ n) :
    WordInRange n (ascend lo len) := fun x hx => by
  simp only [ascend, List.mem_flatMap, List.mem_range', c, List.mem_singleton] at hx
  obtain ⟨k, ⟨_, _⟩, rfl⟩ := hx; dsimp; omega

private theorem wordInRange_descend {n lo len : ℕ} (h1 : 1 ≤ lo) (h2 : lo + len ≤ n) :
    WordInRange n (descend lo len) := fun x hx => by
  simp only [descend, List.mem_flatMap, List.mem_reverse, List.mem_range', c, List.mem_singleton] at hx
  obtain ⟨k, ⟨_, _⟩, rfl⟩ := hx; dsimp; omega

theorem wordInRange_B {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    WordInRange n (Challenge.B (i, j)) := by
  change WordInRange n (dualSquare (i, j))
  exact wordInRange_conj (wordInRange_ascend hi (by omega)) fun x hx => by
    simp only [c, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> dsimp <;> omega

theorem wordInRange_A {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    WordInRange n (Challenge.A (i, j)) := by
  change WordInRange n (square (i, j))
  exact wordInRange_conj (wordInRange_descend (by omega) (by omega)) fun x hx => by
    simp only [c, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> dsimp <;> omega

theorem wordInRange_half (n : ℕ) : WordInRange n (half n) := by
  induction n with
  | zero => intro x hx; cases hx
  | succ m ih =>
    exact wordInRange_append (fun x hx => by have := ih x hx; omega) (wordInRange_descend (by omega) (by omega))

/-- Theorem 1 (`Challenge.fullTwist`) directly as equalities in the Artin braid group `B_n`. -/
theorem fullTwist_in_BraidGroup (n : ℕ) (hn : 1 ≤ n) (w : List Edge) (h : Challenge.listing n w) :
    (braidEval n (w.flatMap Challenge.B) = braidEval n (half n ++ half n) ↔ Challenge.cyclic n w) ∧
    (braidEval n (w.reverse.flatMap Challenge.A) = braidEval n (half n ++ half n) ↔ Challenge.cyclic n w) := by
  have hH := wordInRange_append (wordInRange_half n) (wordInRange_half n)
  have hB : WordInRange n (w.flatMap Challenge.B) := fun x hx => by
    obtain ⟨⟨i, j⟩, he, hx'⟩ := List.mem_flatMap.mp hx
    obtain ⟨h1, h2, h3⟩ := (h.2 i j).mp he; exact wordInRange_B h1 h2 h3 x hx'
  have hA : WordInRange n (w.reverse.flatMap Challenge.A) := fun x hx => by
    obtain ⟨⟨i, j⟩, he, hx'⟩ := List.mem_flatMap.mp hx
    obtain ⟨h1, h2, h3⟩ := (h.2 i j).mp (List.mem_reverse.mp he); exact wordInRange_A h1 h2 h3 x hx'
  rw [← obs_braid_equality hB hH, ← obs_braid_equality hA hH]
  exact Challenge.fullTwist n hn w h

/-! ## Part 2: `obs:minimality` (Section 1) -/

/-- A signed factor `B_{ij}` (`true`) or `B_{ij}^{-1}` (`false`), and products thereof. -/
def signedB (x : Edge × Bool) : Word := if x.2 then Challenge.B x.1 else revInv (Challenge.B x.1)
def prodSignedB (L : List (Edge × Bool)) : Word := L.flatMap signedB

/-- Exponent sum of a braid word. -/
def expSum (w : Word) : ℤ := w.foldr (fun l acc => (if l.2 then 1 else -1) + acc) 0

private theorem expSum_append (u v : Word) : expSum (u ++ v) = expSum u + expSum v := by
  induction u with
  | nil => simp [expSum]
  | cons x l ih =>
    change (if x.2 then 1 else -1) + expSum (l ++ v) = ((if x.2 then 1 else -1) + expSum l) + expSum v
    rw [ih]; omega

private theorem expSum_revInv (u : Word) : expSum (revInv u) = - expSum u := by
  induction u with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨i, s⟩ := x
    rw [show revInv ((i, s) :: l) = revInv l ++ [(i, !s)] by simp [revInv], expSum_append, ih]
    cases s <;> simp [expSum]

theorem expSum_cong {n : ℕ} {u v : Word} (h : Cong (Artin n) u v) : expSum u = expSum v := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | ctxt l r _ ih => simp only [expSum_append, ih]
  | cancel i s => cases s <;> simp [expSum]
  | step h => cases h <;> simp [expSum, c]

theorem expSum_full (n : ℕ) : expSum (half n ++ half n) = 2 * ((n * (n - 1) / 2 : ℕ) : ℤ) := by
  have hdesc : ∀ lo len, expSum (descend lo len) = len := fun lo len => by
    induction len with
    | zero => rfl
    | succ m ih => rw [descend_succ, expSum_append, ih]; simp [expSum, c]; omega
  have hhalf : 2 * expSum (half n) = (n * (n - 1) : ℕ) := by
    induction n with
    | zero => rfl
    | succ m ih =>
      rw [half, expSum_append, hdesc]
      have hmul : (m + 1) * m = m * (m - 1) + 2 * m := by cases m with | zero => rfl | succ k => simp; ring
      have : (((m + 1) * m : ℕ) : ℤ) = ((m * (m - 1) : ℕ) : ℤ) + 2 * (m : ℤ) := by exact_mod_cast hmul
      simp only [Nat.add_sub_cancel]; omega
  have heven : 2 ∣ n * (n - 1) := by
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact ⟨k * (k + k - 1), by ring⟩
    · exact ⟨(2 * k + 1) * k, by simp; ring⟩
  have := Nat.mul_div_cancel' heven
  rw [expSum_append]; omega

theorem expSum_B (e : Edge) : expSum (Challenge.B e) = 2 := by
  change expSum (dualSquare e) = 2
  unfold dualSquare conj
  rw [expSum_append, expSum_append, expSum_revInv]
  simp [c, expSum]

private theorem expSum_prodSignedB_le (L : List (Edge × Bool)) :
    expSum (prodSignedB L) ≤ 2 * (L.length : ℤ) ∧
    (expSum (prodSignedB L) = 2 * (L.length : ℤ) → ∀ x ∈ L, x.2 = true) := by
  induction L with
  | nil => simp [prodSignedB, expSum]
  | cons a l ih =>
    have hs : expSum (signedB a) = if a.2 then 2 else -2 := by
      unfold signedB; cases a.2 <;> simp [expSum_revInv, expSum_B]
    have hcons : expSum (prodSignedB (a :: l)) = (if a.2 then (2 : ℤ) else -2) + expSum (prodSignedB l) := by
      simp [prodSignedB, expSum_append, hs]
    rw [hcons, List.length_cons]
    have ih1 := ih.1
    refine ⟨by cases a.2 <;> simp <;> omega, fun heq x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx'
    · cases ha : x.2 with | false => rw [ha] at heq; simp at heq; omega | true => rfl
    · exact ih.2 (by cases ha : a.2 <;> rw [ha] at heq <;> simp at heq <;> omega) x hx'

/-- Indicator of the unordered pair `{a, b}` on `ℕ × ℕ`. -/
def pairInd (a b : ℕ) (p : ℕ × ℕ) : ℤ :=
  if (p.1 = a ∧ p.2 = b) ∨ (p.1 = b ∧ p.2 = a) then 1 else 0

private theorem pairInd_perm (π : Equiv.Perm ℕ) (a b : ℕ) (p : ℕ × ℕ) :
    pairInd a b (π⁻¹ p.1, π⁻¹ p.2) = pairInd (π a) (π b) p := by
  unfold pairInd
  have eqv (x y : ℕ) : (π⁻¹ p.1 = x ∧ π⁻¹ p.2 = y) ↔ (p.1 = π x ∧ p.2 = π y) :=
    ⟨fun ⟨h1, h2⟩ => ⟨by simpa using congrArg π h1, by simpa using congrArg π h2⟩,
     fun ⟨h1, h2⟩ => ⟨by simpa using congrArg (⇑π⁻¹) h1, by simpa using congrArg (⇑π⁻¹) h2⟩⟩
  simp only [eqv a b, eqv b a]

/-- Colored-strand semidirect product `ℤ^{ℕ×ℕ} ⋊ Perm ℕ` (strand permutation + twice linking numbers). -/
@[ext] structure LinkElem where
  perm : Equiv.Perm ℕ
  cross : ℕ × ℕ → ℤ

instance : Group LinkElem where
  mul x y := ⟨x.perm * y.perm, fun p => x.cross p + y.cross (x.perm⁻¹ p.1, x.perm⁻¹ p.2)⟩
  one := ⟨1, fun _ => 0⟩
  inv x := ⟨x.perm⁻¹, fun p => - x.cross (x.perm p.1, x.perm p.2)⟩
  mul_assoc x y z := LinkElem.ext (mul_assoc _ _ _) <| funext fun p => by
    change (x.cross p + y.cross (x.perm⁻¹ p.1, x.perm⁻¹ p.2)) +
        z.cross ((x.perm * y.perm)⁻¹ p.1, (x.perm * y.perm)⁻¹ p.2) =
      x.cross p + (y.cross (x.perm⁻¹ p.1, x.perm⁻¹ p.2) +
        z.cross (y.perm⁻¹ (x.perm⁻¹ p.1), y.perm⁻¹ (x.perm⁻¹ p.2)))
    simp only [mul_inv_rev, Equiv.Perm.mul_apply, add_assoc]
  one_mul x := LinkElem.ext (one_mul _) <| funext fun p => by
    change 0 + x.cross ((1 : Equiv.Perm ℕ)⁻¹ p.1, (1 : Equiv.Perm ℕ)⁻¹ p.2) = _; simp
  mul_one x := LinkElem.ext (mul_one _) <| funext fun p => by change x.cross p + 0 = _; simp
  inv_mul_cancel x := LinkElem.ext (inv_mul_cancel _) <| funext fun p => by
    change - x.cross (x.perm p.1, x.perm p.2) + x.cross ((x.perm⁻¹)⁻¹ p.1, (x.perm⁻¹)⁻¹ p.2) = 0; simp

def lg (i : ℕ) : LinkElem := ⟨Equiv.swap i (i + 1), pairInd i (i + 1)⟩

private theorem swap_comm_far {i j : ℕ} (h : i + 1 < j) :
    Equiv.swap i (i + 1) * Equiv.swap j (j + 1) = Equiv.swap j (j + 1) * Equiv.swap i (i + 1) := by
  ext x; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> omega

private theorem swap_braid (i : ℕ) :
    Equiv.swap i (i + 1) * Equiv.swap (i + 1) (i + 2) * Equiv.swap i (i + 1) =
    Equiv.swap (i + 1) (i + 2) * Equiv.swap i (i + 1) * Equiv.swap (i + 1) (i + 2) := by
  ext x; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> omega

theorem art_lg (n : ℕ) : Art n lg where
  far {i j} _ hij _ := LinkElem.ext (swap_comm_far hij) <| funext fun p => by
    change pairInd i (i + 1) p + pairInd j (j + 1) ((Equiv.swap i (i + 1))⁻¹ p.1,
        (Equiv.swap i (i + 1))⁻¹ p.2) =
      pairInd j (j + 1) p + pairInd i (i + 1) ((Equiv.swap j (j + 1))⁻¹ p.1,
        (Equiv.swap j (j + 1))⁻¹ p.2)
    rw [pairInd_perm, pairInd_perm,
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), add_comm]
  near {i} _ _ := LinkElem.ext (swap_braid i) <| funext fun p => by
    change (pairInd i (i + 1) p + pairInd (i + 1) (i + 2) ((Equiv.swap i (i + 1))⁻¹ p.1,
          (Equiv.swap i (i + 1))⁻¹ p.2)) +
        pairInd i (i + 1) ((Equiv.swap i (i + 1) * Equiv.swap (i + 1) (i + 2))⁻¹ p.1,
          (Equiv.swap i (i + 1) * Equiv.swap (i + 1) (i + 2))⁻¹ p.2) =
      (pairInd (i + 1) (i + 2) p + pairInd i (i + 1) ((Equiv.swap (i + 1) (i + 2))⁻¹ p.1,
          (Equiv.swap (i + 1) (i + 2))⁻¹ p.2)) +
        pairInd (i + 1) (i + 2) ((Equiv.swap (i + 1) (i + 2) * Equiv.swap i (i + 1))⁻¹ p.1,
          (Equiv.swap (i + 1) (i + 2) * Equiv.swap i (i + 1))⁻¹ p.2)
    rw [pairInd_perm, pairInd_perm, pairInd_perm, pairInd_perm,
      Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by omega) (by omega),
      Equiv.swap_apply_of_ne_of_ne (by omega) (by omega), Equiv.swap_apply_left]
    have h3 : (Equiv.swap i (i + 1) * Equiv.swap (i + 1) (i + 2)) i = i + 1 := by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    have h4 : (Equiv.swap i (i + 1) * Equiv.swap (i + 1) (i + 2)) (i + 1) = i + 2 := by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    have h7 : (Equiv.swap (i + 1) (i + 2) * Equiv.swap i (i + 1)) (i + 1) = i := by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    have h8 : (Equiv.swap (i + 1) (i + 2) * Equiv.swap i (i + 1)) (i + 2) = i + 1 := by
      simp [Equiv.Perm.mul_apply, Equiv.swap_apply_def]
    rw [h3, h4, h7, h8]; abel

theorem perm_ascend (lo len k : ℕ) :
    (val lg (ascend lo len)).perm k =
      if lo ≤ k ∧ k < lo + len then k + 1 else if k = lo + len then lo else k := by
  induction len generalizing k with
  | zero => change k = _; split_ifs <;> omega
  | succ m ih =>
    rw [show ascend lo (m + 1) = ascend lo m ++ c (lo + m) by
      simp [ascend, List.range'_1_concat, List.flatMap_append], val_append]
    change (val lg (ascend lo m)).perm (Equiv.swap (lo + m) (lo + m + 1) k) = _
    rw [ih]; simp only [Equiv.swap_apply_def]; split_ifs <;> omega

theorem val_lg_B {i j : ℕ} (hij : i < j) :
    val lg (Challenge.B (i, j)) = ⟨1, fun p => 2 * pairInd i j p⟩ := by
  have hsq : lg (j - 1) * lg (j - 1) = ⟨1, fun p => 2 * pairInd (j - 1) (j - 1 + 1) p⟩ :=
    LinkElem.ext (by change Equiv.swap _ _ * Equiv.swap _ _ = 1; simp) <| funext fun p => by
      change pairInd (j - 1) (j - 1 + 1) p +
          pairInd (j - 1) (j - 1 + 1) ((Equiv.swap (j - 1) (j - 1 + 1))⁻¹ p.1,
            (Equiv.swap (j - 1) (j - 1 + 1))⁻¹ p.2) =
        2 * pairInd (j - 1) (j - 1 + 1) p
      rw [pairInd_perm, Equiv.swap_apply_left, Equiv.swap_apply_right]
      unfold pairInd; split_ifs <;> omega
  have hconj (x : LinkElem) (h : ℕ × ℕ → ℤ) :
      x * ⟨1, h⟩ * x⁻¹ = ⟨1, fun p => h (x.perm⁻¹ p.1, x.perm⁻¹ p.2)⟩ :=
    LinkElem.ext (by change x.perm * 1 * x.perm⁻¹ = 1; simp) <| funext fun p => by
      change (x.cross p + h (x.perm⁻¹ p.1, x.perm⁻¹ p.2)) +
          (- x.cross (x.perm ((x.perm * 1)⁻¹ p.1), x.perm ((x.perm * 1)⁻¹ p.2))) =
        h (x.perm⁻¹ p.1, x.perm⁻¹ p.2)
      simp
  change val lg (dualSquare (i, j)) = _
  simp only [dualSquare, val_conj, val_append, val_c, hsq, hconj]
  refine LinkElem.ext rfl (funext fun p => ?_)
  dsimp only; rw [pairInd_perm]
  have h1 : (val lg (ascend i (j - i - 1))).perm (j - 1) = i := by rw [perm_ascend]; split_ifs <;> omega
  have h2 : (val lg (ascend i (j - i - 1))).perm (j - 1 + 1) = j := by rw [perm_ascend]; split_ifs <;> omega
  rw [h1, h2]

theorem val_lg_prodSignedB (L : List (Edge × Bool)) (hL : ∀ x ∈ L, x.1.1 < x.1.2) :
    val lg (prodSignedB L) =
      ⟨1, fun p => (L.map fun x => (if x.2 then 2 else -2) * pairInd x.1.1 x.1.2 p).sum⟩ := by
  induction L with
  | nil => exact LinkElem.ext rfl rfl
  | cons a l ih =>
    have hs : val lg (signedB a) = ⟨1, fun p => (if a.2 then 2 else -2) * pairInd a.1.1 a.1.2 p⟩ := by
      unfold signedB
      cases ha : a.2
      · simp only [Bool.false_eq_true, ↓reduceIte, val_revInv, val_lg_B (hL a (by simp))]
        exact LinkElem.ext rfl <| funext fun p => by
          change -(2 * pairInd a.1.1 a.1.2 (p.1, p.2)) = -2 * pairInd a.1.1 a.1.2 p; ring
      · simpa using val_lg_B (hL a (by simp))
    rw [show val lg (prodSignedB (a :: l)) = val lg (signedB a) * val lg (prodSignedB l) by
      simp [prodSignedB, val_append], hs, ih fun x hx => hL x (List.mem_cons_of_mem _ hx)]
    exact LinkElem.ext (one_mul 1) <| funext fun p => by
      change (if a.2 then 2 else -2) * pairInd a.1.1 a.1.2 p + _ = _; simp

private def descPerm (m : ℕ) : Equiv.Perm ℕ where
  toFun k := if k = 1 then m + 1 else if 2 ≤ k ∧ k ≤ m + 1 then k - 1 else k
  invFun k := if k = m + 1 then 1 else if 1 ≤ k ∧ k ≤ m then k + 1 else k
  left_inv k := by dsimp; split_ifs <;> omega
  right_inv k := by dsimp; split_ifs <;> omega

private def revPerm (n : ℕ) : Equiv.Perm ℕ where
  toFun k := if 1 ≤ k ∧ k ≤ n then n + 1 - k else k
  invFun k := if 1 ≤ k ∧ k ≤ n then n + 1 - k else k
  left_inv k := by dsimp; split_ifs <;> omega
  right_inv k := by dsimp; split_ifs <;> omega

theorem val_lg_full (n : ℕ) :
    val lg (half n ++ half n) =
      ⟨1, fun p => if 1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ n ∧ p.1 ≠ p.2 then 2 else 0⟩ := by
  have hdesc (m : ℕ) : val lg (descend 1 m) =
      ⟨descPerm m, fun p => if (1 ≤ p.1 ∧ p.1 ≤ m ∧ p.2 = m + 1) ∨
        (1 ≤ p.2 ∧ p.2 ≤ m ∧ p.1 = m + 1) then 1 else 0⟩ := by
    induction m with
    | zero =>
      exact LinkElem.ext (Equiv.ext fun p => by change p = if p = 1 then _ else _; split_ifs <;> omega) <|
        funext fun p => by change (0 : ℤ) = if _ then 1 else 0; split_ifs <;> omega
    | succ k ih =>
      rw [descend_succ, val_append, val_c, ih]
      refine LinkElem.ext (Equiv.ext fun p => ?_) (funext fun p => ?_)
      · change Equiv.swap (1 + k) (1 + k + 1) (if p = 1 then _ else _) = if p = 1 then _ else _
        simp only [Equiv.swap_apply_def]; split_ifs <;> omega
      · change pairInd (1 + k) (1 + k + 1) p +
          (if (1 ≤ (Equiv.swap (1 + k) (1 + k + 1))⁻¹ p.1 ∧ (Equiv.swap (1 + k) (1 + k + 1))⁻¹ p.1 ≤ k ∧
              (Equiv.swap (1 + k) (1 + k + 1))⁻¹ p.2 = k + 1) ∨
             (1 ≤ (Equiv.swap (1 + k) (1 + k + 1))⁻¹ p.2 ∧ (Equiv.swap (1 + k) (1 + k + 1))⁻¹ p.2 ≤ k ∧
              (Equiv.swap (1 + k) (1 + k + 1))⁻¹ p.1 = k + 1) then 1 else 0) =
          if _ then 1 else 0
        unfold pairInd; simp only [Equiv.swap_inv, Equiv.swap_apply_def]; split_ifs <;> omega
  have hhalf (m : ℕ) : val lg (half m) =
      ⟨revPerm m, fun p => if 1 ≤ p.1 ∧ p.1 ≤ m ∧ 1 ≤ p.2 ∧ p.2 ≤ m ∧ p.1 ≠ p.2 then 1 else 0⟩ := by
    induction m with
    | zero =>
      exact LinkElem.ext (Equiv.ext fun p => by change p = if 1 ≤ p ∧ p ≤ 0 then _ else _; split_ifs <;> omega) <|
        funext fun p => by change (0 : ℤ) = if _ then 1 else 0; split_ifs <;> omega
    | succ k ih =>
      rw [half, val_append, ih, hdesc]
      refine LinkElem.ext (Equiv.ext fun p => ?_) (funext fun p => ?_)
      · change revPerm k (descPerm k p) = revPerm (k + 1) p
        change (if 1 ≤ (if p = 1 then k + 1 else if 2 ≤ p ∧ p ≤ k + 1 then p - 1 else p) ∧
            (if p = 1 then k + 1 else if 2 ≤ p ∧ p ≤ k + 1 then p - 1 else p) ≤ k
          then k + 1 - (if p = 1 then k + 1 else if 2 ≤ p ∧ p ≤ k + 1 then p - 1 else p)
          else (if p = 1 then k + 1 else if 2 ≤ p ∧ p ≤ k + 1 then p - 1 else p)) =
          if 1 ≤ p ∧ p ≤ k + 1 then k + 1 + 1 - p else p
        split_ifs <;> omega
      · change (if 1 ≤ p.1 ∧ p.1 ≤ k ∧ 1 ≤ p.2 ∧ p.2 ≤ k ∧ p.1 ≠ p.2 then 1 else 0) +
          (if (1 ≤ (if 1 ≤ p.1 ∧ p.1 ≤ k then k + 1 - p.1 else p.1) ∧
               (if 1 ≤ p.1 ∧ p.1 ≤ k then k + 1 - p.1 else p.1) ≤ k ∧
               (if 1 ≤ p.2 ∧ p.2 ≤ k then k + 1 - p.2 else p.2) = k + 1) ∨
              (1 ≤ (if 1 ≤ p.2 ∧ p.2 ≤ k then k + 1 - p.2 else p.2) ∧
               (if 1 ≤ p.2 ∧ p.2 ≤ k then k + 1 - p.2 else p.2) ≤ k ∧
               (if 1 ≤ p.1 ∧ p.1 ≤ k then k + 1 - p.1 else p.1) = k + 1) then 1 else 0) =
          if 1 ≤ p.1 ∧ p.1 ≤ k + 1 ∧ 1 ≤ p.2 ∧ p.2 ≤ k + 1 ∧ p.1 ≠ p.2 then 1 else 0
        split_ifs <;> omega
  rw [val_append, hhalf]
  refine LinkElem.ext (Equiv.ext fun p => ?_) (funext fun p => ?_)
  · change (if 1 ≤ (if 1 ≤ p ∧ p ≤ n then n + 1 - p else p) ∧
        (if 1 ≤ p ∧ p ≤ n then n + 1 - p else p) ≤ n
      then n + 1 - (if 1 ≤ p ∧ p ≤ n then n + 1 - p else p)
      else (if 1 ≤ p ∧ p ≤ n then n + 1 - p else p)) = p
    split_ifs <;> omega
  · change (if 1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ n ∧ p.1 ≠ p.2 then 1 else 0) +
      (if 1 ≤ (if 1 ≤ p.1 ∧ p.1 ≤ n then n + 1 - p.1 else p.1) ∧
          (if 1 ≤ p.1 ∧ p.1 ≤ n then n + 1 - p.1 else p.1) ≤ n ∧
          1 ≤ (if 1 ≤ p.2 ∧ p.2 ≤ n then n + 1 - p.2 else p.2) ∧
          (if 1 ≤ p.2 ∧ p.2 ≤ n then n + 1 - p.2 else p.2) ≤ n ∧
          (if 1 ≤ p.1 ∧ p.1 ≤ n then n + 1 - p.1 else p.1) ≠
          (if 1 ≤ p.2 ∧ p.2 ≤ n then n + 1 - p.2 else p.2) then 1 else 0) =
      if 1 ≤ p.1 ∧ p.1 ≤ n ∧ 1 ≤ p.2 ∧ p.2 ≤ n ∧ p.1 ≠ p.2 then 2 else 0
    split_ifs <;> omega

/-- Linking number of strands `(a, b)` in a pure braid word. -/
def linking (w : Word) (a b : ℕ) : ℤ := (val lg w).cross (a, b) / 2

theorem linking_full {n a b : ℕ} (ha : 1 ≤ a) (hab : a < b) (hb : b ≤ n) :
    linking (half n ++ half n) a b = 1 := by
  unfold linking; rw [val_lg_full]; simp [show 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧ a ≠ b by omega]

theorem linking_B {i j a b : ℕ} (hij : i < j) (hab : a < b) :
    linking (Challenge.B (i, j)) a b = if (a, b) = (i, j) then 1 else 0 := by
  unfold linking; rw [val_lg_B hij]; dsimp only [pairInd]
  by_cases heq : (a, b) = (i, j)
  · injection heq with ha hb; subst ha hb; simp
  · have h1 : ¬ (a = i ∧ b = j) := fun ⟨h1, h2⟩ => heq (Prod.ext h1 h2)
    have h2 : ¬ (a = j ∧ b = i) := fun _ => by omega
    simp [heq, h1, h2]

private theorem sum_pairInd_eq_counts (L : List (Edge × Bool)) (hL : ∀ x ∈ L, x.1.1 < x.1.2)
    {a b : ℕ} (hab : a < b) :
    (L.map fun x => (if x.2 then (2 : ℤ) else -2) * pairInd x.1.1 x.1.2 (a, b)).sum =
      2 * ((L.count ((a, b), true) : ℤ) - (L.count ((a, b), false) : ℤ)) := by
  induction L with
  | nil => simp
  | cons x l ih =>
    have hx := hL x (by simp)
    simp only [List.map_cons, List.sum_cons, ih fun y hy => hL y (List.mem_cons_of_mem _ hy), List.count_cons]
    obtain ⟨⟨i, j⟩, s⟩ := x; dsimp only at hx ⊢; unfold pairInd
    by_cases heq : (a, b) = (i, j)
    · injection heq with ha hb; subst ha hb; cases s <;> simp <;> ring
    · have h1 : ¬ (a = i ∧ b = j) := fun ⟨h1, h2⟩ => heq (Prod.ext h1 h2)
      have h2 : ¬ (a = j ∧ b = i) := fun _ => by omega
      have hnt : (((i, j), s) == ((a, b), true)) = false :=
        beq_eq_false_iff_ne.mpr fun h => heq (congrArg Prod.fst h).symm
      have hnf : (((i, j), s) == ((a, b), false)) = false :=
        beq_eq_false_iff_ne.mpr fun h => heq (congrArg Prod.fst h).symm
      simp [h1, h2, hnt, hnf]

/-- `obs:minimality`: any factorization of `Δ_n²` into `B_{ij}^{±1}` has length `≥ n(n-1)/2`,
    signed multiplicity `1` on every edge `ij`, and minimal length only when every factor is
    positive and every edge of `K_n` occurs exactly once. -/
theorem obs_minimality (n : ℕ) (L : List (Edge × Bool))
    (hL : ∀ x ∈ L, 1 ≤ x.1.1 ∧ x.1.1 < x.1.2 ∧ x.1.2 ≤ n)
    (heq : Cong (Artin n) (prodSignedB L) (half n ++ half n)) :
    n * (n - 1) / 2 ≤ L.length ∧
    (∀ i j, 1 ≤ i → i < j → j ≤ n →
      (L.count ((i, j), true) : ℤ) - (L.count ((i, j), false) : ℤ) = 1) ∧
    (L.length = n * (n - 1) / 2 →
      (∀ x ∈ L, x.2 = true) ∧ Challenge.listing n (L.map Prod.fst)) := by
  have hexp : expSum (prodSignedB L) = 2 * ((n * (n - 1) / 2 : ℕ) : ℤ) :=
    (expSum_cong heq).trans (expSum_full n)
  have ⟨hle, hpos_of_eq⟩ := expSum_prodSignedB_le L
  have hmult : ∀ i j, 1 ≤ i → i < j → j ≤ n →
      (L.count ((i, j), true) : ℤ) - (L.count ((i, j), false) : ℤ) = 1 := by
    intro i j hi hij hj
    have hlg := (art_lg n).respects heq
    rw [val_lg_prodSignedB L (fun x hx => (hL x hx).2.1), val_lg_full] at hlg
    have hc := congrArg (fun e => e.cross (i, j)) hlg; dsimp only at hc
    rw [ite_eq_left_iff.mpr (fun h => absurd (by omega : 1 ≤ i ∧ i ≤ n ∧ 1 ≤ j ∧ j ≤ n ∧ i ≠ j) h),
        sum_pairInd_eq_counts L (fun x hx => (hL x hx).2.1) hij] at hc
    omega
  refine ⟨by omega, hmult, fun hmin => ?_⟩
  have hpos : ∀ x ∈ L, x.2 = true := hpos_of_eq (by omega)
  have hcmap : ∀ (M : List (Edge × Bool)), (∀ x ∈ M, x.2 = true) → ∀ e : Edge,
      (M.map Prod.fst).count e = M.count (e, true) := fun M hp e => by
    induction M with
    | nil => simp
    | cons y t ih =>
      obtain ⟨ye, ys⟩ := y
      have hyt : ys = true := hp (ye, ys) (by simp); subst hyt
      simp only [List.map_cons, List.count_cons, ih fun z hz => hp z (List.mem_cons_of_mem _ hz)]
      by_cases hye : ye = e <;> simp [hye]
  have hnd : ∀ {l : List Edge}, (∀ x ∈ l, l.count x ≤ 1) → l.Nodup := by
    intro l hl
    induction l with
    | nil => exact List.nodup_nil
    | cons a t ih =>
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih fun x hx => ?_⟩
      · have := hl a (by simp); have := List.count_pos_iff.mpr hm; rw [List.count_cons_self] at *; omega
      · have := hl x (List.mem_cons_of_mem _ hx); rw [List.count_cons] at this; split_ifs at this <;> omega
  refine ⟨hpos, hnd fun e he => ?_, fun i j => ⟨fun hm => ?_, fun ⟨hi, hij, hj⟩ => ?_⟩⟩
  · obtain ⟨⟨⟨i, j⟩, s⟩, hm, rfl⟩ := List.mem_map.mp he
    obtain ⟨hi, hij, hj⟩ := hL ((i, j), s) hm
    have hc := hmult i j hi hij hj
    have hcf : L.count ((i, j), false) = 0 := List.count_eq_zero.mpr fun hf => by cases hpos _ hf
    rw [hcmap L hpos]; dsimp only; omega
  · obtain ⟨⟨e', s⟩, hm, heq'⟩ := List.mem_map.mp hm; dsimp only at heq'; subst heq'; exact hL _ hm
  · have hc := hmult i j hi hij hj
    exact List.mem_map.mpr ⟨((i, j), true), List.count_pos_iff.mp (by omega), rfl⟩

/-! ## Part 3: `obs:dual-lift` (Section 1) -/

/-- The `c`-dual lift word `U σ_{j-1} U⁻¹` (`U = σ_i ⋯ σ_{j-2}`) and its image in `B_n`. -/
def dualLift (e : Edge) : Word := conj (ascend e.1 (e.2 - e.1 - 1)) (c (e.2 - 1))
def dualLiftB (n i j : ℕ) : BraidGroup n := braidEval n (dualLift (i, j))

theorem wordInRange_dualLift {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    WordInRange n (dualLift (i, j)) :=
  wordInRange_conj (wordInRange_ascend hi (by omega)) fun x hx => by
    simp only [c, List.mem_singleton] at hx; subst hx; dsimp; omega

theorem dualLiftB_sq (n i j : ℕ) :
    dualLiftB n i j * dualLiftB n i j = braidEval n (Challenge.B (i, j)) := by
  have hsq : Cong (Artin n) (dualLift (i, j) ++ dualLift (i, j)) (Challenge.B (i, j)) := by
    apply art_all; intro G _ g _
    change val g (dualLift (i, j) ++ dualLift (i, j)) = val g (dualSquare (i, j))
    simp only [dualLift, dualSquare, val_append, val_conj, val_c]; group
  rw [dualLiftB, ← braidEval_append]
  exact Quotient.sound (s := braidSetoid n) (project_cong hsq)

/-- Strand permutation `Word → Perm ℕ` (right-to-left) and `BraidGroup n →* Perm ℕ`. -/
def permOf (w : Word) : Equiv.Perm ℕ := (val lg w).perm

def braidPerm (n : ℕ) : BraidGroup n →* Equiv.Perm ℕ :=
  braidLift (fun k => Equiv.swap (k.1 + 1) (k.1 + 2))
    (fun {i j} hij => swap_comm_far (by omega))
    (fun {i j} hij => by simpa only [hij, Nat.add_assoc] using swap_braid (i.1 + 1))

theorem braidPerm_braidEval {n : ℕ} {w : Word} (h : WordInRange n w) :
    braidPerm n (braidEval n w) = permOf w := by
  have hgen (k : Fin (n - 1)) : braidPerm n (braidGen n k) = Equiv.swap (k.1 + 1) (k.1 + 2) := by
    change ([(k, true)].map fun x =>
      if x.2 then Equiv.swap (x.1.1 + 1) (x.1.1 + 2) else (Equiv.swap (x.1.1 + 1) (x.1.1 + 2))⁻¹).prod = _
    simp
  induction w with
  | nil => exact map_one _
  | cons x l ih =>
    obtain ⟨i, s⟩ := x
    have hx : 1 ≤ i ∧ i < n := h (i, s) (by simp)
    rw [show braidEval n ((i, s) :: l) = braidEval n [(i, s)] * braidEval n l from
          braidEval_append n [(i, s)] l, map_mul, ih fun y hy => h y (List.mem_cons_of_mem _ hy),
        show permOf ((i, s) :: l) = permOf [(i, s)] * permOf l by
          change (val lg ([(i, s)] ++ l)).perm = _; rw [val_append]; rfl]
    congr 1
    let k : Fin (n - 1) := ⟨i - 1, by omega⟩
    have hk1 : k.1 + 1 = i := by dsimp [k]; omega
    have hk2 : k.1 + 2 = i + 1 := by dsimp [k]; omega
    cases s
    · rw [show braidEval n [(i, false)] = (braidGen n k)⁻¹ by
            rw [show [(i, false)] = revInv (c i) from rfl, braidEval_revInv]
            congr 1; simp [braidEval, project, c, hx, braidGen, bsig, k],
          map_inv, hgen, hk1, hk2]
      change _ = (val lg (revInv (c i))).perm; rw [val_revInv, val_c]; rfl
    · rw [show braidEval n [(i, true)] = braidGen n k by simp [braidEval, project, hx, braidGen, bsig, k],
          hgen, hk1, hk2]
      change Equiv.swap i (i + 1) = (val lg (c i)).perm; simp [val_c, lg]

/-- The `n`-cycle `c = (1 2 ⋯ n)` on `ℕ` (fixing values outside `[1, n]`). -/
def cyclePerm (n : ℕ) : Equiv.Perm ℕ where
  toFun k := if 1 ≤ k ∧ k < n then k + 1 else if 1 ≤ n ∧ k = n then 1 else k
  invFun k := if 2 ≤ k ∧ k ≤ n then k - 1 else if 1 ≤ n ∧ k = 1 then n else k
  left_inv k := by dsimp; split_ifs <;> omega
  right_inv k := by dsimp; split_ifs <;> omega

private theorem cyclePerm_apply (n k : ℕ) :
    cyclePerm n k = if 1 ≤ k ∧ k < n then k + 1 else if 1 ≤ n ∧ k = n then 1 else k := rfl

theorem permOf_ascend_cycle {n : ℕ} (hn : 1 ≤ n) : permOf (ascend 1 (n - 1)) = cyclePerm n := by
  ext k; change (val lg (ascend 1 (n - 1))).perm k = if 1 ≤ k ∧ k < n then k + 1 else if 1 ≤ n ∧ k = n then 1 else k
  rw [perm_ascend]; split_ifs <;> omega

theorem permOf_dualLift {i j : ℕ} (hij : i < j) : permOf (dualLift (i, j)) = Equiv.swap i j := by
  have h1 : permOf (ascend i (j - i - 1)) (j - 1) = i := by
    change (val lg _).perm _ = _; rw [perm_ascend]; split_ifs <;> omega
  have h2 : permOf (ascend i (j - i - 1)) (j - 1 + 1) = j := by
    change (val lg _).perm _ = _; rw [perm_ascend]; split_ifs <;> omega
  set π := permOf (ascend i (j - i - 1))
  have hdl : permOf (dualLift (i, j)) = π * Equiv.swap (j - 1) (j - 1 + 1) * π⁻¹ := by
    simp [permOf, dualLift, val_conj, val_c, lg, π]; rfl
  rw [hdl]; ext k; change π (Equiv.swap (j - 1) (j - 1 + 1) (π.symm k)) = Equiv.swap i j k
  by_cases hki : k = i
  · rw [hki, Equiv.swap_apply_left, ← h1, Equiv.symm_apply_apply, Equiv.swap_apply_left, h2]
  · by_cases hkj : k = j
    · rw [hkj, Equiv.swap_apply_right, show π.symm j = j - 1 + 1 by simpa using congrArg π.symm h2.symm,
        Equiv.swap_apply_right, h1]
    · have g1 : π.symm k ≠ j - 1 := fun h => hki (by rw [← h1, ← h, Equiv.apply_symm_apply])
      have g2 : π.symm k ≠ j - 1 + 1 := fun h => hkj (by rw [← h2, ← h, Equiv.apply_symm_apply])
      rw [Equiv.swap_apply_of_ne_of_ne g1 g2, Equiv.apply_symm_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]

theorem braidPerm_dualLiftB {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    braidPerm n (dualLiftB n i j) = Equiv.swap i j :=
  (braidPerm_braidEval (wordInRange_dualLift hi hij hj)).trans (permOf_dualLift hij)

/-- Initial simple-braid tuple `(σ₁, ..., σ_{n-1})`, adjacent Hurwitz moves, and Hurwitz orbit. -/
def initTuple (n : ℕ) : List (BraidGroup n) := (List.range' 1 (n - 1)).map fun i => braidEval n (c i)

inductive HurwitzStep (n : ℕ) : List (BraidGroup n) → List (BraidGroup n) → Prop
| fwd (pre post : List (BraidGroup n)) (x y : BraidGroup n) :
    HurwitzStep n (pre ++ [x, y] ++ post) (pre ++ [x * y * x⁻¹, x] ++ post)
| bwd (pre post : List (BraidGroup n)) (x y : BraidGroup n) :
    HurwitzStep n (pre ++ [x, y] ++ post) (pre ++ [y, y⁻¹ * x * y] ++ post)

inductive HurwitzOrbit (n : ℕ) : List (BraidGroup n) → Prop
| base : HurwitzOrbit n (initTuple n)
| step {t t'} : HurwitzOrbit n t → HurwitzStep n t t' → HurwitzOrbit n t'

private theorem dualLiftB_adj (n i : ℕ) : dualLiftB n i (i + 1) = braidEval n (c i) := by
  simp [dualLiftB, dualLift, ascend, conj, revInv]

private theorem ascend_append (lo a b : ℕ) : ascend lo (a + b) = ascend lo a ++ ascend (lo + a) b := by
  unfold ascend; rw [← List.flatMap_append]; congr 1
  simpa only [Nat.one_mul] using (List.range'_append (s := lo) (m := a) (n := b) (step := 1)).symm

private theorem ascend_one (lo : ℕ) : ascend lo 1 = c lo := by simp [ascend]

/-- Moving `σ_{j-1}` left `j - 1 - i` times places `dualLiftB n i j` in slot `i` (`i - 1`, 0-indexed). -/
theorem dualLift_in_hurwitzOrbit {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    ∃ t, HurwitzOrbit n t ∧ t.length = n - 1 ∧ t[i - 1]? = some (dualLiftB n i j) := by
  have hmove : ∀ k ≤ j - 1 - i,
      HurwitzOrbit n
        ((List.range' 1 (j - 2 - k)).map (fun m => braidEval n (c m)) ++
         [dualLiftB n (j - 1 - k) j] ++
         (List.range' (j - 1 - k) k).map (fun m => braidEval n (c m)) ++
         (List.range' j (n - j)).map (fun m => braidEval n (c m))) := by
    intro k
    induction k with
    | zero =>
      intro _
      have hdl : dualLiftB n (j - 1) j = braidEval n (c (j - 1)) := by
        simpa [show j - 1 + 1 = j by omega] using dualLiftB_adj n (j - 1)
      have hr1 : List.range' 1 (j - 2) ++ [j - 1] = List.range' 1 (j - 1) := by
        conv_rhs => rw [show j - 1 = (j - 2) + 1 by omega, List.range'_1_concat]
        congr 2; omega
      have hr2 : List.range' 1 (j - 1) ++ List.range' j (n - j) = List.range' 1 (n - 1) := by
        simpa only [Nat.one_mul, show 1 + (j - 1) = j by omega, show j - 1 + (n - j) = n - 1 by omega] using
          List.range'_append (s := 1) (m := j - 1) (n := n - j) (step := 1)
      have hcat : (List.range' 1 (j - 2)).map (fun m => braidEval n (c m)) ++ [braidEval n (c (j - 1))] ++
          [] ++ (List.range' j (n - j)).map (fun m => braidEval n (c m)) = initTuple n := by
        simp only [initTuple, List.append_nil, ← hr2, ← hr1, List.map_append, List.map_singleton]
      simpa only [Nat.sub_zero, List.range'_zero, List.map_nil, hdl, hcat] using HurwitzOrbit.base
    | succ k ih =>
      intro hk
      have prev := ih (by omega)
      have hsplit : List.range' 1 (j - 2 - k) = List.range' 1 (j - 2 - (k + 1)) ++ [j - 1 - (k + 1)] := by
        rw [show j - 2 - k = (j - 2 - (k + 1)) + 1 by omega, List.range'_1_concat]; congr 2; omega
      have hstep : dualLiftB n (j - 1 - (k + 1)) j =
          braidEval n (c (j - 1 - (k + 1))) * dualLiftB n (j - 1 - k) j *
          (braidEval n (c (j - 1 - (k + 1))))⁻¹ := by
        have hasc : ascend (j - 1 - (k + 1)) (j - (j - 1 - (k + 1)) - 1) =
            c (j - 1 - (k + 1)) ++ ascend (j - 1 - k) (j - (j - 1 - k) - 1) := by
          rw [show j - (j - 1 - (k + 1)) - 1 = 1 + (j - (j - 1 - k) - 1) by omega,
            ascend_append, ascend_one, show j - 1 - (k + 1) + 1 = j - 1 - k by omega]
        simp only [dualLiftB, dualLift, hasc, braidEval_conj, braidEval_append, mul_inv_rev, mul_assoc]
      rw [hsplit, List.map_append, List.map_singleton] at prev
      have hnext := HurwitzOrbit.step (by simpa only [List.append_assoc, List.cons_append, List.nil_append] using prev)
        (HurwitzStep.fwd ((List.range' 1 (j - 2 - (k + 1))).map fun m => braidEval n (c m))
          ((List.range' (j - 1 - k) k).map (fun m => braidEval n (c m)) ++
           (List.range' j (n - j)).map (fun m => braidEval n (c m))) _ _)
      rw [← hstep] at hnext
      have htail : (List.range' (j - 1 - (k + 1)) (k + 1)).map (fun m => braidEval n (c m)) =
          braidEval n (c (j - 1 - (k + 1))) :: (List.range' (j - 1 - k) k).map (fun m => braidEval n (c m)) := by
        rw [List.range'_succ, List.map_cons, show j - 1 - (k + 1) + 1 = j - 1 - k by omega]
      simpa only [htail, List.append_assoc, List.cons_append, List.nil_append] using hnext
  refine ⟨_, hmove (j - 1 - i) le_rfl, by simp [List.length_range']; omega, ?_⟩
  have hlen : ((List.range' 1 (j - 2 - (j - 1 - i))).map (fun m => braidEval n (c m))).length = i - 1 := by
    simp [List.length_range']; omega
  rw [show j - 1 - (j - 1 - i) = i by omega, List.append_assoc, List.append_assoc,
    List.getElem?_append_right (by omega), hlen, Nat.sub_self]; rfl

/-! ### Uniqueness in the Hurwitz orbit -/

private theorem braidEval_c_far {n a b : ℕ} (ha : 1 ≤ a) (hab : a + 1 < b) (hb : b < n) :
    Commute (braidEval n (c a)) (braidEval n (c b)) := by
  have heq (m : ℕ) (h1 : 1 ≤ m) (h2 : m < n) : braidEval n (c m) = braidGen n ⟨m - 1, by omega⟩ := by
    have hm : 1 ≤ m ∧ m < n := ⟨h1, h2⟩; simp [braidEval, project, c, hm, braidGen, bsig]
  rw [heq a ha (by omega), heq b (by omega) hb]; exact braidGen_far n (by dsimp; omega)

private theorem braidEval_c_near {n a : ℕ} (ha : 1 ≤ a) (hb : a + 1 < n) :
    braidEval n (c a) * braidEval n (c (a + 1)) * braidEval n (c a) =
    braidEval n (c (a + 1)) * braidEval n (c a) * braidEval n (c (a + 1)) := by
  have heq (m : ℕ) (h1 : 1 ≤ m) (h2 : m < n) : braidEval n (c m) = braidGen n ⟨m - 1, by omega⟩ := by
    have hm : 1 ≤ m ∧ m < n := ⟨h1, h2⟩; simp [braidEval, project, c, hm, braidGen, bsig]
  rw [heq a ha (by omega), heq (a + 1) (by omega) hb]; exact braidGen_near n (by dsimp; omega)

private theorem comm_ascend_with {n lo len : ℕ} {x : BraidGroup n}
    (h : ∀ m, lo ≤ m → m < lo + len → Commute x (braidEval n (c m))) :
    Commute x (braidEval n (ascend lo len)) := by
  induction len with
  | zero => exact Commute.one_right _
  | succ k ih =>
    rw [ascend_append, ascend_one, braidEval_append]
    exact (ih fun m h1 h2 => h m h1 (by omega)).mul_right (h (lo + k) (by omega) (by omega))

private theorem comm_ascend {n m lo len : ℕ} (hm1 : 1 ≤ m) (hm2 : m < n)
    (hlo : 1 ≤ lo) (hhi : lo + len ≤ n) (hfar : m + 1 < lo ∨ lo + len < m) :
    Commute (braidEval n (c m)) (braidEval n (ascend lo len)) :=
  comm_ascend_with fun k hk1 hk2 =>
    hfar.elim (fun h => braidEval_c_far hm1 (by omega) (by omega))
              (fun h => (braidEval_c_far (by omega) (by omega) hm2).symm)

private theorem dualLiftB_comm_gen_far {n m i j : ℕ}
    (hm1 : 1 ≤ m) (hm2 : m < n) (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) (hfar : m + 1 < i ∨ j < m) :
    Commute (braidEval n (c m)) (dualLiftB n i j) := by
  unfold dualLiftB dualLift; rw [braidEval_conj]
  have hc1 := comm_ascend hm1 hm2 hi (by omega) (by omega : m + 1 < i ∨ i + (j - i - 1) < m)
  have hc2 : Commute (braidEval n (c m)) (braidEval n (c (j - 1))) :=
    hfar.elim (fun _ => braidEval_c_far hm1 (by omega) (by omega))
              (fun _ => (braidEval_c_far (by omega) (by omega) hm2).symm)
  exact (hc1.mul_right hc2).mul_right hc1.inv_right

private theorem dualLiftB_comm_gen_inside {n m i j : ℕ}
    (hi : 1 ≤ i) (h1 : i < m) (h2 : m + 1 < j) (hj : j ≤ n) :
    Commute (braidEval n (c m)) (dualLiftB n i j) := by
  have hasc : ascend i (j - i - 1) =
      ascend i (m - 1 - i) ++ c (m - 1) ++ c m ++ ascend (m + 1) (j - m - 2) := by
    rw [show j - i - 1 = (m - 1 - i) + (1 + (1 + (j - m - 2))) by omega,
      ascend_append, ascend_append, ascend_append, ascend_one, ascend_one,
      show i + (m - 1 - i) = m - 1 by omega, show m - 1 + 1 = m by omega]
    simp only [List.append_assoc]
  unfold dualLiftB dualLift; rw [hasc, braidEval_conj, braidEval_append, braidEval_append, braidEval_append]
  set u := braidEval n (ascend i (m - 1 - i)); set t := braidEval n (c (m - 1))
  set s := braidEval n (c m); set v := braidEval n (ascend (m + 1) (j - m - 2))
  set a := v * braidEval n (c (j - 1)) * v⁻¹
  rw [show u * t * s * v * braidEval n (c (j - 1)) * (u * t * s * v)⁻¹ =
      u * (t * (s * a * s⁻¹) * t⁻¹) * u⁻¹ by simp only [a, mul_inv_rev, mul_assoc]]
  have hsu : Commute s u := comm_ascend (by omega) (by omega) hi (by omega) (by omega)
  have hst : s * t * s = t * s * t := by
    simpa [s, t, show m - 1 + 1 = m by omega] using (braidEval_c_near (n := n) (a := m - 1) (by omega) (by omega)).symm
  have hta : Commute t a :=
    have hv := comm_ascend (n := n) (m := m - 1) (lo := m + 1) (len := j - m - 2) (by omega) (by omega) (by omega) (by omega) (by omega)
    (hv.mul_right (braidEval_c_far (by omega) (by omega) (by omega))).mul_right hv.inv_right
  exact (hsu.mul_right (nested hst hta)).mul_right hsu.inv_right

private theorem dualLiftB_comm_of_gens {n i j k l : ℕ} (hkl : k < l)
    (h : ∀ m, k ≤ m → m ≤ l - 1 → Commute (dualLiftB n i j) (braidEval n (c m))) :
    Commute (dualLiftB n i j) (dualLiftB n k l) := by
  rw [show dualLiftB n k l = braidEval n (ascend k (l - k - 1)) * braidEval n (c (l - 1)) *
      (braidEval n (ascend k (l - k - 1)))⁻¹ by unfold dualLiftB dualLift; exact braidEval_conj _ _ _]
  have hc1 : Commute (dualLiftB n i j) (braidEval n (ascend k (l - k - 1))) :=
    comm_ascend_with fun m hm1 hm2 => h m hm1 (by omega)
  exact (hc1.mul_right (h (l - 1) (by omega) le_rfl)).mul_right hc1.inv_right

private theorem dualLiftB_comm_far {n i j k l : ℕ}
    (hi : 1 ≤ i) (hij : i < j) (hjk : j < k) (hkl : k < l) (hl : l ≤ n) :
    Commute (dualLiftB n i j) (dualLiftB n k l) :=
  dualLiftB_comm_of_gens hkl fun m hm1 hm2 =>
    (dualLiftB_comm_gen_far (by omega) (by omega) hi hij (by omega) (Or.inr (by omega))).symm

private theorem dualLiftB_comm_nested {n i j k l : ℕ}
    (hi : 1 ≤ i) (hik : i < k) (hkl : k < l) (hlj : l < j) (hj : j ≤ n) :
    Commute (dualLiftB n i j) (dualLiftB n k l) :=
  dualLiftB_comm_of_gens hkl fun m hm1 hm2 =>
    (dualLiftB_comm_gen_inside hi (by omega) (by omega) hj).symm

private theorem dualLiftB_tri {n i j k : ℕ} (hi : 1 ≤ i) (hij : i < j) (hjk : j < k) (hk : k ≤ n) :
    dualLiftB n i j * dualLiftB n j k * (dualLiftB n i j)⁻¹ = dualLiftB n i k ∧
    dualLiftB n j k * dualLiftB n i j * dualLiftB n j k = dualLiftB n i j * dualLiftB n j k * dualLiftB n i j := by
  have hcommU : Commute (braidEval n (ascend i (j - i - 1))) (dualLiftB n j k) :=
    (comm_ascend_with fun m hm1 hm2 =>
      (dualLiftB_comm_gen_far (by omega) (by omega) (by omega) hjk hk (Or.inl (by omega))).symm).symm
  have hconj : dualLiftB n i j * dualLiftB n j k * (dualLiftB n i j)⁻¹ = dualLiftB n i k := by
    have hasc : ascend i (k - i - 1) = ascend i (j - i - 1) ++ c (j - 1) ++ ascend j (k - j - 1) := by
      rw [show k - i - 1 = (j - i - 1) + (1 + (k - j - 1)) by omega, ascend_append, ascend_append,
        ascend_one, show i + (j - i - 1) = j - 1 by omega, show j - 1 + 1 = j by omega]
      simp only [List.append_assoc]
    have hrew : dualLiftB n i j = braidEval n (ascend i (j - i - 1)) * braidEval n (c (j - 1)) *
        (braidEval n (ascend i (j - i - 1)))⁻¹ := by unfold dualLiftB dualLift; exact braidEval_conj _ _ _
    rw [hrew]
    set u := braidEval n (ascend i (j - i - 1)); set s := braidEval n (c (j - 1)); set x := dualLiftB n j k
    have hc : u⁻¹ * x * u = x := by rw [hcommU.inv_left.eq, mul_assoc, inv_mul_cancel, mul_one]
    have h1 : u * s * u⁻¹ * x * (u * s * u⁻¹)⁻¹ = u * s * x * s⁻¹ * u⁻¹ := by
      calc u * s * u⁻¹ * x * (u * s * u⁻¹)⁻¹ = u * s * (u⁻¹ * x * u) * s⁻¹ * u⁻¹ := by
             simp only [mul_inv_rev, inv_inv, mul_assoc]
        _ = u * s * x * s⁻¹ * u⁻¹ := by rw [hc]
    rw [h1]; dsimp only [u, s, x]; unfold dualLiftB dualLift
    rw [hasc, braidEval_conj, braidEval_conj, braidEval_append, braidEval_append]
    simp only [mul_inv_rev, mul_assoc]
  -- Right-conjugation form of `dualLiftB n j k` for the braid relation.
  have halt : ∀ m, j < m → m ≤ n →
      dualLiftB n j m = (braidEval n (ascend (j + 1) (m - j - 1)))⁻¹ * braidEval n (c j) *
        braidEval n (ascend (j + 1) (m - j - 1)) := fun m hjm hmn => by
    induction m, hjm using Nat.le_induction with
    | base =>
      rw [dualLiftB_adj]
      have : braidEval n (ascend (j + 1) (j + 1 - j - 1)) = 1 := by simp [ascend]; rfl
      rw [this, inv_one, one_mul, mul_one]
    | succ m hm ih =>
      have hs1 : ascend j (m + 1 - j - 1) = ascend j (m - j - 1) ++ c (m - 1) := by
        rw [show m + 1 - j - 1 = (m - j - 1) + 1 by omega, ascend_append, ascend_one,
          show j + (m - j - 1) = m - 1 by omega]
      have hs2 : ascend (j + 1) (m + 1 - j - 1) = ascend (j + 1) (m - j - 1) ++ c m := by
        rw [show m + 1 - j - 1 = (m - j - 1) + 1 by omega, ascend_append, ascend_one,
          show j + 1 + (m - j - 1) = m by omega]
      have hnear : braidEval n (c (m - 1)) * braidEval n (c m) * (braidEval n (c (m - 1)))⁻¹ =
          (braidEval n (c m))⁻¹ * braidEval n (c (m - 1)) * braidEval n (c m) := by
        have hn := braidEval_c_near (n := n) (a := m - 1) (by omega) (by omega)
        rw [show m - 1 + 1 = m by omega] at hn
        apply mul_right_cancel (b := braidEval n (c (m - 1))); apply mul_left_cancel (a := braidEval n (c m))
        calc _ = braidEval n (c m) * braidEval n (c (m - 1)) * braidEval n (c m) := by group
          _ = braidEval n (c (m - 1)) * braidEval n (c m) * braidEval n (c (m - 1)) := hn.symm
          _ = _ := by group
      have hc := comm_ascend (n := n) (m := m) (lo := j) (len := m - j - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
      have hdl : dualLiftB n j (m + 1) = (braidEval n (c m))⁻¹ * dualLiftB n j m * braidEval n (c m) := by
        unfold dualLiftB dualLift; simp only [Nat.add_sub_cancel, hs1, braidEval_conj, braidEval_append]
        set u := braidEval n (ascend j (m - j - 1)); set a := braidEval n (c (m - 1)); set b := braidEval n (c m)
        calc u * a * b * (u * a)⁻¹ = u * (a * b * a⁻¹) * u⁻¹ := by simp only [mul_inv_rev, mul_assoc]
          _ = u * (b⁻¹ * a * b) * u⁻¹ := by rw [hnear]
          _ = (u * b⁻¹) * a * (b * u⁻¹) := by simp only [mul_assoc]
          _ = (b⁻¹ * u) * a * (u⁻¹ * b) := by rw [hc.inv_left.eq.symm, hc.inv_right.eq]
          _ = b⁻¹ * (u * a * u⁻¹) * b := by simp only [mul_assoc]
      rw [hdl, ih (by omega), hs2, braidEval_append]; simp only [mul_inv_rev, mul_assoc]
  have hmid : dualLiftB n j k * braidEval n (c (j - 1)) * dualLiftB n j k =
      braidEval n (c (j - 1)) * dualLiftB n j k * braidEval n (c (j - 1)) := by
    rw [halt k hjk hk]
    set v := braidEval n (ascend (j + 1) (k - j - 1)); set a := braidEval n (c (j - 1)); set b := braidEval n (c j)
    have hcv : Commute a v := comm_ascend (by omega) (by omega) (by omega) (by omega) (by omega)
    have hn : b * a * b = a * b * a := by
      simpa [a, b, show j - 1 + 1 = j by omega] using (braidEval_c_near (n := n) (a := j - 1) (by omega) (by omega)).symm
    have h1 : v * a * v⁻¹ = a := by rw [← hcv.eq, mul_assoc, mul_inv_cancel, mul_one]
    have h2 : v⁻¹ * a * v = a := by rw [← hcv.inv_right.eq, mul_assoc, inv_mul_cancel, mul_one]
    calc v⁻¹ * b * v * a * (v⁻¹ * b * v) = v⁻¹ * (b * (v * a * v⁻¹) * b) * v := by simp only [mul_assoc]
      _ = v⁻¹ * (a * b * a) * v := by rw [h1, hn]
      _ = (v⁻¹ * a * v) * (v⁻¹ * b * v) * (v⁻¹ * a * v) := by simp only [mul_assoc, mul_inv_cancel_left]
      _ = a * (v⁻¹ * b * v) * a := by rw [h2]
  refine ⟨hconj, ?_⟩
  rw [show dualLiftB n i j = braidEval n (ascend i (j - i - 1)) * braidEval n (c (j - 1)) *
      (braidEval n (ascend i (j - i - 1)))⁻¹ by unfold dualLiftB dualLift; exact braidEval_conj _ _ _]
  set u := braidEval n (ascend i (j - i - 1)); set a := braidEval n (c (j - 1)); set y := dualLiftB n j k
  calc y * (u * a * u⁻¹) * y = (y * u) * a * (u⁻¹ * y) := by simp only [mul_assoc]
    _ = (u * y) * a * (y * u⁻¹) := by rw [hcommU.eq.symm, hcommU.inv_left.eq]
    _ = u * (y * a * y) * u⁻¹ := by simp only [mul_assoc]
    _ = u * (a * y * a) * u⁻¹ := by rw [hmid]
    _ = (u * a * u⁻¹) * (u * y * u⁻¹) * (u * a * u⁻¹) := by simp only [mul_assoc, inv_mul_cancel_left]
    _ = (u * a * u⁻¹) * y * (u * a * u⁻¹) := by rw [hcommU.eq, mul_assoc y, mul_inv_cancel, mul_one]

/-- All six Hurwitz conjugations on a braid-related triple `(a, b, c)`. -/
private theorem braid_tri_moves {G : Type*} [Group G] {a b c : G}
    (hc : a * b * a⁻¹ = c) (hb : b * a * b = a * b * a) :
    b⁻¹ * a * b = c ∧ c * a * c⁻¹ = b ∧ a⁻¹ * c * a = b ∧ b * c * b⁻¹ = a ∧ c⁻¹ * b * c = a := by
  subst hc
  refine ⟨?_, ?_, by group, ?_, ?_⟩
  · apply mul_left_cancel (a := b); apply mul_right_cancel (b := a)
    calc _ = a * b * a := by group
      _ = b * a * b := hb.symm
      _ = _ := by group
  · apply mul_right_cancel (b := a * b * a⁻¹); apply mul_right_cancel (b := a)
    calc _ = a * b * a := by group
      _ = b * a * b := hb.symm
      _ = _ := by group
  · apply mul_right_cancel (b := b)
    calc _ = (b * a * b) * a⁻¹ := by group
      _ = (a * b * a) * a⁻¹ := by rw [hb]
      _ = _ := by group
  · apply mul_left_cancel (a := a * b * a⁻¹); apply mul_right_cancel (b := a)
    calc _ = b * a * b := by group
      _ = a * b * a := hb
      _ = _ := by group

/-- Coloring lemma: `< n - 1` transpositions cannot transitively reach all of `{1, ..., n}`. -/
private theorem not_reach_all_of_transpositions {n : ℕ} {L : List Edge} (hL : L.length + 1 < n)
    {start : ℕ} :
    ¬ (∀ y, 1 ≤ y → y ≤ n →
        ∃ m, ((L.map fun e => Equiv.swap e.1 e.2).prod : Equiv.Perm ℕ)^[m] start = y) := by
  have hcol : ∀ (M : List Edge), ∃ (col : ℕ → ℕ) (vals : List ℕ), vals.Nodup ∧
      (∀ cv ∈ vals, ∃ x, 1 ≤ x ∧ x ≤ n ∧ col x = cv) ∧
      (∀ e ∈ M, col e.1 = col e.2) ∧ n ≤ vals.length + M.length := by
    have hne_er : ∀ {l : List ℕ} (hnd : l.Nodup) (a : ℕ), a ∉ l.erase a := by
      intro l hnd a
      induction l with
      | nil => simp
      | cons b t ih =>
        rw [List.nodup_cons] at hnd; rw [List.erase_cons]
        by_cases hba : (b == a)
        · simp only [hba, ↓reduceIte]; rw [← eq_of_beq hba]; exact hnd.1
        · simp only [hba, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
          rintro (rfl | hm); · exact hba (beq_self_eq_true _)
          · exact ih hnd.2 hm
    intro M
    induction M with
    | nil =>
      refine ⟨id, List.range' 1 n, List.nodup_range', fun cv hc => ?_, ?_, by simp⟩
      · rw [List.mem_range'] at hc; exact ⟨cv, by omega, by omega, rfl⟩
      · intro e he; cases he
    | cons e M ih =>
      obtain ⟨col, vals, hnd, hwit, hconst, hlen⟩ := ih
      let col' : ℕ → ℕ := fun x => if col x = col e.2 then col e.1 else col x
      refine ⟨col', vals.erase (col e.2), hnd.erase _, fun cv hc => ?_, fun e' he' => ?_, ?_⟩
      · have hne : cv ≠ col e.2 := fun h => by subst h; exact hne_er hnd _ hc
        obtain ⟨x, hx1, hx2, hx3⟩ := hwit cv (List.mem_of_mem_erase hc)
        exact ⟨x, hx1, hx2, by simp [col', hx3, hne]⟩
      · rcases List.mem_cons.mp he' with rfl | he''
        · dsimp [col']; split_ifs <;> omega
        · dsimp [col']; rw [hconst e' he'']
      · have : vals.length ≤ (vals.erase (col e.2)).length + 1 := by
          by_cases hm : col e.2 ∈ vals
          · rw [List.length_erase_of_mem hm]; omega
          · rw [List.erase_of_not_mem hm]; omega
        simp only [List.length_cons]; omega
  intro hreach
  obtain ⟨col, vals, hnd, hwit, hconst, hlen⟩ := hcol L
  let π : Equiv.Perm ℕ := (L.map fun e => Equiv.swap e.1 e.2).prod
  have hinv : ∀ x, col (π x) = col x := by
    have hgen : ∀ M : List Edge, (∀ e ∈ M, col e.1 = col e.2) →
        ∀ x, col ((M.map fun e => Equiv.swap e.1 e.2).prod x) = col x := fun M hM => by
      induction M with
      | nil => intro _; rfl
      | cons e t ih =>
        intro x; simp only [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply]
        have hs (z : ℕ) : col (Equiv.swap e.1 e.2 z) = col z := by
          rw [Equiv.swap_apply_def]; split_ifs with h1 h2
          · rw [h1, hM e (by simp)]
          · rw [h2, (hM e (by simp)).symm]
          · rfl
        rw [hs, ih fun e' he' => hM e' (List.mem_cons_of_mem _ he')]
    exact hgen L hconst
  have hiter (m : ℕ) : col (π^[m] start) = col start := by
    induction m with | zero => rfl | succ m ih => rw [Function.iterate_succ_apply', hinv, ih]
  have hall (cv : ℕ) (hc : cv ∈ vals) : cv = col start := by
    obtain ⟨y, hy1, hy2, hy3⟩ := hwit cv hc; obtain ⟨m, hm⟩ := hreach y hy1 hy2
    rw [← hy3, ← hm, hiter m]
  rcases vals with _ | ⟨c1, _ | ⟨c2, rest⟩⟩
  · simp at hlen; omega
  · simp at hlen; omega
  · rw [List.nodup_cons] at hnd
    exact hnd.1 (by rw [(hall c1 (by simp)).trans (hall c2 (by simp)).symm]; simp)

private theorem arc_reach (σ : Equiv.Perm ℕ) {a b : ℕ}
    (hstep : ∀ k, a ≤ k → k < b → σ k = k + 1) : ∀ y, a ≤ y → y ≤ b → ∃ m, σ^[m] a = y := by
  intro y hay hyb; obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hay
  induction d with
  | zero => exact ⟨0, rfl⟩
  | succ d ih =>
    obtain ⟨m, hm⟩ := ih (by omega) (by omega)
    exact ⟨m + 1, by rw [Function.iterate_succ_apply', hm, hstep (a + d) (by omega) (by omega)]; omega⟩

private theorem reach_trans (σ : Equiv.Perm ℕ) {x y z : ℕ}
    (h1 : ∃ m, σ^[m] x = y) (h2 : ∃ m, σ^[m] y = z) : ∃ m, σ^[m] x = z :=
  let ⟨m1, h1⟩ := h1; let ⟨m2, h2⟩ := h2; ⟨m2 + m1, by rw [Function.iterate_add_apply, h1, h2]⟩

private theorem reach_wrap (σ : Equiv.Perm ℕ) {n a b next : ℕ}
    (ha : 1 ≤ a) (hb : b ≤ n)
    (hhi : ∀ x, b ≤ x → x < n → σ x = x + 1)
    (hlo : ∀ x, 1 ≤ x → x < a - 1 → σ x = x + 1)
    (hn1 : a = 1 → σ n = next)
    (hn2 : 1 < a → σ n = 1 ∧ σ (a - 1) = next) :
    (∀ y, (b ≤ y ∧ y ≤ n) ∨ (1 ≤ y ∧ y < a) → ∃ m, σ^[m] b = y) ∧ (∃ m, σ^[m] b = next) := by
  have rhi := arc_reach σ hhi
  by_cases ha1 : a = 1
  · refine ⟨fun y hy => rhi y (by omega) (by omega),
      reach_trans σ (rhi n hb le_rfl) ⟨1, by simpa using hn1 ha1⟩⟩
  · obtain ⟨hsn, hsa⟩ := hn2 (by omega)
    have r1 : ∃ m, σ^[m] b = 1 := reach_trans σ (rhi n hb le_rfl) ⟨1, by simpa using hsn⟩
    have rlo := arc_reach σ hlo
    refine ⟨fun y hy => hy.elim (fun h => rhi y h.1 h.2)
        (fun h => reach_trans σ r1 (rlo y h.1 (by omega))),
      reach_trans σ (reach_trans σ r1 (rlo (a - 1) (by omega) le_rfl)) ⟨1, by simpa using hsa⟩⟩

private theorem crossing_reaches_all {n a b c d : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d ≤ n) :
    let σ : Equiv.Perm ℕ := Equiv.swap a c * Equiv.swap b d * cyclePerm n
    ∀ y, 1 ≤ y → y ≤ n → ∃ m, σ^[m] a = y := by
  intro σ
  have hstep (x : ℕ) (h1 : 1 ≤ x) (h2 : x < n) (na : x + 1 ≠ a) (nb : x + 1 ≠ b)
      (nc : x + 1 ≠ c) (nd : x + 1 ≠ d) : σ x = x + 1 := by
    have hc : cyclePerm n x = x + 1 := by rw [cyclePerm_apply]; split_ifs <;> omega
    change Equiv.swap a c (Equiv.swap b d (cyclePerm n x)) = x + 1
    rw [hc]; simp only [Equiv.swap_apply_def]; split_ifs <;> omega
  have heval (x : ℕ) (hx : 1 ≤ x ∧ x ≤ n) :
      σ x = Equiv.swap a c (Equiv.swap b d (if x < n then x + 1 else 1)) := by
    change Equiv.swap a c (Equiv.swap b d (cyclePerm n x)) = _
    rw [cyclePerm_apply]; split_ifs <;> omega
  have r1 : ∀ y, a ≤ y → y ≤ b - 1 → ∃ m, σ^[m] a = y :=
    arc_reach σ fun x h1 h2 => hstep x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have r_d : ∃ m, σ^[m] a = d := reach_trans σ (r1 (b - 1) (by omega) le_rfl)
    ⟨1, by change σ (b - 1) = d; rw [heval (b - 1) (by omega)]; simp only [Equiv.swap_apply_def]; split_ifs <;> omega⟩
  have ⟨rwrap, rd_k⟩ := reach_wrap (next := c) σ ha hd
    (fun x h1 h2 => hstep x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun x h1 h2 => hstep x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun h => by rw [heval n (by omega)]; simp only [Equiv.swap_apply_def]; split_ifs <;> omega)
    (fun h => ⟨by rw [heval n (by omega)]; simp only [Equiv.swap_apply_def]; split_ifs <;> omega,
               by rw [heval (a - 1) (by omega)]; simp only [Equiv.swap_apply_def]; split_ifs <;> omega⟩)
  have r_c := reach_trans σ r_d rd_k
  have r3 : ∀ y, c ≤ y → y ≤ d - 1 → ∃ m, σ^[m] c = y :=
    arc_reach σ fun x h1 h2 => hstep x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have r_b : ∃ m, σ^[m] a = b := reach_trans σ (reach_trans σ r_c (r3 (d - 1) (by omega) le_rfl))
    ⟨1, by change σ (d - 1) = b; rw [heval (d - 1) (by omega)]; simp only [Equiv.swap_apply_def]; split_ifs <;> omega⟩
  have r2 : ∀ y, b ≤ y → y ≤ c - 1 → ∃ m, σ^[m] b = y :=
    arc_reach σ fun x h1 h2 => hstep x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  intro y hy1 hy2
  by_cases h1 : y < a ∨ d ≤ y; · exact reach_trans σ r_d (rwrap y (by omega))
  by_cases h2 : y < b; · exact r1 y (by omega) (by omega)
  by_cases h3 : y < c; · exact reach_trans σ r_b (r2 y (by omega) (by omega))
  exact reach_trans σ r_c (r3 y (by omega) (by omega))

private theorem wrong_tri_reaches_all {n a b c : ℕ}
    (ha : 1 ≤ a) (hab : a < b) (hbc : b < c) (hc : c ≤ n) :
    let σ : Equiv.Perm ℕ := Equiv.swap a b * Equiv.swap b c * cyclePerm n
    ∀ y, 1 ≤ y → y ≤ n → ∃ m, σ^[m] a = y := by
  intro σ
  have hstep (x : ℕ) (h1 : 1 ≤ x) (h2 : x < n) (na : x + 1 ≠ a) (nb : x + 1 ≠ b) (nc : x + 1 ≠ c) :
      σ x = x + 1 := by
    have hcx : cyclePerm n x = x + 1 := by rw [cyclePerm_apply]; split_ifs <;> omega
    change Equiv.swap a b (Equiv.swap b c (cyclePerm n x)) = x + 1
    rw [hcx]; simp only [Equiv.swap_apply_def]; split_ifs <;> omega
  have heval (x : ℕ) (hx : 1 ≤ x ∧ x ≤ n) :
      σ x = Equiv.swap a b (Equiv.swap b c (if x < n then x + 1 else 1)) := by
    change Equiv.swap a b (Equiv.swap b c (cyclePerm n x)) = _
    rw [cyclePerm_apply]; split_ifs <;> omega
  have r1 : ∀ y, a ≤ y → y ≤ b - 1 → ∃ m, σ^[m] a = y :=
    arc_reach σ fun x h1 h2 => hstep x (by omega) (by omega) (by omega) (by omega) (by omega)
  have r_c : ∃ m, σ^[m] a = c := reach_trans σ (r1 (b - 1) (by omega) le_rfl)
    ⟨1, by change σ (b - 1) = c; rw [heval (b - 1) (by omega)]; simp only [Equiv.swap_apply_def]; split_ifs <;> omega⟩
  have ⟨rwrap, rc_b⟩ := reach_wrap (next := b) σ ha hc
    (fun x h1 h2 => hstep x (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun x h1 h2 => hstep x (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun h => by rw [heval n (by omega)]; simp only [Equiv.swap_apply_def]; split_ifs <;> omega)
    (fun h => ⟨by rw [heval n (by omega)]; simp only [Equiv.swap_apply_def]; split_ifs <;> omega,
               by rw [heval (a - 1) (by omega)]; simp only [Equiv.swap_apply_def]; split_ifs <;> omega⟩)
  have r_b := reach_trans σ r_c rc_b
  have r2 : ∀ y, b ≤ y → y ≤ c - 1 → ∃ m, σ^[m] b = y :=
    arc_reach σ fun x h1 h2 => hstep x (by omega) (by omega) (by omega) (by omega) (by omega)
  intro y hy1 hy2
  by_cases h1 : y < a ∨ c ≤ y; · exact reach_trans σ r_c (rwrap y (by omega))
  by_cases h2 : y < b; · exact r1 y (by omega) (by omega)
  exact reach_trans σ r_b (r2 y (by omega) (by omega))

private theorem pair_not_reach {n : ℕ} {pre post : List Edge} {e1 e2 : Edge}
    (hlen : (pre ++ [e1, e2] ++ post).length = n - 1)
    (hprod : ((pre ++ [e1, e2] ++ post).map fun e => Equiv.swap e.1 e.2).prod = cyclePerm n)
    (start : ℕ) :
    ¬ (∀ y, 1 ≤ y → y ≤ n →
        ∃ m, ((Equiv.swap e1.1 e1.2 * Equiv.swap e2.1 e2.2)⁻¹ * cyclePerm n)^[m] start = y) := by
  have hconj (g : Equiv.Perm ℕ) (L : List Edge) :
      ((L.map fun e => (g e.1, g e.2)).map fun e => Equiv.swap e.1 e.2).prod =
        g * (L.map fun e => Equiv.swap e.1 e.2).prod * g⁻¹ := by
    induction L with
    | nil => simp
    | cons e t ih =>
      simp only [List.map_cons, List.prod_cons, ih]
      have hsw : Equiv.swap (g e.1) (g e.2) = g * Equiv.swap e.1 e.2 * g⁻¹ := by
        ext x; change Equiv.swap (g e.1) (g e.2) x = g (Equiv.swap e.1 e.2 (g.symm x))
        by_cases h1 : x = g e.1
        · rw [h1, Equiv.swap_apply_left, Equiv.symm_apply_apply, Equiv.swap_apply_left]
        · by_cases h2 : x = g e.2
          · rw [h2, Equiv.swap_apply_right, Equiv.symm_apply_apply, Equiv.swap_apply_right]
          · have g1 : g.symm x ≠ e.1 := fun h => h1 (by rw [← h, Equiv.apply_symm_apply])
            have g2 : g.symm x ≠ e.2 := fun h => h2 (by rw [← h, Equiv.apply_symm_apply])
            rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne g1 g2, Equiv.apply_symm_apply]
      rw [hsw]; group
  let t12 : Equiv.Perm ℕ := Equiv.swap e1.1 e1.2 * Equiv.swap e2.1 e2.2
  let M : List Edge := pre.map (fun e => (t12⁻¹ e.1, t12⁻¹ e.2)) ++ post
  have hMlen : M.length + 1 < n := by
    simp only [M, List.length_append, List.length_map]
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen; omega
  have hMprod : (M.map fun e => Equiv.swap e.1 e.2).prod = t12⁻¹ * cyclePerm n := by
    simp only [M, List.map_append, List.prod_append, hconj]
    simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one] at hprod
    rw [← hprod]
    change t12⁻¹ * (pre.map fun e => Equiv.swap e.1 e.2).prod * (t12⁻¹)⁻¹ *
      (post.map fun e => Equiv.swap e.1 e.2).prod =
      t12⁻¹ * ((pre.map fun e => Equiv.swap e.1 e.2).prod * t12 *
      (post.map fun e => Equiv.swap e.1 e.2).prod)
    group
  rw [← hMprod]; exact not_reach_all_of_transpositions hMlen

private theorem hurwitz_invariant {n : ℕ} (hn : 1 ≤ n) {t : List (BraidGroup n)}
    (ht : HurwitzOrbit n t) :
    t.length = n - 1 ∧
    t.prod = braidEval n (ascend 1 (n - 1)) ∧
    ∀ x ∈ t, ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ x = dualLiftB n i j := by
  induction ht with
  | base =>
    refine ⟨by simp [initTuple, List.length_range'], ?_, fun x hx => ?_⟩
    · have hp : ∀ lo len, ((List.range' lo len).map fun m => braidEval n (c m)).prod =
          braidEval n (ascend lo len) := fun lo len => by
        induction len generalizing lo with
        | zero => rfl
        | succ k ih => rw [List.range'_succ, List.map_cons, List.prod_cons, ih]
                       simp [ascend, List.range'_succ, braidEval_append]
      exact hp 1 (n - 1)
    · simp only [initTuple, List.mem_map, List.mem_range'_1] at hx
      obtain ⟨i, ⟨hi1, hi2⟩, rfl⟩ := hx
      exact ⟨i, i + 1, hi1, Nat.lt_succ_self i, by omega, (dualLiftB_adj n i).symm⟩
  | step _ hstep ih =>
    obtain ⟨hlen, hprod, hmem⟩ := ih
    have hinv_edges : ∀ (pre post : List (BraidGroup n)) (x y : BraidGroup n),
        (pre ++ [x, y] ++ post).length = n - 1 →
        (pre ++ [x, y] ++ post).prod = braidEval n (ascend 1 (n - 1)) →
        (∀ z ∈ pre ++ [x, y] ++ post, ∃ i j, 1 ≤ i ∧ i < j ∧ j ≤ n ∧ z = dualLiftB n i j) →
        (∃ a b, 1 ≤ a ∧ a < b ∧ b ≤ n ∧ x * y * x⁻¹ = dualLiftB n a b) ∧
        (∃ a b, 1 ≤ a ∧ a < b ∧ b ≤ n ∧ y⁻¹ * x * y = dualLiftB n a b) := by
      intro pre post x y hl hp hm
      obtain ⟨i, j, hi, hij, hj, rfl⟩ := hm x (by simp)
      obtain ⟨k, l, hk, hkl, hl', rfl⟩ := hm y (by simp)
      have extract : ∀ L : List (BraidGroup n),
          (∀ z ∈ L, ∃ a b, 1 ≤ a ∧ a < b ∧ b ≤ n ∧ z = dualLiftB n a b) →
          ∃ E : List Edge, E.length = L.length ∧
            (E.map fun e => Equiv.swap e.1 e.2).prod = (L.map (braidPerm n)).prod := fun L hL => by
        induction L with
        | nil => exact ⟨[], rfl, rfl⟩
        | cons z L' ihL =>
          obtain ⟨a, b, ha, hab, hb, rfl⟩ := hL z (by simp)
          obtain ⟨E', hEl, hEp⟩ := ihL fun w hw => hL w (List.mem_cons_of_mem _ hw)
          exact ⟨(a, b) :: E', by simp [hEl], by simp [braidPerm_dualLiftB ha hab hb, hEp]⟩
      obtain ⟨Epre, hEpreL, hEpreP⟩ := extract pre fun z hz => hm z (by simp [hz])
      obtain ⟨Epost, hEpostL, hEpostP⟩ := extract post fun z hz => hm z (by simp [hz])
      have hEL : (Epre ++ [(i, j), (k, l)] ++ Epost).length = n - 1 := by
        simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢; omega
      have hEP : ((Epre ++ [(i, j), (k, l)] ++ Epost).map fun e => Equiv.swap e.1 e.2).prod = cyclePerm n := by
        have hom_prod (L : List (BraidGroup n)) : braidPerm n L.prod = (L.map (braidPerm n)).prod := by
          induction L with | nil => exact map_one _ | cons a t ih => simp [List.prod_cons, map_mul, ih]
        have hbp := congrArg (braidPerm n) hp
        rw [braidPerm_braidEval (wordInRange_ascend (by omega) (by omega)), permOf_ascend_cycle hn, hom_prod] at hbp
        simp only [List.map_append, List.map_cons, List.map_nil, List.prod_append, List.prod_cons,
          List.prod_nil, braidPerm_dualLiftB hi hij hj, braidPerm_dualLiftB hk hkl hl'] at hbp ⊢
        rw [hEpreP, hEpostP, hbp]
      have hno := pair_not_reach hEL hEP
      -- Good disjoint / nested commuting cases
      have of_comm (hc : Commute (dualLiftB n i j) (dualLiftB n k l)) :
          (∃ a b, 1 ≤ a ∧ a < b ∧ b ≤ n ∧ dualLiftB n i j * dualLiftB n k l * (dualLiftB n i j)⁻¹ = dualLiftB n a b) ∧
          (∃ a b, 1 ≤ a ∧ a < b ∧ b ≤ n ∧ (dualLiftB n k l)⁻¹ * dualLiftB n i j * dualLiftB n k l = dualLiftB n a b) :=
        ⟨⟨k, l, hk, hkl, hl', by rw [hc.eq, mul_inv_cancel_right]⟩,
         ⟨i, j, hi, hij, hj, by rw [mul_assoc, hc.eq, inv_mul_cancel_left]⟩⟩
      by_cases h1 : j < k; · exact of_comm (dualLiftB_comm_far hi hij h1 hkl hl')
      by_cases h2 : l < i; · exact of_comm (dualLiftB_comm_far hk hkl h2 hij hj).symm
      by_cases h3 : i < k ∧ l < j; · exact of_comm (dualLiftB_comm_nested hi h3.1 hkl h3.2 hj)
      by_cases h4 : k < i ∧ j < l; · exact of_comm (dualLiftB_comm_nested hk h4.1 hij h4.2 hl').symm
      -- Good positively-oriented triangle cases
      by_cases h5 : j = k
      · subst h5; obtain ⟨hc, hb⟩ := dualLiftB_tri hi hij hkl hl'
        exact ⟨⟨i, l, hi, by omega, hl', hc⟩, ⟨i, l, hi, by omega, hl', (braid_tri_moves hc hb).1⟩⟩
      by_cases h6 : i = k ∧ l < j
      · obtain ⟨rfl, hlj⟩ := h6; obtain ⟨hc, hb⟩ := dualLiftB_tri hi hkl hlj hj
        exact ⟨⟨l, j, by omega, hlj, hj, (braid_tri_moves hc hb).2.1⟩,
               ⟨l, j, by omega, hlj, hj, (braid_tri_moves hc hb).2.2.1⟩⟩
      by_cases h7 : j = l ∧ k < i
      · obtain ⟨rfl, hki⟩ := h7; obtain ⟨hc, hb⟩ := dualLiftB_tri hk hki hij hj
        exact ⟨⟨k, i, hk, hki, by omega, (braid_tri_moves hc hb).2.2.2.1⟩,
               ⟨k, i, hk, hki, by omega, (braid_tri_moves hc hb).2.2.2.2⟩⟩
      -- Forbidden cases: equal, crossing, wrong-oriented triangle (each yields a single n-cycle)
      exfalso
      by_cases heq : i = k ∧ j = l
      · obtain ⟨rfl, rfl⟩ := heq; apply hno 1
        rw [show (Equiv.swap i j * Equiv.swap i j)⁻¹ = 1 by simp, one_mul]
        exact arc_reach (cyclePerm n) fun x h1 h2 => by rw [cyclePerm_apply]; split_ifs <;> omega
      by_cases hcr1 : i < k ∧ k < j ∧ j < l
      · apply hno i
        rw [show (Equiv.swap i j * Equiv.swap k l)⁻¹ = Equiv.swap i j * Equiv.swap k l by
          rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
          ext x; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> omega]
        exact crossing_reaches_all hi hcr1.1 hcr1.2.1 hcr1.2.2 hl'
      by_cases hcr2 : k < i ∧ i < l ∧ l < j
      · apply hno k; rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
        exact crossing_reaches_all hk hcr2.1 hcr2.2.1 hcr2.2.2 hj
      by_cases hwt1 : i = k ∧ j < l
      · obtain ⟨rfl, hjl⟩ := hwt1; apply hno i
        rw [show (Equiv.swap i j * Equiv.swap i l)⁻¹ = Equiv.swap i j * Equiv.swap j l by
          rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
          ext x; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> omega]
        exact wrong_tri_reaches_all hi hij hjl hl'
      by_cases hwt2 : j = l ∧ i < k
      · obtain ⟨rfl, hik⟩ := hwt2; apply hno i
        rw [show (Equiv.swap i j * Equiv.swap k j)⁻¹ = Equiv.swap i k * Equiv.swap k j by
          rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
          ext x; simp only [Equiv.Perm.mul_apply, Equiv.swap_apply_def]; split_ifs <;> omega]
        exact wrong_tri_reaches_all hi hik hkl hj
      by_cases hwt3 : i = l
      · subst hwt3; apply hno k; rw [mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv]
        exact wrong_tri_reaches_all hk hkl hij hj
      omega
    cases hstep with
    | fwd pre post x y =>
      obtain ⟨hnew, _⟩ := hinv_edges pre post x y hlen hprod hmem
      refine ⟨by simpa using hlen, ?_, fun z hz => ?_⟩
      · simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one] at hprod ⊢
        simpa [mul_assoc] using hprod
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with (h | h | h) | h
        · exact hmem z (by simp [h])
        · rw [h]; exact hnew
        · rw [h]; exact hmem x (by simp)
        · exact hmem z (by simp [h])
    | bwd pre post x y =>
      obtain ⟨_, hnew⟩ := hinv_edges pre post x y hlen hprod hmem
      refine ⟨by simpa using hlen, ?_, fun z hz => ?_⟩
      · simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one] at hprod ⊢
        simpa [mul_assoc] using hprod
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz
        rcases hz with (h | h | h) | h
        · exact hmem z (by simp [h])
        · rw [h]; exact hmem y (by simp)
        · rw [h]; exact hnew
        · exact hmem z (by simp [h])

/-- Uniqueness in the Hurwitz orbit: any braid in the Hurwitz orbit of `(σ₁, ..., σ_{n-1})`
    projecting to `(i j)` equals `dualLiftB n i j`. -/
theorem dualLift_unique_in_hurwitzOrbit {n : ℕ} (hn : 1 ≤ n) {t : List (BraidGroup n)}
    (ht : HurwitzOrbit n t) {x : BraidGroup n} (hx : x ∈ t)
    {i j : ℕ} (hij : i < j) (hproj : braidPerm n x = Equiv.swap i j) :
    x = dualLiftB n i j := by
  obtain ⟨_, _, hall⟩ := hurwitz_invariant hn ht
  obtain ⟨a, b, ha, hab, hb, rfl⟩ := hall x hx
  rw [braidPerm_dualLiftB ha hab hb] at hproj
  have ha_eq : Equiv.swap a b a = Equiv.swap i j a := congrArg (fun π => π a) hproj
  have hb_eq : Equiv.swap a b b = Equiv.swap i j b := congrArg (fun π => π b) hproj
  rw [Equiv.swap_apply_left, Equiv.swap_apply_def] at ha_eq
  rw [Equiv.swap_apply_right, Equiv.swap_apply_def] at hb_eq
  have : a = i ∧ b = j := by split_ifs at ha_eq hb_eq <;> omega
  rw [this.1, this.2]

/-- `obs:dual-lift`: `c = s₁⋯s_{n-1} = (1 2 ⋯ n)`, and for every `1 ≤ i < j ≤ n`, `dualLiftB n i j`
    occurs in slot `i` of a tuple in the Hurwitz orbit of `(σ₁, ..., σ_{n-1})`, is the unique
    braid in that orbit projecting to `(i j)`, and squares to `Challenge.B (i, j)`. -/
theorem obs_dual_lift {n i j : ℕ} (hi : 1 ≤ i) (hij : i < j) (hj : j ≤ n) :
    permOf (ascend 1 (n - 1)) = cyclePerm n ∧
    (∃ t, HurwitzOrbit n t ∧ t.length = n - 1 ∧ t[i - 1]? = some (dualLiftB n i j)) ∧
    braidPerm n (dualLiftB n i j) = Equiv.swap i j ∧
    (∀ t, HurwitzOrbit n t → ∀ x ∈ t, braidPerm n x = Equiv.swap i j → x = dualLiftB n i j) ∧
    dualLiftB n i j * dualLiftB n i j = braidEval n (Challenge.B (i, j)) :=
  ⟨permOf_ascend_cycle (by omega),
   dualLift_in_hurwitzOrbit hi hij hj,
   braidPerm_dualLiftB hi hij hj,
   fun _ ht _ hx hp => dualLift_unique_in_hurwitzOrbit (by omega) ht hx hij hp,
   dualLiftB_sq n i j⟩

#print axioms obs_braid_equality_words
#print axioms obs_braid_equality
#print axioms fullTwist_in_BraidGroup
#print axioms obs_minimality
#print axioms obs_dual_lift

end
end Observations

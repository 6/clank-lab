import CdTwo.Cube

/-!
The fundamental-group half of Morse theory, proved with no cited input.

Simple connectivity is expressed through labels. For a group `K`, a `K`-cocycle labels each
edge by an element of `K` so that the two ways round every square agree. A connected complex
is simply connected exactly when every cocycle, for every group, comes from a labelling of the
vertices. This is the property used below.
-/

open Finset

namespace CdTwo.CubeCx

variable {ι : Type} [LinearOrder ι] (X : CubeCx ι)

/-- `g` satisfies the square relation at `c`, a square with directions `i` and `j`: going along
`i` and then `j` gives the same as going along `j` and then `i`. -/
def SqRel {K : Type} [Group K] (g : X.Cube → K) (c : X.Cube) : Prop :=
  ∀ i j, i ≠ j → X.col c = {i, j} →
    g (X.d false j c) * g (X.d true i c) = g (X.d false i c) * g (X.d true j c)

/-- On the edges in `P`, the labels come from labels on the vertices. -/
def Trivial {K : Type} [Group K] (P : Set X.Cube) (g : X.Cube → K) : Prop :=
  ∃ p : X.Cube → K, ∀ e ∈ P, ∀ i, X.col e = {i} →
    g e = (p (X.d false i e))⁻¹ * p (X.d true i e)

/-- Every cocycle on the part `P` is trivial there. -/
def LoopFree (P : Set X.Cube) : Prop :=
  ∀ (K : Type) [Group K] (g : X.Cube → K), (∀ c ∈ P, X.SqRel g c) → X.Trivial P g

/-- The same condition for all descending links (`ε = true`) or all ascending links
(`ε = false`) at once. The vertices of the link are edges `e` of the complex, its edges are the
squares `c`, joining `d ε j c` and `d ε i c`, and its triangles are the three-dimensional
cubes. -/
def LinkLoopFree (ε : Bool) : Prop :=
  ∀ (K : Type) [Group K] (k : X.Cube → K),
    (∀ c i j l, i < j → j < l → X.col c = {i, j, l} →
      k (X.d ε i c) * k (X.d ε l c) = k (X.d ε j c)) →
    ∃ q : X.Cube → K, ∀ c i j, i < j → X.col c = {i, j} →
      k c = (q (X.d ε i c))⁻¹ * q (X.d ε j c)

/-- The full part between heights `a` and `b`. -/
def slab (a b : ℤ) : Set X.Cube := {c | a ≤ X.ht c ∧ X.top c ≤ b}

variable {X}

lemma col_pair {c : X.Cube} {i j : ι} (h : i ≠ j) (hc : X.col c = {i, j}) (ε : Bool) :
    X.col (X.d ε i c) = {j} ∧ X.col (X.d ε j c) = {i} := by
  constructor
  · rw [X.col_d ε i c (by simp [hc]), hc]; ext x; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, rfl | rfl⟩ <;> simp_all
    · rintro rfl; exact ⟨h.symm, Or.inr rfl⟩
  · rw [X.col_d ε j c (by simp [hc]), hc]; ext x; simp only [mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨h1, rfl | rfl⟩ <;> simp_all
    · rintro rfl; exact ⟨h, Or.inl rfl⟩

lemma sqRel_of_lt {K : Type} [Group K] {g : X.Cube → K} {c : X.Cube}
    (h : ∀ i j, i < j → X.col c = {i, j} →
      g (X.d false j c) * g (X.d true i c) = g (X.d false i c) * g (X.d true j c)) :
    X.SqRel g c := by
  intro i j hij hc
  rcases lt_or_gt_of_ne hij with h1 | h1
  · exact h i j h1 hc
  · exact (h j i h1 (by rw [hc, pair_comm])).symm

/-- One step up: a cocycle on the part of `P` at height at most `b` extends over the next
layer, provided that all three-dimensional cubes ending in that layer have their lower faces in
`P`. -/
lemma extend_step (hL : X.LinkLoopFree true) {P : Set X.Cube} {b : ℤ}
    (hP : ∀ c, (X.col c).card = 3 → X.top c = b + 1 → ∀ i ∈ X.col c, X.d false i c ∈ P)
    {K : Type} [Group K] (g : X.Cube → K) (hg : ∀ c ∈ P, X.top c ≤ b → X.SqRel g c) :
    ∃ g' : X.Cube → K, (∀ c ∈ P, X.top c ≤ b + 1 → X.SqRel g' c) ∧
      ∀ e, X.top e ≤ b → g' e = g e := by
  classical
  let k : X.Cube → K := fun c => if h : X.top c = b + 1 ∧ ∃ p : ι × ι, p.1 < p.2 ∧
      X.col c = {p.1, p.2} then
    (g (X.d false h.2.choose.2 c))⁻¹ * g (X.d false h.2.choose.1 c) else 1
  have pair_eq : ∀ {i j i' j' : ι}, i < j → i' < j' → ({i, j} : Finset ι) = {i', j'} →
      i' = i ∧ j' = j := by
    intro i j i' j' h h' e
    have h1 : i ∈ ({i', j'} : Finset ι) := by rw [← e]; simp
    have h2 : j ∈ ({i', j'} : Finset ι) := by rw [← e]; simp
    simp only [mem_insert, mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact absurd h (lt_irrefl _)
    · exact ⟨rfl, rfl⟩
    · exact absurd (h.trans h') (lt_irrefl _)
    · exact absurd h (lt_irrefl _)
  have hk : ∀ c i j, i < j → X.col c = {i, j} → X.top c = b + 1 →
      k c = (g (X.d false j c))⁻¹ * g (X.d false i c) := by
    intro c i j hij hc ht
    have h : X.top c = b + 1 ∧ ∃ p : ι × ι, p.1 < p.2 ∧ X.col c = {p.1, p.2} :=
      ⟨ht, (i, j), hij, hc⟩
    have hs := h.2.choose_spec
    obtain ⟨e1, e2⟩ := pair_eq hij hs.1 (hc.symm.trans hs.2)
    simp only [k, dite_eq_left h, e1, e2]
  have hk' : ∀ c, X.top c ≠ b + 1 → k c = 1 := fun c h => dite_eq_right fun h' => h h'.1
  obtain ⟨q, hq⟩ := hL K k (by
    intro c i j l hij hjl hc
    have hil := hij.trans hjl
    have mi : i ∈ X.col c := by simp [hc]
    have mj : j ∈ X.col c := by simp [hc]
    have ml : l ∈ X.col c := by simp [hc]
    have ei : ∀ ε, X.col (X.d ε i c) = {j, l} := fun ε => by
      rw [X.col_d ε i c mi, hc]; ext x
      simp only [mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1, rfl | h | h⟩ <;> simp_all
      · rintro (rfl | rfl)
        · exact ⟨hij.ne', by simp⟩
        · exact ⟨hil.ne', by simp⟩
    have ej : ∀ ε, X.col (X.d ε j c) = {i, l} := fun ε => by
      rw [X.col_d ε j c mj, hc]; ext x
      simp only [mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1, h | rfl | h⟩ <;> simp_all
      · rintro (rfl | rfl)
        · exact ⟨hij.ne, by simp⟩
        · exact ⟨hjl.ne', by simp⟩
    have el : ∀ ε, X.col (X.d ε l c) = {i, j} := fun ε => by
      rw [X.col_d ε l c ml, hc]; ext x
      simp only [mem_erase, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h1, h | h | rfl⟩ <;> simp_all
      · rintro (rfl | rfl)
        · exact ⟨hil.ne, by simp⟩
        · exact ⟨hjl.ne, by simp⟩
    by_cases ht : X.top c = b + 1
    · rw [hk _ j l hjl (ei true) (by rw [X.top_d_true mi, ht]),
        hk _ i j hij (el true) (by rw [X.top_d_true ml, ht]),
        hk _ i l hil (ej true) (by rw [X.top_d_true mj, ht])]
      have hcard : (X.col c).card = 3 := by
        rw [hc]; exact card_eq_three.mpr ⟨i, j, l, hij.ne, hil.ne, hjl.ne, rfl⟩
      have low : ∀ m ∈ X.col c, X.top (X.d false m c) ≤ b := fun m hm => by
        rw [X.top_d_false hm]; omega
      have r1 := hg _ (hP c hcard ht i mi) (low i mi) j l hjl.ne (ei false)
      have r2 := hg _ (hP c hcard ht j mj) (low j mj) i l hil.ne (ej false)
      have r3 := hg _ (hP c hcard ht l ml) (low l ml) i j hij.ne (el false)
      rw [X.d_comm false true l i c ml mi hil.ne', X.d_comm false true j i c mj mi hij.ne',
        X.d_comm false true j l c mj ml hjl.ne, X.d_comm false true i l c mi ml hil.ne,
        X.d_comm false true l j c ml mj hjl.ne', X.d_comm false true i j c mi mj hij.ne]
      rw [X.d_comm false false l i c ml mi hil.ne', X.d_comm false false j i c mj mi hij.ne'] at r1
      rw [X.d_comm false false l j c ml mj hjl.ne'] at r2
      generalize g (X.d true i (X.d false l c)) = A at *
      generalize g (X.d true i (X.d false j c)) = B at *
      generalize g (X.d true l (X.d false j c)) = C at *
      generalize g (X.d true l (X.d false i c)) = D at *
      generalize g (X.d true j (X.d false l c)) = E at *
      generalize g (X.d true j (X.d false i c)) = F at *
      generalize g (X.d false i (X.d false l c)) = u at *
      generalize g (X.d false i (X.d false j c)) = v at *
      generalize g (X.d false j (X.d false l c)) = w at *
      have hA : A = w⁻¹ * (u * E) := by rw [← r3]; group
      have hB : B = w⁻¹ * (v * C) := by rw [← r2]; group
      have hD : D = v⁻¹ * (u * F) := by rw [r1]; group
      rw [hA, hB, hD]; group
    · rw [hk' _ (by rw [X.top_d_true mi]; exact ht), hk' _ (by rw [X.top_d_true ml]; exact ht),
        hk' _ (by rw [X.top_d_true mj]; exact ht), one_mul])
  refine ⟨fun e => if X.top e ≤ b then g e else (q e)⁻¹, ?_, fun e he => ite_eq_left he⟩
  intro c h1 h2
  apply sqRel_of_lt
  intro i j hij hc
  have mi : i ∈ X.col c := by simp [hc]
  have mj : j ∈ X.col c := by simp [hc]
  have hf : ∀ m ∈ X.col c, X.top (X.d false m c) ≤ b := fun m hm => by
    rw [X.top_d_false hm]; omega
  simp only [ite_eq_left (hf i mi), ite_eq_left (hf j mj), X.top_d_true mi, X.top_d_true mj]
  by_cases ht : X.top c ≤ b
  · simp only [ite_eq_left ht]
    exact hg c h1 ht i j hij.ne hc
  · simp only [ite_eq_right ht]
    have e1 := hq c i j hij hc
    rw [hk c i j hij hc (by omega)] at e1
    have := congrArg (fun z => g (X.d false j c) * z * (q (X.d true j c))⁻¹) e1
    simp only [mul_assoc, mul_inv_cancel_left, mul_inv_cancel, mul_one] at this
    exact this.symm

/-- Extension over everything above. -/
lemma extend_up (hL : X.LinkLoopFree true) {P : Set X.Cube} {b : ℤ}
    (hP : ∀ c, (X.col c).card = 3 → b < X.top c → ∀ i ∈ X.col c, X.d false i c ∈ P)
    {K : Type} [Group K] (g : X.Cube → K) (hg : ∀ c ∈ P, X.top c ≤ b → X.SqRel g c) :
    ∃ g' : X.Cube → K, (∀ c ∈ P, X.SqRel g' c) ∧ ∀ e, X.top e ≤ b → g' e = g e := by
  have step : ∀ (n : ℕ) (f : {f : X.Cube → K // ∀ c ∈ P, X.top c ≤ b + n → X.SqRel f c}),
      ∃ f' : {f : X.Cube → K // ∀ c ∈ P, X.top c ≤ b + (n + 1 : ℕ) → X.SqRel f c},
        ∀ e, X.top e ≤ b + n → f'.1 e = f.1 e := by
    intro n f
    obtain ⟨f', h1, h2⟩ := extend_step hL (P := P) (b := b + n)
      (fun c h3 h4 => hP c h3 (by omega)) f.1 f.2
    exact ⟨⟨f', fun c hc ht => h1 c hc (by push_cast at ht; omega)⟩, h2⟩
  choose F hF using step
  let G : (n : ℕ) → {f : X.Cube → K // ∀ c ∈ P, X.top c ≤ b + n → X.SqRel f c} := fun n =>
    Nat.rec ⟨g, fun c hc ht => hg c hc (by simpa using ht)⟩ (fun n f => F n f) n
  have stable : ∀ n m : ℕ, ∀ e, X.top e ≤ b + n → (G (n + m)).1 e = (G n).1 e := by
    intro n m e he
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [← ih]
      exact hF (n + m) (G (n + m)) e (by push_cast; omega)
  refine ⟨fun e => (G (X.top e - b).toNat).1 e, ?_, ?_⟩
  · intro c hc i j hij hcol
    have mi : i ∈ X.col c := by simp [hcol]
    have mj : j ∈ X.col c := by simp [hcol]
    have val : ∀ e, X.top e ≤ X.top c →
        (G (X.top e - b).toNat).1 e = (G (X.top c - b).toNat).1 e := by
      intro e he
      obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le
        (show (X.top e - b).toNat ≤ (X.top c - b).toNat by omega)
      rw [hm]
      exact (stable _ m e (by omega)).symm
    have r := (G (X.top c - b).toNat).2 c hc (by omega) i j hij hcol
    show (G _).1 _ * (G _).1 _ = (G _).1 _ * (G _).1 _
    rw [val _ (by rw [X.top_d_false mj]; omega), val _ (by rw [X.top_d_true mi]),
      val _ (by rw [X.top_d_false mi]; omega), val _ (by rw [X.top_d_true mj])]
    exact r
  · intro e he
    have : (X.top e - b).toNat = 0 := by omega
    show (G _).1 e = g e
    rw [this]; rfl

lemma op_sqRel {K : Type} [Group K] {g : X.Cube → K} {c : X.Cube} (h : X.SqRel g c) :
    X.op.SqRel (fun e => (g e)⁻¹) c := by
  intro i j hij hc
  have := congrArg (·⁻¹) (h i j hij hc)
  simp only [mul_inv_rev] at this
  exact this.symm

/-- **The fundamental-group half of Morse theory.** If the complex is simply connected and all
ascending and descending links are, then so is every slab of height at least two. -/
theorem slab_loopFree (hX : X.LoopFree Set.univ) (hd : X.LinkLoopFree true)
    (ha : X.LinkLoopFree false) {a b : ℤ} (hab : a + 2 ≤ b) : X.LoopFree (X.slab a b) := by
  intro K _ g hg
  obtain ⟨g1, h1, h2⟩ := extend_up hd (P := {c | a ≤ X.ht c}) (b := b)
    (fun c h3 h4 i hi => by
      show a ≤ X.ht _
      rw [X.ht_bot i c hi]; unfold top at h4; rw [h3] at h4; push_cast at h4; omega)
    g (fun c hc ht => hg c ⟨hc, ht⟩)
  obtain ⟨g2, h3, h4⟩ := extend_up (X := X.op) ha (P := Set.univ) (b := -a)
    (fun _ _ _ _ _ => Set.mem_univ _) (fun e => (g1 e)⁻¹)
    (fun c _ ht => op_sqRel (h1 c (by
      have e : X.op.top c = -X.ht c := X.op_top c
      show a ≤ X.ht c
      have := e.symm.trans_le ht
      omega)))
  obtain ⟨p, hp⟩ := hX K (fun e => (g2 e)⁻¹) (fun c _ => by
    have := op_sqRel (X := X.op) (h3 c (Set.mem_univ _))
    intro i j hij hc; exact this i j hij hc)
  refine ⟨p, fun e he i hi => ?_⟩
  rw [← hp e (Set.mem_univ _) i hi]
  have e1 : g2 e = (g1 e)⁻¹ := h4 e ((X.op_top e).trans_le (neg_le_neg he.1))
  show g e = (g2 e)⁻¹
  rw [e1, inv_inv, h2 e he.2]

end CdTwo.CubeCx

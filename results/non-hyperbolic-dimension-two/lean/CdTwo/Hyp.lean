import CdTwo.Comp
import CdTwo.Flat
import CdTwo.Graph

/-!
Hyperbolic graphs and groups, the cited criterion of Genevois, and its application: the deck group of
each component of `X n` is hyperbolic.
-/

open Finset

namespace CdTwo

/-! ### Definitions -/

/-- A graph is hyperbolic: Gromov's four-point condition for the graph metric. -/
def Hyp {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ δ : ℕ, ∀ w x y z, G.dist w x + G.dist y z ≤
    max (G.dist w y + G.dist x z) (G.dist w z + G.dist x y) + δ

/-- A group is hyperbolic: it acts by automorphisms on a connected, locally finite, hyperbolic graph,
with finite vertex stabilisers and finitely many orbits of vertices. By the Švarc–Milnor lemma this is
equivalent to the definition by Cayley graphs; the equivalence is not proved here. -/
def HypGroup (G : Type) [Group G] : Prop :=
  ∃ (V : Type) (Δ : SimpleGraph V) (_ : MulAction G V), Δ.Connected ∧
    (∀ v, (Δ.neighborSet v).Finite) ∧ (∀ (g : G) (v w : V), Δ.Adj v w → Δ.Adj (g • v) (g • w)) ∧
    (∀ v : V, (MulAction.stabilizer G v : Set G).Finite) ∧
    Finite (Quotient (MulAction.orbitRel G V)) ∧ Hyp Δ

namespace CubeCx

variable {ι : Type} [LinearOrder ι] (Y : CubeCx ι)

/-- Vertices. -/
abbrev Vx := {v : Y.Cube // Y.col v = ∅}

/-- Two ends of an edge. -/
def Nb (v w : Y.Cube) : Prop := ∃ e i ε, Y.col e = {i} ∧ Y.d ε i e = v ∧ Y.d (!ε) i e = w

/-- The graph of vertices and edges. -/
def vg : SimpleGraph Y.Vx where
  Adj v w := Y.Nb v.1 w.1
  symm := ⟨by
    rintro v w ⟨e, i, ε, h, h1, h2⟩
    exact ⟨e, i, !ε, h, h2, by rw [Bool.not_not]; exact h1⟩⟩
  loopless := ⟨by
    rintro v ⟨e, i, ε, h, h1, h2⟩
    have mi : i ∈ Y.col e := by simp [h]
    have := congrArg Y.ht (h1.trans h2.symm)
    cases ε
    · rw [Bool.not_false, Y.ht_bot i e mi, Y.ht_top i e mi] at this; omega
    · rw [Bool.not_true, Y.ht_bot i e mi, Y.ht_top i e mi] at this; omega⟩

/-- A flat rectangle (Genevois, Definition 3.2): a copy of the square complex `[0,a] × [0,b]`, with
`a, b ≥ 1`, which is geodesic for the graph metric. -/
structure FlatRect (a b : ℕ) (f : ℕ → ℕ → Y.Vx) : Prop where
  one_le_a : 1 ≤ a
  one_le_b : 1 ≤ b
  sq : ∀ x < a, ∀ y < b, ∃ s i j ε δ, i ≠ j ∧ Y.col s = {i, j} ∧
    Y.d ε i (Y.d δ j s) = (f x y).1 ∧ Y.d (!ε) i (Y.d δ j s) = (f (x + 1) y).1 ∧
    Y.d ε i (Y.d (!δ) j s) = (f x (y + 1)).1 ∧ Y.d (!ε) i (Y.d (!δ) j s) = (f (x + 1) (y + 1)).1
  geo : ∀ x ≤ a, ∀ y ≤ b, ∀ x' ≤ a, ∀ y' ≤ b,
    (Y.vg.dist (f x y) (f x' y') : ℤ) = |(x : ℤ) - x'| + |(y : ℤ) - y'|

end CubeCx

/-- The conditions under which a cube complex of dimension at most three is CAT(0). -/
structure IsCAT0 (Y : CubeCx (Fin 3)) : Prop where
  ne : ∃ v, Y.col v = ∅
  conn : Y.Conn Set.univ
  loopFree : Y.LoopFree Set.univ
  flag : Flag Y.cx

/-- **Cited input I2** (Genevois, Coning-off CAT(0) cube complexes, Theorem 3.3, (ii) implies (i)). A
CAT(0) cube complex whose flat rectangles are uniformly thin is hyperbolic. Here CAT(0) is stated as the
link condition `IsCAT0`, so this also uses Bridson and Haefliger, II.5.20, I.7.50 and II.4.1. -/
def FlatInput : Prop := ∀ Y : CubeCx (Fin 3), IsCAT0 Y →
  (∃ L : ℕ, ∀ a b f, 1 ≤ a → 1 ≤ b → Y.FlatRect a b f → min a b ≤ L) → Hyp Y.vg

/-! ### The cover as a graph over the complex -/

section cov

open Cell

variable {n : ℕ}

/-- Side and label of a vertex. -/
def rd : Cell n → Bool × Lab n
  | .v σ x => (σ, x)
  | .e σ x _ => (σ, x)

lemma eq_rd {c : Cell n} (h : c.isE = false) : c = .v (rd c).1 (rd c).2 := by
  cases c with
  | v => rfl
  | e => simp [isE] at h

lemma rd_inj {c c' : Cell n} (h : c.isE = false) (h' : c'.isE = false) (e : rd c = rd c') : c = c' := by
  rw [eq_rd h, eq_rd h', e]

lemma rd_flip {c : Cell n} (h : c.isE = true) (ε : Bool) :
    (rd (c.fin (!ε))).1 = !(rd (c.fin ε)).1 := by
  cases c with
  | v => simp [isE] at h
  | e σ x y => cases ε <;> simp [fin, rd]

/-- An edge is determined by its two ends, and so is its direction. -/
lemma edge_unique {c c' : Cell n} (h : c.isE = true) (h' : c'.isE = true) (o : c.ok) (o' : c'.ok)
    {ε ε' : Bool} (h1 : rd (c.fin ε) = rd (c'.fin ε')) (h2 : rd (c.fin (!ε)) = rd (c'.fin (!ε'))) :
    ε = ε' ∧ c = c' := by
  cases c with
  | v => simp [isE] at h
  | e σ x y =>
    cases c' with
    | v => simp [isE] at h'
    | e σ' x' y' =>
      have o : Up σ x y := o
      have o' : Up σ' x' y' := o'
      cases σ <;> cases σ' <;> cases ε <;> cases ε' <;> simp [fin, rd] at h1 h2 <;>
        obtain ⟨rfl⟩ := h1 <;> obtain ⟨rfl⟩ := h2 <;> simp [Up] at o o' ⊢ <;> grind

variable (Y : CubeCx (Fin 3)) (p : Y.cx.Cover (X n))

/-- Position of a vertex of the cover. -/
def ps (v : Y.Cube) : Flat.St (Lab n) := fun i => rd ((p.f v).1 i)

variable {Y}

lemma f_col (c : Y.Cube) (i : Fin 3) : ((p.f c).1 i).isE = true ↔ i ∈ Y.col c := by
  rw [← mem_col, p.col]

lemma f_vx {v : Y.Cube} (h : Y.col v = ∅) (i : Fin 3) : ((p.f v).1 i).isE = false := by
  have := f_col p v i
  rw [h] at this; simpa using this

lemma f_d {ε : Bool} {i : Fin 3} {c : Y.Cube} (h : i ∈ Y.col c) :
    (p.f (Y.d ε i c)).1 = Function.update (p.f c).1 i (((p.f c).1 i).fin ε) :=
  congrArg Subtype.val (p.d ε i c h)

lemma step_of {e : Y.Cube} {i : Fin 3} (h : Y.col e = {i}) (ε : Bool) :
    Flat.Step i (ps Y p (Y.d ε i e)) (ps Y p (Y.d (!ε) i e)) := by
  have mi : i ∈ Y.col e := by simp [h]
  refine ⟨?_, fun j hj => ?_⟩
  · unfold ps; rw [f_d p mi, f_d p mi, Function.update_self, Function.update_self]
    exact rd_flip ((f_col p e i).mpr mi) ε
  · unfold ps; rw [f_d p mi, f_d p mi, Function.update_of_ne hj, Function.update_of_ne hj]

lemma ps_inj {v w : Y.Cube} (hv : Y.col v = ∅) (hw : Y.col w = ∅) (h : ps Y p v = ps Y p w) :
    p.f v = p.f w :=
  Subtype.ext (funext fun i => rd_inj (f_vx p hv i) (f_vx p hw i) (congrFun h i))

lemma ps_has {v : Y.Cube} (hv : Y.col v = ∅) {i : Fin 3} {τ : Bool} {z : Lab n}
    (h : (ps Y p v i) = (τ, z)) : ((p.f v).1 i).Has τ z := by
  rw [eq_rd (f_vx p hv i)]
  have h : rd ((p.f v).1 i) = (τ, z) := h
  rw [h]; exact ⟨rfl, rfl⟩

lemma ps_valid {v : Y.Cube} (hv : Y.col v = ∅) : Flat.Valid (Lab.Γ : Lab n → Lab n → Prop) (ps Y p v) :=
  fun i h0 h1 => (p.f v).2.2 i _ _ (ps_has p hv (Prod.ext h0 rfl)) (ps_has p hv (Prod.ext h1 rfl))

lemma has_fin {c : Cell n} {τ : Bool} {z : Lab n} (h : c.Has τ z) : ∃ ε, rd (c.fin ε) = (τ, z) := by
  cases c with
  | v σ x => obtain ⟨rfl, rfl⟩ := h; exact ⟨false, rfl⟩
  | e σ x y =>
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨false, rfl⟩
    · exact ⟨true, rfl⟩

/-- The graph of the cover, over the complex. -/
def cov : Flat.Cov (Lab.Γ : Lab n → Lab n → Prop) Y.Vx where
  G := Y.vg
  π v := ps Y p v.1
  val v := ps_valid p v.2
  step := by
    rintro ⟨v, hv⟩ ⟨w, hw⟩ ⟨e, i, ε, h, h1, h2⟩
    have h1 : Y.d ε i e = v := h1
    have h2 : Y.d (!ε) i e = w := h2
    subst h1 h2
    exact ⟨i, step_of p h ε⟩
  inj := by
    rintro ⟨w, hw⟩ ⟨a, ha⟩ ⟨b, hb⟩ ⟨e, i, ε, h, h1, h2⟩ ⟨e', i', ε', h', h1', h2'⟩ hab
    have h1 : Y.d ε i e = w := h1
    have h2 : Y.d (!ε) i e = a := h2
    have h1' : Y.d ε' i' e' = w := h1'
    have h2' : Y.d (!ε') i' e' = b := h2'
    have hab : ps Y p a = ps Y p b := hab
    have s1 := step_of p h ε
    have s2 := step_of p h' ε'
    rw [h1, h2] at s1
    rw [h1', h2', ← hab] at s2
    obtain rfl := s1.unique s2
    have mi : i ∈ Y.col e := by simp [h]
    have mi' : i ∈ Y.col e' := by simp [h']
    have a1 : ps Y p (Y.d ε i e) = ps Y p (Y.d ε' i e') := by rw [h1, h1']
    have a2 : ps Y p (Y.d (!ε) i e) = ps Y p (Y.d (!ε') i e') := by rw [h2, h2', hab]
    have c1 := congrFun a1 i
    have c2 := congrFun a2 i
    unfold ps at c1 c2
    rw [f_d p mi, f_d p mi', Function.update_self, Function.update_self] at c1 c2
    obtain ⟨rfl, hc⟩ := edge_unique ((f_col p e i).mpr mi) ((f_col p e' i).mpr mi')
      ((p.f e).2.1 i) ((p.f e').2.1 i) c1 c2
    have hee : p.f e = p.f e' := by
      apply Subtype.ext; funext j
      by_cases hj : j = i
      · rw [hj, hc]
      · have := congrFun (congrArg Subtype.val (congrArg p.f (h1.trans h1'.symm))) j
        rwa [f_d p mi, f_d p mi', Function.update_of_ne hj, Function.update_of_ne hj] at this
    have := p.uniq ε i e e' mi hee (h1.trans h1'.symm)
    exact Subtype.ext (h2.symm.trans ((congrArg (Y.d (!ε) i) this).trans h2'))
  sq := by
    rintro ⟨w, hw⟩ ⟨a, ha⟩ ⟨b, hb⟩ i j F ⟨e, i₁, ε, h, h1, h2⟩ ⟨e', j₁, δ, h', h1', h2'⟩ sa sb hij fa fb vF
    have h1 : Y.d ε i₁ e = w := h1
    have h2 : Y.d (!ε) i₁ e = a := h2
    have h1' : Y.d δ j₁ e' = w := h1'
    have h2' : Y.d (!δ) j₁ e' = b := h2'
    have sa : Flat.Step i (ps Y p w) (ps Y p a) := sa
    have sb : Flat.Step j (ps Y p w) (ps Y p b) := sb
    have fa : Flat.Step j (ps Y p a) F := fa
    have fb : Flat.Step i (ps Y p b) F := fb
    have s1 := step_of p h ε
    have s2 := step_of p h' δ
    rw [h1, h2] at s1
    rw [h1', h2'] at s2
    obtain rfl := s1.unique sa
    obtain rfl := s2.unique sb
    have mi : i₁ ∈ Y.col e := by simp [h]
    have mj : j₁ ∈ Y.col e' := by simp [h']
    have hji : j₁ ≠ i₁ := hij.symm
    -- cells of the vertices, in terms of the two edges
    have wi : (p.f w).1 i₁ = ((p.f e).1 i₁).fin ε := by rw [← h1, f_d p mi, Function.update_self]
    have ai : (p.f a).1 i₁ = ((p.f e).1 i₁).fin (!ε) := by rw [← h2, f_d p mi, Function.update_self]
    have wj : (p.f w).1 j₁ = ((p.f e').1 j₁).fin δ := by rw [← h1', f_d p mj, Function.update_self]
    have bj : (p.f b).1 j₁ = ((p.f e').1 j₁).fin (!δ) := by rw [← h2', f_d p mj, Function.update_self]
    have we : ∀ l, l ≠ i₁ → (p.f e).1 l = (p.f w).1 l := fun l hl => by
      rw [← h1, f_d p mi, Function.update_of_ne hl]
    have we' : ∀ l, l ≠ j₁ → (p.f e').1 l = (p.f w).1 l := fun l hl => by
      rw [← h1', f_d p mj, Function.update_of_ne hl]
    let q₀ : Fin 3 → Cell n := Function.update (p.f e).1 j₁ ((p.f e').1 j₁)
    have qi : q₀ i₁ = (p.f e).1 i₁ := Function.update_of_ne hij _ _
    have qj : q₀ j₁ = (p.f e').1 j₁ := Function.update_self _ _ _
    have qk : ∀ l, l ≠ i₁ → l ≠ j₁ → q₀ l = (p.f w).1 l := fun l h1 h2 => by
      rw [← we l h1]; exact Function.update_of_ne h2 _ _
    -- the four corners are vertices
    let cor : Bool → Bool → Flat.St (Lab n) := fun x y =>
      if x then (if y then F else ps Y p a) else (if y then ps Y p b else ps Y p w)
    have cv : ∀ x y, Flat.Valid (Lab.Γ : Lab n → Lab n → Prop) (cor x y) := by
      intro x y
      cases x <;> cases y
      · exact ps_valid p hw
      · exact ps_valid p hb
      · exact ps_valid p ha
      · exact vF
    have ci : ∀ x y, cor x y i₁ = rd (((p.f e).1 i₁).fin (if x then !ε else ε)) := by
      intro x y
      cases x <;> cases y
      · exact congrArg rd wi
      · exact (sb.2 i₁ hij).trans (congrArg rd wi)
      · exact congrArg rd ai
      · exact (fa.2 i₁ hij).trans (congrArg rd ai)
    have cj : ∀ x y, cor x y j₁ = rd (((p.f e').1 j₁).fin (if y then !δ else δ)) := by
      intro x y
      cases x <;> cases y
      · exact congrArg rd wj
      · exact congrArg rd bj
      · exact (sa.2 j₁ hji).trans (congrArg rd wj)
      · exact (fb.2 j₁ hji).trans (congrArg rd bj)
    have ck : ∀ x y l, l ≠ i₁ → l ≠ j₁ → cor x y l = rd ((p.f w).1 l) := by
      intro x y l h1 h2
      cases x <;> cases y
      · rfl
      · exact sb.2 l h2
      · exact sa.2 l h1
      · exact (fa.2 l h2).trans (sa.2 l h1)
    have pick : ∀ (c : Cell n) (θ : Bool) (τ : Bool) (z : Lab n), c.Has τ z →
        ∃ x : Bool, rd (c.fin (if x then !θ else θ)) = (τ, z) := by
      intro c θ τ z hc
      obtain ⟨ε', h'⟩ := has_fin hc
      refine ⟨ε' != θ, ?_⟩
      rw [← h']; congr 2; cases ε' <;> cases θ <;> rfl
    have fixed : ∀ l, l ≠ i₁ → l ≠ j₁ → ∀ τ z, (q₀ l).Has τ z → ∀ x y, cor x y l = (τ, z) := by
      intro l h1 h2 τ z hl x y
      rw [ck x y l h1 h2]
      rw [qk l h1 h2, eq_rd (f_vx p hw l)] at hl
      exact Prod.ext hl.1 hl.2.symm
    have look : ∀ l l' τ τ' z z', l ≠ l' → (q₀ l).Has τ z → (q₀ l').Has τ' z' →
        ∃ x y, cor x y l = (τ, z) ∧ cor x y l' = (τ', z') := by
      intro l l' τ τ' z z' hne hl hl'
      have A : ∀ τ z, (q₀ i₁).Has τ z → ∃ x, ∀ y, cor x y i₁ = (τ, z) := fun τ z h => by
        rw [qi] at h; obtain ⟨x, hx⟩ := pick _ ε τ z h; exact ⟨x, fun y => (ci x y).trans hx⟩
      have C : ∀ τ z, (q₀ j₁).Has τ z → ∃ y, ∀ x, cor x y j₁ = (τ, z) := fun τ z h => by
        rw [qj] at h; obtain ⟨y, hy⟩ := pick _ δ τ z h; exact ⟨y, fun x => (cj x y).trans hy⟩
      by_cases a1 : l = i₁
      · subst a1
        obtain ⟨x, hx⟩ := A τ z hl
        by_cases a2 : l' = j₁
        · subst a2; obtain ⟨y, hy⟩ := C τ' z' hl'; exact ⟨x, y, hx y, hy x⟩
        · exact ⟨x, false, hx _, fixed l' hne.symm a2 _ _ hl' _ _⟩
      · by_cases a2 : l = j₁
        · subst a2
          obtain ⟨y, hy⟩ := C τ z hl
          by_cases a3 : l' = i₁
          · subst a3; obtain ⟨x, hx⟩ := A τ' z' hl'; exact ⟨x, y, hy x, hx y⟩
          · exact ⟨false, y, hy _, fixed l' a3 hne.symm _ _ hl' _ _⟩
        · by_cases a3 : l' = i₁
          · subst a3; obtain ⟨x, hx⟩ := A τ' z' hl'
            exact ⟨x, false, fixed l a1 a2 _ _ hl _ _, hx _⟩
          · by_cases a4 : l' = j₁
            · subst a4; obtain ⟨y, hy⟩ := C τ' z' hl'
              exact ⟨false, y, fixed l a1 a2 _ _ hl _ _, hy _⟩
            · exact ⟨false, false, fixed l a1 a2 _ _ hl _ _, fixed l' a3 a4 _ _ hl' _ _⟩
    let q : (X n).Cube := ⟨q₀, fun l => by
        by_cases a2 : l = j₁
        · subst a2; rw [qj]; exact (p.f e').2.1 l
        · show (Function.update (p.f e).1 j₁ ((p.f e').1 j₁) l).ok
          rw [Function.update_of_ne a2]; exact (p.f e).2.1 l,
      fun l x y hx hy => by
        have hne : ∀ l : Fin 3, l ≠ l + 1 := by decide
        obtain ⟨u, u', g1, g2⟩ := look l (l + 1) _ _ x y (hne l) hx hy
        have := cv u u' l (by rw [g1]) (by rw [g2])
        rwa [g1, g2] at this⟩
    have hqe : p.f e = (X n).d δ j₁ q := by
      apply Subtype.ext; funext l
      show _ = Function.update q₀ j₁ ((q₀ j₁).fin δ) l
      by_cases a2 : l = j₁
      · subst a2; rw [Function.update_self, qj, ← wj]; exact we l hji
      · rw [Function.update_of_ne a2]; exact (Function.update_of_ne a2 _ _).symm
    have mjq : j₁ ∈ (X n).col q := by
      rw [mem_col]; show (q₀ j₁).isE = true; rw [qj]; exact (f_col p e' j₁).mpr mj
    obtain ⟨s, hs, hse⟩ := p.lift δ j₁ q e mjq hqe
    have hse : Y.d δ j₁ s = e := hse
    have cs : ∀ l, l ∈ Y.col s ↔ (q₀ l).isE = true := fun l => by rw [← f_col p s l, hs]
    have mis : i₁ ∈ Y.col s := by rw [cs, qi]; exact (f_col p e i₁).mpr mi
    have mjs : j₁ ∈ Y.col s := by rw [cs, qj]; exact (f_col p e' j₁).mpr mj
    have hcol : Y.col s = {i₁, j₁} := by
      ext l; rw [cs, mem_insert, mem_singleton]
      constructor
      · intro hl; by_contra hn; push Not at hn
        rw [qk l hn.1 hn.2, f_vx p hw l] at hl; exact absurd hl (by simp)
      · rintro (rfl | rfl)
        · exact (cs _).mp mis
        · exact (cs _).mp mjs
    -- the other edge at `w`
    have hse' : Y.d ε i₁ s = e' := by
      have mj' : j₁ ∈ Y.col (Y.d ε i₁ s) := by
        rw [Y.col_d _ _ _ mis]; exact mem_erase.mpr ⟨hji, mjs⟩
      refine p.uniq δ j₁ _ _ mj' ?_ ?_
      · apply Subtype.ext; funext l
        rw [f_d p mis, hs]
        show Function.update q₀ i₁ ((q₀ i₁).fin ε) l = _
        by_cases a1 : l = i₁
        · subst a1; rw [Function.update_self, qi, ← wi]; exact (we' l hij).symm
        · rw [Function.update_of_ne a1]
          by_cases a2 : l = j₁
          · subst a2; exact qj
          · rw [qk l a1 a2, we' l a2]
      · show Y.d δ j₁ (Y.d ε i₁ s) = Y.d δ j₁ e'
        rw [Y.d_comm _ _ _ _ _ mjs mis hji, hse, h1, h1']
    have pf := fun θ => CubeCx.col_pair (X := Y) hij hcol θ
    have cc : Y.col (Y.d (!ε) i₁ (Y.d (!δ) j₁ s)) = ∅ := by
      rw [Y.col_d _ _ _ (by rw [(pf _).2]; simp), (pf _).2]; simp
    refine ⟨⟨_, cc⟩, ⟨Y.d (!ε) i₁ s, j₁, δ, (pf _).1, ?_, ?_⟩,
      ⟨Y.d (!δ) j₁ s, i₁, ε, (pf _).2, ?_, rfl⟩, ?_⟩
    · show _ = a; rw [Y.d_comm _ _ _ _ _ mjs mis hji, hse, h2]
    · show _ = Y.d (!ε) i₁ (Y.d (!δ) j₁ s); rw [Y.d_comm _ _ _ _ _ mjs mis hji]
    · show _ = b; rw [Y.d_comm _ _ _ _ _ mis mjs hij, hse', h2']
    · funext l
      show rd ((p.f (Y.d (!ε) i₁ (Y.d (!δ) j₁ s))).1 l) = F l
      have m2 : i₁ ∈ Y.col (Y.d (!δ) j₁ s) := by rw [(pf _).2]; simp
      rw [f_d p m2, f_d p mjs, hs]
      show rd (Function.update (Function.update q₀ j₁ _) i₁ _ l) = F l
      by_cases a1 : l = i₁
      · subst a1
        rw [Function.update_self, Function.update_of_ne hij]
        show rd ((q₀ l).fin _) = _
        rw [qi]; exact (ci true true).symm
      · rw [Function.update_of_ne a1]
        by_cases a2 : l = j₁
        · subst a2; rw [Function.update_self]
          show rd ((q₀ l).fin _) = _
          rw [qj]; exact (cj true true).symm
        · rw [Function.update_of_ne a2, qk l a1 a2]; exact (ck true true l a1 a2).symm

include p in
/-- Flat rectangles in a covering of `X n` are thin. -/
theorem thin (hn : 2 ^ 64 < n) {a b : ℕ} {f : ℕ → ℕ → Y.Vx} (R : Y.FlatRect a b f) : min a b ≤ 4 := by
  have : (cov p).Rect a b f := by
    refine ⟨fun x hx y hy => ?_, fun w => ?_⟩
    · obtain ⟨s, i, j, ε, δ, hij, hs, h1, h2, h3, h4⟩ := R.sq x hx y hy
      have mi : i ∈ Y.col s := by simp [hs]
      have mj : j ∈ Y.col s := by simp [hs]
      have pf := fun θ => CubeCx.col_pair (X := Y) hij hs θ
      have mk : ∀ (u v : Y.Vx) (e : Y.Cube) (k : Fin 3) (θ : Bool), Y.col e = {k} →
          Y.d θ k e = u.1 → Y.d (!θ) k e = v.1 → (cov p).Edge k u v := by
        intro u v e k θ he hu hv
        refine ⟨⟨e, k, θ, he, hu, hv⟩, ?_⟩
        have := step_of p he θ
        rwa [hu, hv] at this
      refine ⟨i, j, hij, mk _ _ _ i ε (pf δ).2 h1 h2, mk _ _ (Y.d ε i s) j δ (pf ε).1 ?_ ?_,
        mk _ _ (Y.d (!ε) i s) j δ (pf (!ε)).1 ?_ ?_, mk _ _ _ i ε (pf (!δ)).2 h3 h4⟩
      · rw [Y.d_comm _ _ _ _ _ mj mi hij.symm]; exact h1
      · rw [Y.d_comm _ _ _ _ _ mj mi hij.symm]; exact h3
      · rw [Y.d_comm _ _ _ _ _ mj mi hij.symm]; exact h2
      · rw [Y.d_comm _ _ _ _ _ mj mi hij.symm]; exact h4
    · have h1 := R.geo 0 (Nat.zero_le _) 0 (Nat.zero_le _) a le_rfl b le_rfl
      have h2 : Y.vg.dist (f 0 0) (f a b) ≤ w.length := SimpleGraph.dist_le w
      have : (Y.vg.dist (f 0 0) (f a b) : ℤ) = a + b := by rw [h1]; simp
      omega
  have := this.thin (Lab.sqFree hn)
  omega

end cov

/-! ### The deck group is hyperbolic -/

namespace Based

variable {Z : Cx (Fin 3)} (B : Based Z)

noncomputable instance : MulAction B.H B.U.Vx where
  smul a v := ⟨a • v.1, v.2⟩
  one_smul v := Subtype.ext (one_smul B.H v.1)
  mul_smul a b v := Subtype.ext (mul_smul a b v.1)

lemma isCAT0 (hf : Flag Z) : IsCAT0 B.U :=
  ⟨⟨(B.b, 1), B.b_col⟩, B.conn, B.loopFree, hf.pull B.proj⟩

/-- The deck group of a component is hyperbolic. -/
theorem hypGroup (I2 : FlatInput) {n : ℕ} (hn : 2 ^ 64 < n) [Finite Z.Cube] (p : Z.Cover (X n))
    (hf : Flag Z) : HypGroup B.H := by
  have hv : B.U.Vx := ⟨(B.b, 1), B.b_col⟩
  refine ⟨B.U.Vx, B.U.vg, inferInstance, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : Nonempty B.U.Vx := ⟨hv⟩
    refine ⟨fun v w => ?_⟩
    have := B.conn (fun u => ∀ hu : B.U.col u = ∅, B.U.vg.Reachable v ⟨u, hu⟩) (by
      intro e _ i he
      have e0 := CubeCx.col_edge (X := B.U) he
      have adj : B.U.vg.Adj ⟨_, e0 false⟩ ⟨_, e0 true⟩ := ⟨e, i, false, he, rfl, rfl⟩
      exact ⟨fun h _ => (h (e0 false)).trans adj.reachable,
        fun h _ => (h (e0 true)).trans adj.symm.reachable⟩) v.1 trivial w.1 trivial v.2 w.2
      (fun _ => .refl _)
    exact this w.2
  · rintro ⟨⟨c, k⟩, hc⟩
    refine Set.Finite.of_finite_image (f := Subtype.val) ?_ Subtype.val_injective.injOn
    refine (Set.finite_range fun z : Z.Cube × Fin 3 × Bool =>
      ((Z.d z.2.2 z.2.1 z.1, if z.2.2 then k * B.g (B.le z.2.1 z.1) else
        k * (B.g (B.le z.2.1 z.1))⁻¹) : B.U.Cube)).subset ?_
    rintro _ ⟨w, ⟨⟨e, l⟩, i, ε, he, h1, h2⟩, rfl⟩
    refine ⟨(e, i, !ε), ?_⟩
    have h1 : (Z.d ε i e, if ε then l * B.g (B.le i e) else l) = (c, k) := h1
    have h1 := congrArg Prod.snd h1
    rw [← h2]
    refine Prod.ext rfl ?_
    cases ε
    · have h1 : l = k := h1
      show k * _ = l * _; rw [h1]
    · have h1 : l * B.g (B.le i e) = k := h1
      show k * _ = l; rw [← h1]; group
  · rintro a ⟨v, hv⟩ ⟨w, hw⟩ ⟨⟨e, l⟩, i, ε, he, h1, h2⟩
    have key : ∀ θ, B.U.d θ i (e, a * l) = a • B.U.d θ i (e, l) := fun θ => by
      refine Prod.ext rfl ?_
      cases θ
      · rfl
      · exact mul_assoc _ _ _
    exact ⟨(e, a * l), i, ε, he, by rw [key, h1]; rfl, by rw [key, h2]; rfl⟩
  · rintro ⟨⟨c, k⟩, hc⟩
    refine (Set.finite_singleton 1).subset fun a ha => ?_
    have ha := congrArg (fun v : B.U.Vx => v.1.2) (MulAction.mem_stabilizer_iff.mp ha)
    have ha : a * k = k := ha
    exact mul_eq_right.mp ha
  · refine Finite.of_surjective (α := {c : Z.Cube // Z.col c = ∅})
      (fun c => Quotient.mk _ (⟨(c.1, 1), c.2⟩ : B.U.Vx)) ?_
    rintro ⟨⟨⟨c, k⟩, hc⟩⟩
    refine ⟨⟨c, hc⟩, Quotient.sound (MulAction.orbitRel_apply.mpr ⟨k⁻¹, ?_⟩)⟩
    exact Subtype.ext (Prod.ext rfl (inv_mul_cancel k))
  · refine I2 _ (B.isCAT0 hf) ⟨4, fun a b f _ _ R => ?_⟩
    exact thin ({ f := fun c => p.f (B.proj.f c)
                  col := fun c => (p.col _).trans (B.proj.col c)
                  d := fun ε i c h => by
                    rw [B.proj.d ε i c h]; exact p.d ε i _ (by rw [B.proj.col]; exact h)
                  lift := fun ε i c c' h h' => by
                    obtain ⟨u, h1, h2⟩ := p.lift ε i c _ h h'
                    obtain ⟨u', h3, h4⟩ := B.proj.lift ε i u c' (by rw [← p.col, h1]; exact h) h2.symm
                    exact ⟨u', by rw [h3, h1], h4⟩
                  uniq := fun ε i c c' h h1 h2 => by
                    refine B.proj.uniq ε i c c' h ?_ h2
                    refine p.uniq ε i _ _ (by rw [B.proj.col]; exact h) h1 ?_
                    rw [← B.proj.d ε i c h, ← B.proj.d ε i c' (by
                      rw [← B.proj.col, ← p.col, ← h1, p.col, B.proj.col]; exact h), h2] } :
      B.U.cx.Cover (X n)) hn R

end Based
end CdTwo

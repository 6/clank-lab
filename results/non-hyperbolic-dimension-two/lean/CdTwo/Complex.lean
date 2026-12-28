import CdTwo.Cone
import CdTwo.Graph

/-!
The complex `X` and its links.

A cube has a cell in each of three coordinates: a vertex `(side, label)` or an edge of the graph
`T` with its lower end first. The condition `VC` says that a left label in coordinate `i` and a
right label in coordinate `i + 1` are joined in `Γ`. For cells that are edges this is asked of
both ends, so `VC` holds for a cube exactly when it holds for all its corners: `X` is the full
subcomplex on the kept vertices.
-/

open Finset

namespace CdTwo

open Lab

variable {n : ℕ}

/-- Edges of `T` from a vertex on side `σ` (`false` is `A`) with label `x` up to the other side. -/
def Up : Bool → Lab n → Lab n → Prop
  | false, x, y => x.r = y.r ∧ x.a = y.a
  | true, x, y => x.r = !y.r ∧ x.b = y.b

/-- A cell in one coordinate: a vertex, or an edge from `(σ, x)` up to `(!σ, y)`. -/
inductive Cell (n : ℕ)
  | v (σ : Bool) (x : Lab n)
  | e (σ : Bool) (x y : Lab n)
  deriving DecidableEq

namespace Cell

/-- The edges are edges of `T`. -/
def ok : Cell n → Prop
  | v _ _ => True
  | e σ x y => Up σ x y

/-- Is it an edge? -/
def isE : Cell n → Bool
  | v _ _ => false
  | e _ _ _ => true

/-- The lower (`false`) or upper (`true`) end. -/
def fin (ε : Bool) : Cell n → Cell n
  | v σ x => v σ x
  | e σ x y => if ε then v (!σ) y else v σ x

/-- The cell has the vertex `(τ, z)`. -/
def Has : Cell n → Bool → Lab n → Prop
  | v σ x, τ, z => σ = τ ∧ z = x
  | e σ x y, τ, z => (σ = τ ∧ z = x) ∨ ((!σ) = τ ∧ z = y)

lemma fin_ok (ε : Bool) (c : Cell n) : (c.fin ε).ok := by
  cases c <;> cases ε <;> trivial

lemma fin_isE (ε : Bool) (c : Cell n) : (c.fin ε).isE = false := by
  cases c <;> cases ε <;> rfl

lemma fin_fin (ε δ : Bool) (c : Cell n) : (c.fin δ).fin ε = c.fin δ := by
  cases c <;> cases δ <;> rfl

lemma Has.of_fin {ε : Bool} {c : Cell n} {τ : Bool} {z : Lab n} (h : (c.fin ε).Has τ z) :
    c.Has τ z := by
  cases c with
  | v σ x => exact h
  | e σ x y =>
    cases ε
    · exact .inl h
    · exact .inr h

end Cell

open Cell

/-- The condition between coordinates `i` and `i + 1`. -/
def VV (c c' : Cell n) : Prop := ∀ x y, c.Has false x → c'.Has true y → Γ x y

/-- The condition on a cube. -/
def VC (c : Fin 3 → Cell n) : Prop := ∀ i, VV (c i) (c (i + 1))

lemma VV.mono {c c' d d' : Cell n} (h : VV c c') (h1 : ∀ z, d.Has false z → c.Has false z)
    (h2 : ∀ z, d'.Has true z → c'.Has true z) : VV d d' :=
  fun x y hx hy => h x y (h1 x hx) (h2 y hy)

lemma VC.fin {c : Fin 3 → Cell n} (h : VC c) (ε : Bool) (i : Fin 3) :
    VC (Function.update c i ((c i).fin ε)) := by
  have m : ∀ j τ z, (Function.update c i ((c i).fin ε) j).Has τ z → (c j).Has τ z := by
    intro j τ z hj
    by_cases e : j = i
    · subst e; rw [Function.update_self] at hj; exact hj.of_fin
    · rwa [Function.update_of_ne e] at hj
  exact fun j => (h j).mono (m j false) (m (j + 1) true)

/-- **The complex.** -/
@[reducible] def X (n : ℕ) : Cx (Fin 3) where
  Cube := {c : Fin 3 → Cell n // (∀ i, (c i).ok) ∧ VC c}
  col c := univ.filter fun i => (c.1 i).isE = true
  d ε i c := ⟨Function.update c.1 i ((c.1 i).fin ε), by
    refine ⟨fun j => ?_, c.2.2.fin ε i⟩
    by_cases e : j = i
    · subst e; rw [Function.update_self]; exact fin_ok _ _
    · rw [Function.update_of_ne e]; exact c.2.1 j⟩
  col_d ε i c _ := by
    ext j
    by_cases e : j = i
    · subst e; simp [fin_isE]
    · simp [e]
  d_comm ε δ i j c _ _ hij := by
    apply Subtype.ext
    simp only [Function.update_of_ne hij, Function.update_of_ne hij.symm]
    exact Function.update_comm hij.symm _ _ _

/-! ### Directions at a corner

At a corner `w` of kind `ε`, a direction in coordinate `i` is given by the label `l` of the other
end of an edge of `T`. -/

/-- The edge whose end of kind `ε` is `(σ, l)`, and whose other end is `(!σ, l')`. -/
def mk (ε σ : Bool) (l l' : Lab n) : Cell n := if ε then .e (!σ) l' l else .e σ l l'

/-- Adjacency in `T` for `mk`. -/
def Adj (ε σ : Bool) (l l' : Lab n) : Prop := (mk ε σ l l').ok

/-- The label of the end of the other kind. -/
def nl (ε : Bool) : Cell n → Lab n
  | .v _ x => x
  | .e _ x y => if ε then x else y

lemma mk_has (ε σ τ : Bool) (l l' z : Lab n) :
    (mk ε σ l l').Has τ z ↔ (σ = τ ∧ z = l) ∨ ((!σ) = τ ∧ z = l') := by
  cases ε <;> cases σ <;> cases τ <;> simp [mk, Has]

lemma mk_isE (ε σ : Bool) (l l' : Lab n) : (mk ε σ l l').isE = true := by cases ε <;> rfl

lemma mk_fin (ε σ : Bool) (l l' : Lab n) : (mk ε σ l l').fin ε = .v σ l := by
  cases ε <;> simp [mk, fin]

lemma mk_nl (ε σ : Bool) (l l' : Lab n) : nl ε (mk ε σ l l') = l' := by cases ε <;> rfl

lemma eq_mk {ε σ : Bool} {l : Lab n} {c : Cell n} (h : c.isE = true) (h' : c.fin ε = .v σ l) :
    c = mk ε σ l (nl ε c) := by
  cases c with
  | v => simp [isE] at h
  | e σ' x y => cases ε <;> simp [fin] at h' <;> obtain ⟨rfl, rfl⟩ := h' <;> simp [mk, nl]

/-- The vertex cells of a corner. -/
def vt (w : Fin 3 → Bool × Lab n) : Fin 3 → Cell n := fun i => .v (w i).1 (w i).2

/-- The edge cell in coordinate `i` with new label `l`. -/
def dc (ε : Bool) (w : Fin 3 → Bool × Lab n) (i : Fin 3) (l : Lab n) : Cell n :=
  mk ε (w i).1 (w i).2 l

/-- `l` is a direction in coordinate `i`. -/
def Dir (ε : Bool) (w : Fin 3 → Bool × Lab n) (i : Fin 3) (l : Lab n) : Prop :=
  (dc ε w i l).ok ∧ VC (Function.update (vt w) i (dc ε w i l))

/-- Two directions span a square. -/
def Com (ε : Bool) (w : Fin 3 → Bool × Lab n) (i : Fin 3) (l : Lab n) (j : Fin 3) (m : Lab n) :
    Prop :=
  VC (Function.update (Function.update (vt w) i (dc ε w i l)) j (dc ε w j m))

lemma Com.symm {ε : Bool} {w : Fin 3 → Bool × Lab n} {i j : Fin 3} {l m : Lab n} (hij : i ≠ j)
    (h : Com ε w i l j m) : Com ε w j m i l := by
  unfold Com; rw [Function.update_comm hij.symm]; exact h

/-- A rooted link: ranks, parents and a root for the directions at a corner. -/
structure RL (ε : Bool) (w : Fin 3 → Bool × Lab n) where
  o : Fin 3
  lo : Lab n
  ρ : Fin 3 → Lab n → ℕ
  pc : Fin 3 → Lab n → Fin 3
  pl : Fin 3 → Lab n → Lab n
  r0 : Dir ε w o lo
  b : ∀ i l, Dir ε w i l → ρ i l = 0 → (i = o ∧ l = lo) ∨ (i ≠ o ∧ Com ε w i l o lo)
  c : ∀ i l, Dir ε w i l → ρ i l ≠ 0 → Dir ε w (pc i l) (pl i l) ∧ pc i l ≠ i ∧
    Com ε w i l (pc i l) (pl i l) ∧ ρ (pc i l) (pl i l) < ρ i l
  ρ0 : ρ o lo = 0
  d : ∀ i l j m, Dir ε w i l → Dir ε w j m → i ≠ j → Com ε w i l j m → ρ i l ≠ 0 →
    ρ j m ≤ ρ i l → ρ j m < ρ i l ∧
      ((j = pc i l ∧ m = pl i l) ∨ (j ≠ pc i l ∧ Com ε w j m (pc i l) (pl i l)))

/-! ### Every corner has a rooted link -/

lemma k21 (k : Fin 3) : k + 2 + 1 = k := by revert k; decide

lemma cases3 (k i : Fin 3) : i = k ∨ i = k + 1 ∨ i = k + 2 := by revert i k; decide

lemma upd (k : Fin 3) (c : Fin 3 → Cell n) :
    VC c ↔ VV (c k) (c (k + 1)) ∧ VV (c (k + 1)) (c (k + 2)) ∧ VV (c (k + 2)) (c k) := by
  constructor
  · intro h
    refine ⟨h k, ?_, ?_⟩
    · have := h (k + 1); rwa [add_assoc] at this
    · have := h (k + 2)
      rwa [k21] at this
  · rintro ⟨h1, h2, h3⟩ i
    rcases cases3 k i with rfl | rfl | rfl
    · exact h1
    · rw [add_assoc]; exact h2
    · rw [k21]; exact h3

lemma vv_v (σ τ : Bool) (x y : Lab n) :
    VV (.v σ x) (.v τ y) ↔ (σ = false → τ = true → Γ x y) := by
  simp only [VV, Has]
  constructor
  · intro h a b; exact h x y ⟨a, rfl⟩ ⟨b, rfl⟩
  · rintro h _ _ ⟨a, rfl⟩ ⟨b, rfl⟩; exact h a b

lemma vv_m (ε σ τ : Bool) (x x' y : Lab n) :
    VV (mk ε σ x x') (.v τ y) ↔ (τ = true → Γ (if σ then x' else x) y) := by
  simp only [VV, mk_has]; simp only [Has]
  cases σ <;> simp
  all_goals
    constructor
    · intro h a; exact h _ _ rfl a rfl
    · rintro h _ _ rfl a rfl; exact h a

lemma vv_v' (ε σ τ : Bool) (x y y' : Lab n) :
    VV (.v σ x) (mk ε τ y y') ↔ (σ = false → Γ x (if τ then y else y')) := by
  simp only [VV, mk_has]; simp only [Has]
  cases τ <;> simp
  all_goals
    constructor
    · intro h a; exact h _ _ a rfl rfl
    · rintro h _ _ a rfl rfl; exact h a

lemma vv_mm (ε σ τ : Bool) (x x' y y' : Lab n) :
    VV (mk ε σ x x') (mk ε τ y y') ↔ Γ (if σ then x' else x) (if τ then y else y') := by
  simp only [VV, mk_has]
  cases σ <;> cases τ <;> simp

lemma k3 (k : Fin 3) : k ≠ k + 1 ∧ k ≠ k + 2 ∧ k + 1 ≠ k ∧ k + 1 ≠ k + 2 ∧ k + 2 ≠ k ∧
    k + 2 ≠ k + 1 := by revert k; decide

/-- A cone: one coordinate has a single direction, and all directions are compatible. -/
def RL.cone {ε : Bool} {w : Fin 3 → Bool × Lab n} (o : Fin 3) (lo : Lab n) (h : Dir ε w o lo)
    (hu : ∀ l, Dir ε w o l → l = lo) (hc : ∀ i l, i ≠ o → Dir ε w i l → Com ε w i l o lo) :
    RL ε w where
  o := o
  lo := lo
  ρ _ _ := 0
  pc _ _ := o
  pl _ _ := lo
  r0 := h
  b i l hd _ := by
    by_cases e : i = o
    · subst e; exact .inl ⟨rfl, hu l hd⟩
    · exact .inr ⟨e, hc i l e hd⟩
  c _ _ _ h := absurd rfl h
  ρ0 := rfl
  d _ _ _ _ _ _ _ _ h := absurd rfl h

/-- Among three bits, two cyclically consecutive ones agree. -/
lemma pig (f : Fin 3 → Bool) : ∃ i, f i = f (i + 1) := by
  revert f; decide

/-- At a corner with all coordinates on one side, all directions are compatible. -/
lemma com_pure {ε σ : Bool} {w : Fin 3 → Bool × Lab n} (hw : ∀ i, (w i).1 = σ) {i j : Fin 3}
    {l m : Lab n} (hij : i ≠ j) (h1 : Dir ε w i l) (h2 : Dir ε w j m) : Com ε w i l j m := by
  have main : ∀ {i j : Fin 3} {l m : Lab n}, j = i + 1 → Dir ε w i l → Dir ε w j m →
      Com ε w i l j m := by
    rintro i _ l m rfl h1 h2
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := k3 i
    have h1 := (upd i _).mp h1.2
    have h2 := (upd i _).mp h2.2
    refine (upd i _).mpr ?_
    simp only [Function.update_self, Function.update_of_ne a1, Function.update_of_ne a3,
      Function.update_of_ne a5, Function.update_of_ne a6, vt, dc, vv_v, vv_m, vv_v', vv_mm,
      hw] at h1 h2 ⊢
    cases σ <;> simp_all
  rcases cases3 i j with e | e | e
  · exact absurd e.symm hij
  · exact main e h1 h2
  · exact (main (by rw [e, k21]) h2 h1).symm hij.symm

/-- Pure corners. -/
lemma rl_pure (ε σ : Bool) (w : Fin 3 → Bool × Lab n) (hw : ∀ i, (w i).1 = σ) :
    Nonempty (RL ε w) := by
  suffices h : ∃ o lo, Dir ε w o lo ∧ ∀ l, Dir ε w o l → l = lo by
    obtain ⟨o, lo, h1, h2⟩ := h
    exact ⟨RL.cone o lo h1 h2 fun i l hi hd => com_pure hw hi hd h1⟩
  -- directions, written out
  have dA : σ = false → ∀ i l, Dir ε w (i + 1) l ↔ Adj ε false (w (i + 1)).2 l ∧ Γ (w i).2 l := by
    intro hσ i l
    subst hσ
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := k3 i
    unfold Dir; rw [upd i]
    simp [Function.update_self, a1, a6, vt, dc, vv_v, vv_m, vv_v', hw, Adj]
  have dB : σ = true → ∀ i l, Dir ε w i l ↔ Adj ε true (w i).2 l ∧ Γ l (w (i + 1)).2 := by
    intro hσ i l
    subst hσ
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := k3 i
    unfold Dir; rw [upd i]
    simp [Function.update_self, a3, a5, vt, dc, vv_v, vv_m, vv_v', hw, Adj]
  cases σ
  · cases ε
    · obtain ⟨i, hi⟩ := pig fun i => (w i).2.a
      refine ⟨i + 1, nb₁ (w i).2 (w (i + 1)).2.r, ?_, fun l hl => ?_⟩
      · rw [dA rfl]
        have := (nb₁_iff (w i).2 (nb₁ (w i).2 (w (i + 1)).2.r)).mpr rfl
        exact ⟨⟨rfl, hi.symm⟩, this.1⟩
      · obtain ⟨⟨h1, h2⟩, h3⟩ := (dA rfl i l).mp hl
        rw [h1]; exact (nb₁_iff _ _).mp ⟨h3, h2.symm.trans hi.symm⟩
    · obtain ⟨i, hi⟩ := pig fun i => (w i).2.b
      refine ⟨i + 1, nb₂ (w i).2 (!(w (i + 1)).2.r), ?_, fun l hl => ?_⟩
      · rw [dA rfl]
        have := (nb₂_iff (w i).2 (nb₂ (w i).2 (!(w (i + 1)).2.r))).mpr rfl
        exact ⟨⟨rfl, hi⟩, this.1⟩
      · obtain ⟨⟨h1, h2⟩, h3⟩ := (dA rfl i l).mp hl
        rw [← h1]; exact (nb₂_iff _ _).mp ⟨h3, h2.trans hi.symm⟩
  · cases ε
    · obtain ⟨i, hi⟩ := pig fun i => (w i).2.b
      refine ⟨i, bn₂ (w (i + 1)).2 (!(w i).2.r), ?_, fun l hl => ?_⟩
      · rw [dB rfl]
        have := (bn₂_iff (bn₂ (w (i + 1)).2 (!(w i).2.r)) (w (i + 1)).2).mpr rfl
        exact ⟨⟨by simp [bn₂], hi⟩, this.1⟩
      · obtain ⟨⟨h1, h2⟩, h3⟩ := (dB rfl i l).mp hl
        rw [h1, Bool.not_not]; exact (bn₂_iff _ _).mp ⟨h3, hi.symm.trans h2⟩
    · obtain ⟨i, hi⟩ := pig fun i => (w i).2.a
      refine ⟨i, bn₁ (w (i + 1)).2 (w i).2.r, ?_, fun l hl => ?_⟩
      · rw [dB rfl]
        have := (bn₁_iff (bn₁ (w (i + 1)).2 (w i).2.r) (w (i + 1)).2).mpr rfl
        exact ⟨⟨rfl, hi.symm⟩, this.1⟩
      · obtain ⟨⟨h1, h2⟩, h3⟩ := (dB rfl i l).mp hl
        rw [← h1]; exact (bn₁_iff _ _).mp ⟨h3, hi.symm.trans h2.symm⟩

/-- The tree of a mixed corner, for either kind of link. -/
lemma tree (hn : Odd n) (hn1 : 1 < n) (ε : Bool) (x y : Lab n) :
    Nonempty (Rooted (Adj ε true y) (Adj ε false x)) := by
  cases ε
  · have h := tree₁ hn hn1 y.b (!y.r) x.a x.r
    have e1 : (fun z : Lab n => z.b = y.b ∧ z.r = !y.r) = Adj false true y := by
      funext z; apply propext
      show _ ↔ y.r = !z.r ∧ y.b = z.b
      constructor
      · rintro ⟨a, b⟩; exact ⟨by rw [b, Bool.not_not], a.symm⟩
      · rintro ⟨a, b⟩; exact ⟨b.symm, by rw [a, Bool.not_not]⟩
    have e2 : (fun z : Lab n => z.a = x.a ∧ z.r = x.r) = Adj false false x := by
      funext z; apply propext
      show _ ↔ x.r = z.r ∧ x.a = z.a
      constructor
      · rintro ⟨a, b⟩; exact ⟨b.symm, a.symm⟩
      · rintro ⟨a, b⟩; exact ⟨b.symm, a.symm⟩
    rwa [e1, e2] at h
  · have h := tree₂ hn hn1 y.a y.r x.b (!x.r)
    have e1 : (fun z : Lab n => z.a = y.a ∧ z.r = y.r) = Adj true true y := by
      funext z; apply propext
      show _ ↔ z.r = y.r ∧ z.a = y.a
      exact and_comm
    have e2 : (fun z : Lab n => z.b = x.b ∧ z.r = !x.r) = Adj true false x := by
      funext z; apply propext
      show _ ↔ z.r = !x.r ∧ z.b = x.b
      exact and_comm
    rwa [e1, e2] at h

/-- Mixed corners: coordinate `k` follows an `A` and precedes a `B`. -/
lemma rl_mixed (hn : Odd n) (hn1 : 1 < n) (ε : Bool) (w : Fin 3 → Bool × Lab n) (hw : VC (vt w))
    (k : Fin 3) (h1 : (w (k + 1)).1 = true) (h2 : (w (k + 2)).1 = false) : Nonempty (RL ε w) := by
  obtain ⟨R⟩ := tree hn hn1 ε (w (k + 2)).2 (w (k + 1)).2
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := k3 k
  have hw : ((w k).1 = false → (w k).2.Γ (w (k + 1)).2) ∧
      ((w k).1 = true → (w (k + 2)).2.Γ (w k).2) := by
    have hw := (upd k _).mp hw
    simp only [vt, vv_v, h1, h2] at hw
    exact ⟨fun a => hw.1 a trivial, fun a => hw.2.2 trivial a⟩
  -- directions and compatibility, written out
  have d1 : ∀ l, Dir ε w (k + 1) l ↔ Adj ε true (w (k + 1)).2 l := by
    intro l
    unfold Dir; rw [upd k]
    simp only [Function.update_self, Function.update_of_ne a1, Function.update_of_ne a6, vt, dc,
      vv_v, vv_m, vv_v', h1, h2, Adj]
    simp; try exact fun _ => hw
  have d2 : ∀ l, Dir ε w (k + 2) l ↔ Adj ε false (w (k + 2)).2 l := by
    intro l
    unfold Dir; rw [upd k]
    simp only [Function.update_self, Function.update_of_ne a2, Function.update_of_ne a4, vt, dc,
      vv_v, vv_m, vv_v', h1, h2, Adj]
    simp; try exact fun _ => hw
  have c0 : ∀ i l m, i ≠ k → Dir ε w i l → Dir ε w k m → Com ε w i l k m := by
    intro i l m hi hl hm
    have hl := (upd k _).mp hl.2
    have hm := (upd k _).mp hm.2
    refine (upd k _).mpr ?_
    rcases cases3 k i with rfl | rfl | rfl
    · exact absurd rfl hi
    · simp only [Function.update_self, Function.update_of_ne a1, Function.update_of_ne a3,
        Function.update_of_ne a5, Function.update_of_ne a6, vt, dc, vv_v, vv_m, vv_v', vv_mm,
        h1, h2] at hl hm ⊢
      cases hk : (w k).1 <;> simp_all
    · simp only [Function.update_self, Function.update_of_ne a2, Function.update_of_ne a3,
        Function.update_of_ne a4, Function.update_of_ne a5, vt, dc, vv_v, vv_m, vv_v', vv_mm,
        h1, h2] at hl hm ⊢
      cases hk : (w k).1 <;> simp_all
  have c12 : ∀ l m, Com ε w (k + 1) l (k + 2) m ↔ Γ l m := by
    intro l m
    unfold Com; rw [upd k]
    simp only [Function.update_self, Function.update_of_ne a1, Function.update_of_ne a2,
      Function.update_of_ne a4, vt, dc, vv_m, vv_v', vv_mm, h1, h2]
    simp
    exact ⟨fun h => h.2.1, fun h => ⟨hw.1, h, hw.2⟩⟩
  let ρ : Fin 3 → Lab n → ℕ := fun i l => if i = k then 0 else if i = k + 1 then R.ρA l else R.ρB l
  have ρ0 : ∀ l, ρ k l = 0 := fun l => by simp [ρ]
  have ρ1 : ∀ l, ρ (k + 1) l = R.ρA l := fun l => by simp [ρ, a3]
  have ρ2 : ∀ l, ρ (k + 2) l = R.ρB l := fun l => by simp [ρ, a5, a6]
  let pc : Fin 3 → Lab n → Fin 3 := fun i _ => if i = k + 1 then k + 2 else k + 1
  have p1 : ∀ l, pc (k + 1) l = k + 2 := fun l => by simp [pc]
  have p2 : ∀ l, pc (k + 2) l = k + 1 := fun l => by simp [pc, a6]
  let pl : Fin 3 → Lab n → Lab n := fun i l => if i = k + 1 then R.pA l else R.pB l
  have q1 : ∀ l, pl (k + 1) l = R.pA l := fun l => by simp [pl]
  have q2 : ∀ l, pl (k + 2) l = R.pB l := fun l => by simp [pl, a6]
  have no : ∀ l, R.ρA l ≠ 0 → l ≠ R.o := fun l h e => h (by rw [e, R.oρ])
  refine ⟨{
    o := k + 1, lo := R.o, ρ := ρ, pc := pc, pl := pl
    r0 := (d1 _).mpr R.oA
    ρ0 := by rw [ρ1, R.oρ]
    b := ?_, c := ?_, d := ?_ }⟩
  · intro i l hd h0
    rcases cases3 k i with rfl | rfl | rfl
    · exact .inr ⟨a1, (c0 _ _ _ a3 ((d1 _).mpr R.oA) hd).symm a3⟩
    · rw [ρ1] at h0
      by_cases e : l = R.o
      · exact .inl ⟨rfl, e⟩
      · have := (R.hA l ((d1 l).mp hd) e).2.2; omega
    · rw [ρ2] at h0
      have := (R.hB l ((d2 l).mp hd)).2.2; omega
  · intro i l hd h0
    rcases cases3 k i with rfl | rfl | rfl
    · exact absurd (ρ0 l) h0
    · rw [ρ1] at h0
      obtain ⟨g1, g2, g3⟩ := R.hA l ((d1 l).mp hd) (no l h0)
      rw [p1 l, q1 l, ρ1 l, ρ2]
      exact ⟨(d2 _).mpr g1, a6, (c12 _ _).mpr g2, g3⟩
    · obtain ⟨g1, g2, g3⟩ := R.hB l ((d2 l).mp hd)
      rw [p2 l, q2 l, ρ1, ρ2 l]
      exact ⟨(d1 _).mpr g1, a4, ((c12 _ _).mpr g2).symm a4, g3⟩
  · intro i l j m hi hj hij hc h0 hle
    rcases cases3 k i with rfl | rfl | rfl
    · exact absurd (ρ0 l) h0
    · rw [p1 l, q1 l]
      rw [ρ1] at h0 hle ⊢
      obtain ⟨g1, g2, g3⟩ := R.hA l ((d1 l).mp hi) (no l h0)
      rcases cases3 k j with rfl | rfl | rfl
      · rw [ρ0]
        exact ⟨Nat.pos_of_ne_zero h0, .inr ⟨a2, (c0 _ _ _ a5 ((d2 _).mpr g1) hj).symm a5⟩⟩
      · exact absurd rfl hij
      · rw [ρ2] at hle ⊢
        have := R.uA l m ((d1 l).mp hi) ((d2 m).mp hj) ((c12 _ _).mp hc) hle
        exact ⟨by rw [this]; exact g3, .inl ⟨rfl, this⟩⟩
    · rw [p2 l, q2 l]
      rw [ρ2] at h0 hle ⊢
      obtain ⟨g1, g2, g3⟩ := R.hB l ((d2 l).mp hi)
      rcases cases3 k j with rfl | rfl | rfl
      · rw [ρ0]
        exact ⟨Nat.pos_of_ne_zero h0, .inr ⟨a1, (c0 _ _ _ a3 ((d1 _).mpr g1) hj).symm a3⟩⟩
      · rw [ρ1] at hle ⊢
        have := R.uB m l ((d1 m).mp hj) ((d2 l).mp hi) ((c12 _ _).mp (hc.symm a6)) hle
        exact ⟨by rw [this]; exact g3, .inl ⟨rfl, this⟩⟩
      · exact absurd rfl hij

/-- Every corner has a rooted link. -/
theorem rl (hn : Odd n) (hn1 : 1 < n) (ε : Bool) (w : Fin 3 → Bool × Lab n) (hw : VC (vt w)) :
    Nonempty (RL ε w) := by
  have : (∃ σ, ∀ i, (w i).1 = σ) ∨ ∃ k, (w (k + 1)).1 = true ∧ (w (k + 2)).1 = false := by
    have key : ∀ f : Fin 3 → Bool, (∃ σ, ∀ i, f i = σ) ∨ ∃ k, f (k + 1) = true ∧
        f (k + 2) = false := by decide
    exact key fun i => (w i).1
  rcases this with ⟨σ, h⟩ | ⟨k, h1, h2⟩
  · exact rl_pure ε σ w h
  · exact rl_mixed hn hn1 ε w hw k h1 h2

end CdTwo

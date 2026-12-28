import CdTwo.Univ
import CdTwo.Links
import CdTwo.Fibre

/-!
Connected components, and the data of `Based` for each component of the complex `X n`.
-/

open Finset

namespace CdTwo

section generic

variable {ι : Type} [LinearOrder ι] {X : Cx ι} (L : Low X) (b : X.Cube)

/-- The cube lies in the component of `b`. -/
def Conn₀ (c : X.Cube) : Prop := ∃ w, Reach X b (L.lv c) w

variable {L b}

lemma lv_le' {i : ι} {c : X.Cube} (h : i ∈ X.col c) : L.lv (L.le i c) = L.lv c := by
  have hi : i ∈ X.col (L.le i c) := by rw [L.le_col i c h]; simp
  rw [← L.lv_d i _ hi, L.lv_le i c h, L.lv_v _ (L.lv_col c)]

/-- A cube is in the component as soon as one of its faces is, and conversely. -/
lemma conn_d {ε : Bool} {i : ι} {c : X.Cube} (h : i ∈ X.col c) :
    Conn₀ L b (X.d ε i c) ↔ Conn₀ L b c := by
  unfold Conn₀
  cases ε
  · rw [L.lv_d i c h]
  · rw [L.lv_u i c h]
    constructor
    · rintro ⟨w, hw⟩
      have := Reach.down (L.le_col i c h) hw
      rw [L.lv_le i c h] at this; exact ⟨_, this⟩
    · rintro ⟨w, hw⟩
      rw [← L.lv_le i c h] at hw
      exact ⟨_, Reach.up (L.le_col i c h) hw⟩

variable (L b)

/-- The component of `b`. -/
@[reducible] def comp : Cx ι where
  Cube := {c // Conn₀ L b c}
  col c := X.col c.1
  d ε i c := if h : i ∈ X.col c.1 then ⟨X.d ε i c.1, (conn_d h).mpr c.2⟩ else c
  col_d ε i c h := by
    have h : i ∈ X.col c.1 := h
    simp only [dite_eq_left h]; exact X.col_d ε i c.1 h
  d_comm := by
    intro ε δ i j c hi hj hij
    have hi : i ∈ X.col c.1 := hi
    have hj : j ∈ X.col c.1 := hj
    have hi' : i ∈ X.col (X.d δ j c.1) := by rw [X.col_d _ _ _ hj]; exact mem_erase.mpr ⟨hij, hi⟩
    have hj' : j ∈ X.col (X.d ε i c.1) := by
      rw [X.col_d _ _ _ hi]; exact mem_erase.mpr ⟨hij.symm, hj⟩
    simp only [dite_eq_left hi, dite_eq_left hj, dite_eq_left hi', dite_eq_left hj']
    exact Subtype.ext (X.d_comm ε δ i j c.1 hi hj hij)

variable {L b}

lemma comp_d {ε : Bool} {i : ι} {c : (comp L b).Cube} (h : i ∈ X.col c.1) :
    ((comp L b).d ε i c).1 = X.d ε i c.1 := by
  show (if h : i ∈ X.col c.1 then (⟨X.d ε i c.1, (conn_d h).mpr c.2⟩ : (comp L b).Cube) else c).1 = _
  rw [dite_eq_left h]

variable (L b)

/-- The inclusion of a component is a covering. -/
def incl : Cx.Cover (comp L b) X where
  f := Subtype.val
  col _ := rfl
  d _ _ _ h := comp_d h
  lift := by
    rintro ε i c ⟨c', hc'⟩ hi rfl
    refine ⟨⟨c, (conn_d hi).mp hc'⟩, rfl, Subtype.ext (comp_d hi)⟩
  uniq _ _ _ _ _ h _ := Subtype.ext h

/-- Lowest vertices, edges and squares in a component. -/
def compLow : Low (comp L b) where
  lv c := ⟨L.lv c.1, by unfold Conn₀; rw [L.lv_v _ (L.lv_col _)]; exact c.2⟩
  le i c := if h : i ∈ X.col c.1 then ⟨L.le i c.1, by
    unfold Conn₀; rw [lv_le' h]; exact c.2⟩ else c
  lv_col c := L.lv_col c.1
  lv_v c h := Subtype.ext (L.lv_v c.1 h)
  le_col i c h := by
    have h : i ∈ X.col c.1 := h
    simp only [dite_eq_left h]; exact L.le_col i c.1 h
  le_e i c h := by
    have h' : i ∈ X.col c.1 := by have h : X.col c.1 = {i} := h; simp [h]
    simp only [dite_eq_left h']; exact Subtype.ext (L.le_e i c.1 h)
  lv_le i c h := by
    have h : i ∈ X.col c.1 := h
    have h' : i ∈ X.col (L.le i c.1) := by rw [L.le_col i c.1 h]; simp
    simp only [dite_eq_left h, dite_eq_left h']; exact Subtype.ext (L.lv_le i c.1 h)
  lv_d i c h := Subtype.ext (by
    show L.lv ((comp L b).d false i c).1 = L.lv c.1
    rw [comp_d h]; exact L.lv_d i c.1 h)
  lv_u i c h := by
    have h : i ∈ X.col c.1 := h
    have h' : i ∈ X.col (L.le i c.1) := by rw [L.le_col i c.1 h]; simp
    apply Subtype.ext
    show L.lv ((comp L b).d true i c).1 = _
    rw [comp_d h]
    simp only [dite_eq_left h, dite_eq_left h']; exact L.lv_u i c.1 h
  le_d i j c hi hj hij := by
    have hi : i ∈ X.col c.1 := hi
    have hj : j ∈ X.col c.1 := hj
    have h' : i ∈ X.col ((comp L b).d false j c).1 := by
      rw [comp_d hj, X.col_d _ _ _ hj]; exact mem_erase.mpr ⟨hij, hi⟩
    apply Subtype.ext
    rw [dite_eq_left h', dite_eq_left hi]
    show L.le i ((comp L b).d false j c).1 = _
    rw [comp_d hj]; exact L.le_d i j c.1 hi hj hij
  sq i j c hi hj hij := by
    have hi : i ∈ X.col c.1 := hi
    have hj : j ∈ X.col c.1 := hj
    obtain ⟨s, hs, s1, s2, s3, s4⟩ := L.sq i j c.1 hi hj hij
    have mi : i ∈ X.col s := by simp [hs]
    have mj : j ∈ X.col s := by simp [hs]
    have hs' : Conn₀ L b s := by
      rw [← conn_d (ε := false) mj, s1]; unfold Conn₀; rw [lv_le' hi]; exact c.2
    have hi' : i ∈ X.col ((comp L b).d true j c).1 := by
      rw [comp_d hj, X.col_d _ _ _ hj]; exact mem_erase.mpr ⟨hij, hi⟩
    have hj' : j ∈ X.col ((comp L b).d true i c).1 := by
      rw [comp_d hi, X.col_d _ _ _ hi]; exact mem_erase.mpr ⟨hij.symm, hj⟩
    refine ⟨⟨s, hs'⟩, hs, ?_, ?_, ?_, ?_⟩ <;> apply Subtype.ext
    · rw [comp_d (c := ⟨s, hs'⟩) mj, dite_eq_left hi]; exact s1
    · rw [comp_d (c := ⟨s, hs'⟩) mi, dite_eq_left hj]; exact s2
    · rw [comp_d (c := ⟨s, hs'⟩) mi, dite_eq_left hj']
      show _ = L.le j ((comp L b).d true i c).1
      rw [comp_d hi]; exact s3
    · rw [comp_d (c := ⟨s, hs'⟩) mj, dite_eq_left hi']
      show _ = L.le i ((comp L b).d true j c).1
      rw [comp_d hj]; exact s4

variable {b}

/-- Paths stay in the component. -/
lemma reach_comp (hb : Conn₀ L b b) {v : X.Cube} {w : FreeGroup X.Cube} (h : Reach X b v w) :
    ∃ hv : Conn₀ L b v, ∃ w', Reach (comp L b) ⟨b, hb⟩ ⟨v, hv⟩ w' := by
  induction h with
  | nil => exact ⟨hb, 1, .nil⟩
  | @up i e w he _ ih =>
    obtain ⟨hv, w', hw'⟩ := ih
    have mi : i ∈ X.col e := by simp [he]
    have hc : Conn₀ L b e := (conn_d mi).mp hv
    refine ⟨(conn_d mi).mpr hc, ?_⟩
    have e0 : (comp L b).d false i ⟨e, hc⟩ = ⟨X.d false i e, hv⟩ := Subtype.ext (comp_d mi)
    have e1 : (comp L b).d true i ⟨e, hc⟩ = ⟨X.d true i e, (conn_d mi).mpr hc⟩ :=
      Subtype.ext (comp_d mi)
    have := Reach.up (X := comp L b) (e := ⟨e, hc⟩) he (by rw [e0]; exact hw')
    rw [e1] at this; exact ⟨_, this⟩
  | @down i e w he _ ih =>
    obtain ⟨hv, w', hw'⟩ := ih
    have mi : i ∈ X.col e := by simp [he]
    have hc : Conn₀ L b e := (conn_d mi).mp hv
    refine ⟨(conn_d mi).mpr hc, ?_⟩
    have e0 : (comp L b).d true i ⟨e, hc⟩ = ⟨X.d true i e, hv⟩ := Subtype.ext (comp_d mi)
    have e1 : (comp L b).d false i ⟨e, hc⟩ = ⟨X.d false i e, (conn_d mi).mpr hc⟩ :=
      Subtype.ext (comp_d mi)
    have := Reach.down (X := comp L b) (e := ⟨e, hc⟩) he (by rw [e0]; exact hw')
    rw [e1] at this; exact ⟨_, this⟩

/-- A component with its base point. -/
noncomputable def based (hb : X.col b = ∅) : Based (comp L b) := by
  classical
  have h0 : Conn₀ L b b := ⟨1, by rw [L.lv_v b hb]; exact .nil⟩
  have ex : ∀ v : (comp L b).Cube, X.col v.1 = ∅ → ∃ w, Reach (comp L b) ⟨b, h0⟩ v w := by
    rintro ⟨v, w, hw⟩ hv
    have hv : X.col v = ∅ := hv
    rw [L.lv_v v hv] at hw
    obtain ⟨_, w', h⟩ := reach_comp L h0 hw
    exact ⟨w', h⟩
  exact {
    toLow := compLow L b
    b := ⟨b, h0⟩
    b_col := hb
    wd := fun v => if v = ⟨b, h0⟩ then 1 else if h : X.col v.1 = ∅ then (ex v h).choose else 1
    wd_b := ite_eq_left rfl
    wd_r := by
      intro v hv
      by_cases e : v = ⟨b, h0⟩
      · rw [ite_eq_left e, e]; exact .nil
      · rw [ite_eq_right e, dite_eq_left hv]; exact (ex v hv).choose_spec }

end generic

/-! ### The complex `X n` -/

open Cell

variable {n : ℕ}

lemma fin_id {c : Cell n} (h : c.isE = false) (ε : Bool) : c.fin ε = c := by
  cases c with
  | v => rfl
  | e => exact absurd h (by simp [isE])

/-- Any choice between a cell and its ends gives a cube. -/
def part (c : (X n).Cube) (f : Fin 3 → Cell n)
    (hf : ∀ i, f i = c.1 i ∨ ∃ ε, f i = (c.1 i).fin ε) : (X n).Cube :=
  ⟨f, fun i => by
    rcases hf i with h | ⟨ε, h⟩
    · rw [h]; exact c.2.1 i
    · rw [h]; exact fin_ok _ _, c.2.2.sub fun j τ z hj => by
    rcases hf j with h | ⟨ε, h⟩
    · rwa [h] at hj
    · rw [h] at hj; exact hj.of_fin⟩

lemma mem_col {c : (X n).Cube} {i : Fin 3} : i ∈ (X n).col c ↔ (c.1 i).isE = true := by
  show i ∈ univ.filter _ ↔ _; simp

lemma isE_false {c : (X n).Cube} {i : Fin 3} (h : i ∉ (X n).col c) : (c.1 i).isE = false := by
  rw [mem_col] at h; simpa using h

/-- Lowest vertices, edges and squares in `X n`. -/
def low (n : ℕ) : Low (X n) where
  lv c := part c (fun i => (c.1 i).fin false) fun _ => .inr ⟨false, rfl⟩
  le i c := part c (fun l => if l = i then c.1 l else (c.1 l).fin false) fun l => by
    by_cases h : l = i
    · exact .inl (ite_eq_left h)
    · exact .inr ⟨false, ite_eq_right h⟩
  lv_col c := by
    ext i; rw [mem_col]; show ((c.1 i).fin false).isE = true ↔ _; rw [fin_isE]; simp
  lv_v c h := by
    apply Subtype.ext; funext i
    exact fin_id (isE_false (by rw [h]; simp)) false
  le_col i c h := by
    ext l; rw [mem_col, mem_singleton]
    show (if l = i then c.1 l else (c.1 l).fin false).isE = true ↔ _
    by_cases e : l = i
    · subst e; simpa using mem_col.mp h
    · simp [e, fin_isE]
  le_e i c h := by
    apply Subtype.ext; funext l
    show (if l = i then c.1 l else (c.1 l).fin false) = _
    by_cases e : l = i
    · exact ite_eq_left e
    · rw [ite_eq_right e]; exact fin_id (isE_false (by rw [h]; simpa using e)) false
  lv_le i c _ := by
    apply Subtype.ext; funext l
    show Function.update (fun l => if l = i then c.1 l else (c.1 l).fin false) i _ l = (c.1 l).fin false
    by_cases e : l = i
    · subst e; simp [part]
    · simp [e]
  lv_d i c _ := by
    apply Subtype.ext; funext l
    show (Function.update c.1 i ((c.1 i).fin false) l).fin false = (c.1 l).fin false
    by_cases e : l = i
    · subst e; simp [fin_fin]
    · simp [e]
  lv_u i c _ := by
    apply Subtype.ext; funext l
    show (Function.update c.1 i ((c.1 i).fin true) l).fin false =
      Function.update (fun l => if l = i then c.1 l else (c.1 l).fin false) i _ l
    by_cases e : l = i
    · subst e; simp [part, fin_fin]
    · simp [e]
  le_d i j c _ _ hij := by
    apply Subtype.ext; funext l
    show (if l = i then Function.update c.1 j ((c.1 j).fin false) l
      else (Function.update c.1 j ((c.1 j).fin false) l).fin false) =
      if l = i then c.1 l else (c.1 l).fin false
    by_cases e : l = i
    · subst e; simp [hij]
    · by_cases e' : l = j
      · subst e'; simp [e, fin_fin]
      · simp [e, e']
  sq i j c hi hj hij := by
    refine ⟨part c (fun l => if l = i ∨ l = j then c.1 l else (c.1 l).fin false) fun l => ?_,
      ?_, ?_, ?_, ?_, ?_⟩
    · by_cases h : l = i ∨ l = j
      · exact .inl (ite_eq_left h)
      · exact .inr ⟨false, ite_eq_right h⟩
    · ext l; rw [mem_col, mem_insert, mem_singleton]
      show (if l = i ∨ l = j then c.1 l else (c.1 l).fin false).isE = true ↔ _
      by_cases h : l = i ∨ l = j
      · rw [ite_eq_left h]; refine ⟨fun _ => h, fun _ => ?_⟩
        rcases h with rfl | rfl
        · exact mem_col.mp hi
        · exact mem_col.mp hj
      · simp [h, fin_isE]
    all_goals
      apply Subtype.ext; funext l
      simp only [part]
      by_cases e : l = i
      · subst e; simp [hij, hij.symm, fin_fin]
      · by_cases e' : l = j
        · subst e'; simp [e, hij, hij.symm, fin_fin]
        · simp [e, e']

/-- The links of `X n` are flag simplicial complexes. -/
theorem flag (n : ℕ) : Flag (X n) where
  sq := by
    intro η i j c c' hij _ _ h1 h2
    apply Subtype.ext; funext l
    by_cases e : l = i
    · subst e
      have := congrFun (congrArg Subtype.val h2) l
      simpa [hij] using this
    · have := congrFun (congrArg Subtype.val h1) l
      simpa [e] using this
  cube := by
    intro η q hq hc
    have ag : ∀ i j l, i ≠ j → l ≠ i → l ≠ j → (q i).1 l = (q j).1 l := by
      intro i j l hij hi hj
      have := congrFun (congrArg Subtype.val (hc i j hij)) l
      simpa [hi, hj] using this
    have vtx : ∀ i j, i ≠ j → (q i).1 i = ((q j).1 i).fin (η i) := by
      intro i j hij
      have := congrFun (congrArg Subtype.val (hc i j hij)) i
      simpa [hij] using this
    have other : ∀ i : Fin 3, i + 2 ≠ i ∧ i + 2 ≠ i + 1 ∧ i + 1 ≠ i := by decide
    -- coordinate `i` of the cube is that of the square `q (i + 1)`
    let t : Fin 3 → Cell n := fun i => (q (i + 1)).1 i
    have ht : ∀ i j, j ≠ i → t i = (q j).1 i := by
      intro i j hij
      by_cases e : j = i + 1
      · rw [e]
      · exact ag _ _ _ (Ne.symm e) (other i).2.2.symm hij.symm
    have hE : ∀ i, (t i).isE = true := fun i => by
      rw [ht i (i + 1) (other i).2.2, ← mem_col, hq]; simp [(other i).2.2.symm]
    let T : (X n).Cube := ⟨t, fun i => (q (i + 1)).2.1 i, fun i => by
      rw [ht i (i + 2) (other i).1, ht (i + 1) (i + 2) (other i).2.1]; exact (q (i + 2)).2.2 i⟩
    have hd : ∀ i, (X n).d (η i) i T = q i := by
      intro i
      apply Subtype.ext; funext l
      show Function.update t i ((t i).fin (η i)) l = (q i).1 l
      by_cases e : l = i
      · subst e
        rw [Function.update_self, ht l (l + 1) (other l).2.2]
        exact (vtx l (l + 1) (other l).2.2.symm).symm
      · rw [Function.update_of_ne e]; exact ht l i (Ne.symm e)
    refine ⟨T, ⟨by ext i; rw [mem_col]; simpa using hE i, hd⟩, ?_⟩
    rintro T' ⟨-, h'⟩
    apply Subtype.ext; funext l
    have a := congrFun (congrArg Subtype.val (h' (l + 1))) l
    have b := congrFun (congrArg Subtype.val (hd (l + 1))) l
    have ne := (other l).2.2.symm
    have a : Function.update T'.1 (l + 1) _ l = (q (l + 1)).1 l := a
    have b : Function.update T.1 (l + 1) _ l = (q (l + 1)).1 l := b
    rw [Function.update_of_ne ne] at a b
    exact a.trans b.symm

end CdTwo

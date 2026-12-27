import Undecidable
import Sticks

/-!
# Tiling the plane with two connected polyominoes is undecidable

Joins `SquareStick.reduction` (`Undecidable.lean`) to `Grd.stick_iff` (`Sticks.lean`).

The statements are `two_undecidable` (one tile fixed) and `pair_undecidable` (both given), with the definitions `Copy`, `TilePlane` (`Filler.lean`), `cellSet`, `Connected`
and `filler`.  `poly_iff` is the reduction from Wang tiles and `poly_computable` says that it is computable.  `square_tiles` and
`filler_alone` show that `TilePlane` can hold and can fail.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Primrec

namespace TwoPoly
open SquareStick

/-! ### The polyomino, written with natural numbers -/

/-- Length of the side `σ` (0 back, 1 end e2, 2 front, 3 end e1) in unit edges. -/
def len (m σ : ℕ) : ℕ := if σ % 2 = 0 then 2*m else 2

/-- A unit edge of the back on one of a front. -/
def LL (I : Input) (p p' e : ℕ) : Prop :=
  (e = 1 ∧ p = p') ∨ (e = 0 ∧ (p + p' + 1 = 2*I.1 ∨ ((p + p') % 2 = 0 ∧
    ((2*I.1 ≤ p + p' + 1 ∧ (true, p + p' + 1 - 2*I.1) ∈ I.2.2) ∨ (p + p' + 1 ≤ 2*I.1 ∧ (false, 2*I.1 - (p + p' + 1)) ∈ I.2.2)))))

/-- The place of the other unit edge of the end. -/
def dl (p e : ℕ) : ℕ := if e = 1 then p else 1 - p
/-- The square, counted from e1, at which the end starts. -/
def st (m p : ℕ) (back : Bool) (p' e : ℕ) : ℕ := if back = true then p' - dl p e else 2*m - 2 - (p' - dl p e)

/-- A unit edge of an end on one of a long side. -/
def EL (I : Input) (e2 : Bool) (p : ℕ) (back : Bool) (p' e : ℕ) : Prop :=
  p' < dl p e ∨ 2*I.1 - 2 + dl p e < p' ∨
  (st I.1 p back p' e % 2 = 0 ∧ back = true ∧ ((e2 = true ∧ e = 0) ∨ (e2 = false ∧ e = 1))) ∨
  (st I.1 p back p' e % 2 = 1 ∧ ((e = 0 ∧ (back, e2, true, (st I.1 p back p' e - 1)/2) ∈ I.2.1) ∨
    (e = 1 ∧ (back, e2, false, (st I.1 p back p' e - 1)/2) ∈ I.2.1)))

/-- The contacts that the rules allow (`e = 1`: opposite hands). -/
def Good (I : Input) (σ p σ' p' e : ℕ) : Prop :=
  (σ = 0 ∧ σ' = 2 ∧ LL I p p' e) ∨ (σ = 2 ∧ σ' = 0 ∧ LL I p' p e) ∨ (σ = 2 ∧ σ' = 2 ∧ e = 0 ∧ p + p' + 1 = 2*I.1) ∨
  (σ = 1 ∧ σ' = 0 ∧ EL I true p true p' e) ∨ (σ = 1 ∧ σ' = 2 ∧ EL I true p false p' e) ∨
  (σ = 3 ∧ σ' = 0 ∧ EL I false p true p' e) ∨ (σ = 3 ∧ σ' = 2 ∧ EL I false p false p' e) ∨
  (σ = 0 ∧ σ' = 1 ∧ EL I true p' true p e) ∨ (σ = 2 ∧ σ' = 1 ∧ EL I true p' false p e) ∨
  (σ = 0 ∧ σ' = 3 ∧ EL I false p' true p e) ∨ (σ = 2 ∧ σ' = 3 ∧ EL I false p' false p e)

/-- The number of a contact; how many numbers there are. -/
def code (M σ p σ' p' e : ℕ) : ℕ := 2 * ((4*M) * (M*σ + p) + (M*σ' + p')) + e
def codes (M : ℕ) : ℕ := 2 * ((4*M) * (4*M))
/-- Spots on a unit edge. -/
def spots (I : Input) : ℕ := 2 * codes (2*I.1 + 2)

/-- The contact of the unit edges `(σ1, p1)` and `(σ2, p2)` is forbidden and makes the spot `k` of the unit edge `p` of the
side `σ` a bump. -/
def Hit (I : Input) (σ p k σ1 p1 σ2 p2 e : ℕ) : Prop :=
  p1 < len I.1 σ1 ∧ p2 < len I.1 σ2 ∧ ¬ Good I σ1 p1 σ2 p2 e ∧
    ((k = code (2*I.1 + 2) σ1 p1 σ2 p2 e ∧ ((σ = σ1 ∧ p = p1) ∨ (e = 1 ∧ σ = σ2 ∧ p = p2))) ∨
     (k + code (2*I.1 + 2) σ1 p1 σ2 p2 e + 1 = spots I ∧ e = 0 ∧ σ = σ2 ∧ p = p2))

/-- The spot `k` of the unit edge `p` of the side `σ` is a bump. -/
def Bump (I : Input) (σ p k : ℕ) : Prop :=
  ∃ σ1 < 4, ∃ p1 < 2*I.1 + 2, ∃ σ2 < 4, ∃ p2 < 2*I.1 + 2, ∃ e < 2, Hit I σ p k σ1 p1 σ2 p2 e

/-- The scale, and the sides of the big rectangle. -/
def E (I : Input) : ℕ := 61 + 20 * spots I
def W (I : Input) : ℕ := E I * (2*I.1)
def H (I : Input) : ℕ := E I * 2

/-- Position along the side `σ` plus 10, and height above it plus `H + W + 10`, of the cell `(x - 3, y - 3)`. -/
def U (I : Input) (σ x y : ℕ) : ℕ :=
  if σ = 0 then x + 7 else if σ = 1 then H I + 12 - y else if σ = 2 then W I + 12 - x else y + 7
def V (I : Input) (σ x y : ℕ) : ℕ :=
  if σ = 0 then y + W I + 7 else if σ = 1 then x + H I + 7 else if σ = 2 then H I + W I + 12 - y else H I + W I + 12 - x

/-- The cell lies in a dent; in a bump. -/
def Dent (I : Input) (x y : ℕ) : Prop := ∃ σ < 4, ∃ p < 2*I.1 + 2, ∃ k < spots I, p < len I.1 σ ∧ ¬ Bump I σ p k ∧
  ((U I σ x y = E I * p + 50 + 20*k ∧ V I σ x y + 1 ≤ H I + W I + 10 ∧ H I + W I + 10 ≤ V I σ x y + 2) ∨
   (E I * p + 50 + 20*k ≤ U I σ x y + 2 ∧ U I σ x y ≤ E I * p + 52 + 20*k ∧ V I σ x y + 3 = H I + W I + 10))
def Knob (I : Input) (x y : ℕ) : Prop := ∃ σ < 4, ∃ p < 2*I.1 + 2, ∃ k < spots I, p < len I.1 σ ∧ Bump I σ p k ∧
  ((U I σ x y = E I * p + 50 + 20*k ∧ H I + W I + 10 ≤ V I σ x y ∧ V I σ x y ≤ H I + W I + 11) ∨
   (E I * p + 50 + 20*k ≤ U I σ x y + 2 ∧ U I σ x y ≤ E I * p + 52 + 20*k ∧ V I σ x y = H I + W I + 12))

/-- The polyomino contains the cell `(x, y)`. -/
def InP (I : Input) (x y : ℕ) : Prop :=
  ((3 ≤ x ∧ x < W I + 3 ∧ 3 ≤ y ∧ y < H I + 3) ∧ ¬ Dent I x y) ∨ Knob I x y

instance (I p p' e) : Decidable (LL I p p' e) := by unfold LL; infer_instance
instance (I e2 p b p' e) : Decidable (EL I e2 p b p' e) := by unfold EL; infer_instance
instance (I σ p σ' p' e) : Decidable (Good I σ p σ' p' e) := by unfold Good; infer_instance
instance (I σ p k σ1 p1 σ2 p2 e) : Decidable (Hit I σ p k σ1 p1 σ2 p2 e) := by unfold Hit; infer_instance
instance (I σ p k) : Decidable (Bump I σ p k) := by unfold Bump; infer_instance
instance (I x y) : Decidable (Dent I x y) := by unfold Dent; infer_instance
instance (I x y) : Decidable (Knob I x y) := by unfold Knob; infer_instance
instance (I x y) : Decidable (InP I x y) := by unfold InP; infer_instance

/-- **The polyomino** of a marked stick: a list of cells. -/
def cells (I : Input) : List (ℕ × ℕ) :=
  (List.range (W I + 6)).flatMap fun x => (List.range (H I + 6)).flatMap fun y => if InP I x y then [(x, y)] else []

theorem mem_cells (I : Input) (x y : ℕ) : (x, y) ∈ cells I ↔ x < W I + 6 ∧ y < H I + 6 ∧ InP I x y := by
  simp only [cells, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨a, ha, b, hb, h⟩
    split at h
    · simp only [List.mem_singleton, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨ha, hb, by assumption⟩
    · simp at h
  · rintro ⟨h1, h2, h3⟩; exact ⟨x, h1, y, h2, by simp [h3]⟩

/-! ### It is primitive recursive -/

section
variable {α : Type} [Primcodable α]

theorem mem_pr {β : Type} [Primcodable β] {l : α → List β} {b : α → β} (hl : Primrec l) (hb : Primrec b) :
    PrimrecPred fun x => b x ∈ l x := by
  classical
  have h : PrimrecRel fun (L : List β) (c : β) => ∃ a ∈ L, a = c := PrimrecRel.exists_mem_list Primrec.eq
  exact (h.comp hl hb).of_eq fun x => by simp

theorem ex_pr {n : α → ℕ} {R : α → ℕ → Prop} (hn : Primrec n) (hR : PrimrecPred fun q : α × ℕ => R q.1 q.2) :
    PrimrecPred fun x => ∃ i < n x, R x i := by
  have h : PrimrecRel fun (i : ℕ) (x : α) => R x i := hR.comp (Primrec.pair Primrec.snd Primrec.fst)
  exact ((PrimrecRel.exists_mem_list h).comp (Primrec.list_range.comp hn) Primrec.id).of_eq fun x => by simp

variable {I : α → Input} {p p' e σ σ' k x y f g : α → ℕ}

theorem add_pr (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a + g a := nat_add.comp hf hg
theorem mul_pr (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a * g a := nat_mul.comp hf hg
theorem sub_pr (hf : Primrec f) (hg : Primrec g) : Primrec fun a => f a - g a := nat_sub.comp hf hg
theorem eq_pr (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun a => f a = g a := Primrec.eq.comp hf hg
theorem le_pr (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun a => f a ≤ g a := nat_le.comp hf hg
theorem lt_pr (hf : Primrec f) (hg : Primrec g) : PrimrecPred fun a => f a < g a := nat_lt.comp hf hg
theorem mod_pr (hf : Primrec f) : Primrec fun a => f a % 2 := nat_mod.comp hf (Primrec.const 2)
theorem half_pr (hf : Primrec f) : Primrec fun a => f a / 2 := nat_div.comp hf (Primrec.const 2)
theorem c_pr (n : ℕ) : Primrec fun _ : α => n := Primrec.const n
theorem tt_pr (P : Prop) [Decidable P] : PrimrecPred fun _ : α => P := by
  by_cases h : P
  · exact (eq_pr (c_pr 0) (c_pr 0)).of_eq fun _ => by simp [h]
  · exact (eq_pr (c_pr 0) (c_pr 1)).of_eq fun _ => by simp [h]
theorem m_pr (hI : Primrec I) : Primrec fun a => (I a).1 := Primrec.fst.comp hI
theorem l1_pr (hI : Primrec I) : Primrec fun a => (I a).2.1 := Primrec.fst.comp (Primrec.snd.comp hI)
theorem l2_pr (hI : Primrec I) : Primrec fun a => (I a).2.2 := Primrec.snd.comp (Primrec.snd.comp hI)

theorem len_pr (hf : Primrec f) (h : Primrec σ) : Primrec fun a => len (f a) (σ a) :=
  Primrec.ite (eq_pr (mod_pr h) (c_pr 0)) (mul_pr (c_pr 2) hf) (c_pr 2)

theorem LL_pr (hI : Primrec I) (h : Primrec p) (h' : Primrec p') (he : Primrec e) : PrimrecPred fun a => LL (I a) (p a) (p' a) (e a) := by
  have m2 := mul_pr (c_pr 2) (m_pr hI)
  have s := add_pr (add_pr h h') (c_pr 1)
  exact ((eq_pr he (c_pr 1)).and (eq_pr h h')).or ((eq_pr he (c_pr 0)).and ((eq_pr s m2).or
    ((eq_pr (mod_pr (add_pr h h')) (c_pr 0)).and
      (((le_pr m2 s).and (mem_pr (l2_pr hI) (Primrec.pair (Primrec.const true) (sub_pr s m2)))).or
       ((le_pr s m2).and (mem_pr (l2_pr hI) (Primrec.pair (Primrec.const false) (sub_pr m2 s))))))))

theorem dl_pr (h : Primrec p) (he : Primrec e) : Primrec fun a => dl (p a) (e a) :=
  Primrec.ite (eq_pr he (c_pr 1)) h (sub_pr (c_pr 1) h)
theorem st_pr (hf : Primrec f) (h : Primrec p) (b : Bool) (h' : Primrec p') (he : Primrec e) :
    Primrec fun a => st (f a) (p a) b (p' a) (e a) := by
  have d := sub_pr h' (dl_pr h he)
  cases b
  · exact (sub_pr (sub_pr (mul_pr (c_pr 2) hf) (c_pr 2)) d).of_eq fun _ => by simp [st]
  · exact d.of_eq fun _ => by simp [st]

theorem EL_pr (hI : Primrec I) (e2 : Bool) (h : Primrec p) (b : Bool) (h' : Primrec p') (he : Primrec e) :
    PrimrecPred fun a => EL (I a) e2 (p a) b (p' a) (e a) := by
  have m2 := sub_pr (mul_pr (c_pr 2) (m_pr hI)) (c_pr 2)
  have d := dl_pr h he
  have s := st_pr (m_pr hI) h b h' he
  have q := half_pr (sub_pr s (c_pr 1))
  exact (lt_pr h' d).or ((lt_pr (add_pr m2 d) h').or
    (((eq_pr (mod_pr s) (c_pr 0)).and ((tt_pr _).and (((tt_pr _).and (eq_pr he (c_pr 0))).or ((tt_pr _).and (eq_pr he (c_pr 1)))))).or
    ((eq_pr (mod_pr s) (c_pr 1)).and
      (((eq_pr he (c_pr 0)).and (mem_pr (l1_pr hI) (lab b e2 true q))).or
       ((eq_pr he (c_pr 1)).and (mem_pr (l1_pr hI) (lab b e2 false q)))))))

theorem Good_pr (hI : Primrec I) (s : Primrec σ) (h : Primrec p) (s' : Primrec σ') (h' : Primrec p') (he : Primrec e) :
    PrimrecPred fun a => Good (I a) (σ a) (p a) (σ' a) (p' a) (e a) := by
  have t : ∀ {P : α → Prop} (i j : ℕ), PrimrecPred P → PrimrecPred fun a => σ a = i ∧ σ' a = j ∧ P a :=
    fun i j h => (eq_pr s (c_pr i)).and ((eq_pr s' (c_pr j)).and h)
  exact (t 0 2 (LL_pr hI h h' he)).or ((t 2 0 (LL_pr hI h' h he)).or
    ((t 2 2 ((eq_pr he (c_pr 0)).and (eq_pr (add_pr (add_pr h h') (c_pr 1)) (mul_pr (c_pr 2) (m_pr hI))))).or
    ((t 1 0 (EL_pr hI true h true h' he)).or ((t 1 2 (EL_pr hI true h false h' he)).or
    ((t 3 0 (EL_pr hI false h true h' he)).or ((t 3 2 (EL_pr hI false h false h' he)).or
    ((t 0 1 (EL_pr hI true h' true h he)).or ((t 2 1 (EL_pr hI true h' false h he)).or
    ((t 0 3 (EL_pr hI false h' true h he)).or (t 2 3 (EL_pr hI false h' false h he)))))))))))

theorem codes_pr (hf : Primrec f) : Primrec fun a => codes (f a) :=
  mul_pr (c_pr 2) (mul_pr (mul_pr (c_pr 4) hf) (mul_pr (c_pr 4) hf))
theorem M_pr (hI : Primrec I) : Primrec fun a => 2*(I a).1 + 2 := add_pr (mul_pr (c_pr 2) (m_pr hI)) (c_pr 2)
theorem spots_pr (hI : Primrec I) : Primrec fun a => spots (I a) := mul_pr (c_pr 2) (codes_pr (M_pr hI))
theorem code_pr (hf : Primrec f) (s : Primrec σ) (h : Primrec p) (s' : Primrec σ') (h' : Primrec p') (he : Primrec e) :
    Primrec fun a => code (f a) (σ a) (p a) (σ' a) (p' a) (e a) :=
  add_pr (mul_pr (c_pr 2) (add_pr (mul_pr (mul_pr (c_pr 4) hf) (add_pr (mul_pr hf s) h)) (add_pr (mul_pr hf s') h'))) he

theorem Hit_pr {s1 p1 s2 p2 : α → ℕ} (hI : Primrec I) (s : Primrec σ) (h : Primrec p) (k' : Primrec k) (h1 : Primrec s1) (h2 : Primrec p1)
    (h3 : Primrec s2) (h4 : Primrec p2) (he : Primrec e) :
    PrimrecPred fun a => Hit (I a) (σ a) (p a) (k a) (s1 a) (p1 a) (s2 a) (p2 a) (e a) := by
  have c := code_pr (M_pr hI) h1 h2 h3 h4 he
  have c1 := lt_pr h2 (len_pr (m_pr hI) h1)
  have c2 := lt_pr h4 (len_pr (m_pr hI) h3)
  have c3 := (Good_pr hI h1 h2 h3 h4 he).not
  have c4 := (eq_pr k' c).and (((eq_pr s h1).and (eq_pr h h2)).or ((eq_pr he (c_pr 1)).and ((eq_pr s h3).and (eq_pr h h4))))
  have c5 := (eq_pr (add_pr (add_pr k' c) (c_pr 1)) (spots_pr hI)).and ((eq_pr he (c_pr 0)).and ((eq_pr s h3).and (eq_pr h h4)))
  exact (c1.and (c2.and (c3.and (c4.or c5)))).of_eq fun a => by unfold Hit; exact Iff.rfl

theorem up {β γ : Type} [Primcodable β] [Primcodable γ] {u : β → γ} (h : Primrec u) : Primrec fun q : β × ℕ => u q.1 :=
  h.comp Primrec.fst

theorem Bump_pr (hI : Primrec I) (s : Primrec σ) (h : Primrec p) (hk : Primrec k) :
    PrimrecPred fun a => Bump (I a) (σ a) (p a) (k a) := by
  have a5 : PrimrecPred fun q : ((((α × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => Hit (I q.1.1.1.1.1) (σ q.1.1.1.1.1) (p q.1.1.1.1.1) (k q.1.1.1.1.1)
      q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2 := by
    have d1 : Primrec fun q : ((((α × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1 := Primrec.fst
    have d2 : Primrec fun q : ((((α × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1 := Primrec.fst.comp d1
    have d3 : Primrec fun q : ((((α × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1 := Primrec.fst.comp d2
    have d4 : Primrec fun q : ((((α × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1 := Primrec.fst.comp d3
    have d5 : Primrec fun q : ((((α × ℕ) × ℕ) × ℕ) × ℕ) × ℕ => q.1.1.1.1.1 := Primrec.fst.comp d4
    have e1 := Primrec.snd.comp d4; have e2 := Primrec.snd.comp d3; have e3 := Primrec.snd.comp d2; have e4 := Primrec.snd.comp d1
    have i := hI.comp d5; have s := s.comp d5; have h := h.comp d5; have k := hk.comp d5
    exact Hit_pr i s h k e1 e2 e3 e4 Primrec.snd
  have a4 := ex_pr (n := fun _ => 2) (R := fun (q : (((α × ℕ) × ℕ) × ℕ) × ℕ) e => Hit (I q.1.1.1.1) (σ q.1.1.1.1) (p q.1.1.1.1) (k q.1.1.1.1)
      q.1.1.1.2 q.1.1.2 q.1.2 q.2 e) (c_pr 2) a5
  have a3 := ex_pr (n := fun q : ((α × ℕ) × ℕ) × ℕ => 2 * (I q.1.1.1).1 + 2) (R := fun (q : ((α × ℕ) × ℕ) × ℕ) p2 => ∃ e < 2, Hit (I q.1.1.1) (σ q.1.1.1)
      (p q.1.1.1) (k q.1.1.1) q.1.1.2 q.1.2 q.2 p2 e) (M_pr (up (up (up hI)))) a4
  have a2 := ex_pr (n := fun _ => 4) (R := fun (q : (α × ℕ) × ℕ) s2 => ∃ p2 < 2 * (I q.1.1).1 + 2, ∃ e < 2, Hit (I q.1.1) (σ q.1.1)
      (p q.1.1) (k q.1.1) q.1.2 q.2 s2 p2 e) (c_pr 4) a3
  have a1 := ex_pr (n := fun q : α × ℕ => 2 * (I q.1).1 + 2) (R := fun (q : α × ℕ) p1 => ∃ s2 < 4, ∃ p2 < 2 * (I q.1).1 + 2, ∃ e < 2, Hit (I q.1) (σ q.1)
      (p q.1) (k q.1) q.2 p1 s2 p2 e) (M_pr (up hI)) a2
  exact ex_pr (n := fun _ => 4) (R := fun (a : α) s1 => ∃ p1 < 2 * (I a).1 + 2, ∃ s2 < 4, ∃ p2 < 2 * (I a).1 + 2, ∃ e < 2, Hit (I a) (σ a)
      (p a) (k a) s1 p1 s2 p2 e) (c_pr 4) a1

theorem E_pr (hI : Primrec I) : Primrec fun a => E (I a) := add_pr (c_pr 61) (mul_pr (c_pr 20) (spots_pr hI))
theorem W_pr (hI : Primrec I) : Primrec fun a => W (I a) := mul_pr (E_pr hI) (mul_pr (c_pr 2) (m_pr hI))
theorem H_pr (hI : Primrec I) : Primrec fun a => H (I a) := mul_pr (E_pr hI) (c_pr 2)
theorem U_pr (hI : Primrec I) (s : Primrec σ) (hx : Primrec x) (hy : Primrec y) : Primrec fun a => U (I a) (σ a) (x a) (y a) :=
  Primrec.ite (eq_pr s (c_pr 0)) (add_pr hx (c_pr 7)) (Primrec.ite (eq_pr s (c_pr 1)) (sub_pr (add_pr (H_pr hI) (c_pr 12)) hy)
    (Primrec.ite (eq_pr s (c_pr 2)) (sub_pr (add_pr (W_pr hI) (c_pr 12)) hx) (add_pr hy (c_pr 7))))
theorem V_pr (hI : Primrec I) (s : Primrec σ) (hx : Primrec x) (hy : Primrec y) : Primrec fun a => V (I a) (σ a) (x a) (y a) :=
  Primrec.ite (eq_pr s (c_pr 0)) (add_pr (add_pr hy (W_pr hI)) (c_pr 7)) (Primrec.ite (eq_pr s (c_pr 1))
    (add_pr (add_pr hx (H_pr hI)) (c_pr 7)) (Primrec.ite (eq_pr s (c_pr 2))
      (sub_pr (add_pr (add_pr (H_pr hI) (W_pr hI)) (c_pr 12)) hy) (sub_pr (add_pr (add_pr (H_pr hI) (W_pr hI)) (c_pr 12)) hx)))

theorem InP_pr (hI : Primrec I) (hx : Primrec x) (hy : Primrec y) : PrimrecPred fun a => InP (I a) (x a) (y a) := by
  have i := up (up (up hI)); have hx' := up (up (up hx)); have hy' := up (up (up hy))
  have s : Primrec fun q : ((α × ℕ) × ℕ) × ℕ => q.1.1.2 := up (up Primrec.snd)
  have p : Primrec fun q : ((α × ℕ) × ℕ) × ℕ => q.1.2 := up Primrec.snd
  have k : Primrec fun q : ((α × ℕ) × ℕ) × ℕ => q.2 := Primrec.snd
  have u := U_pr i s hx' hy'; have v := V_pr i s hx' hy'
  have c := fun n => add_pr (add_pr (mul_pr (E_pr i) p) (c_pr n)) (mul_pr (c_pr 20) k)
  have t := fun n => add_pr (add_pr (H_pr i) (W_pr i)) (c_pr n)
  have b := Bump_pr i s p k; have l := lt_pr p (len_pr (m_pr i) s)
  have D : PrimrecPred fun a => Dent (I a) (x a) (y a) :=
    ex_pr (c_pr 4) (ex_pr (M_pr (up hI)) (ex_pr (spots_pr (up (up hI))) (l.and (b.not.and
      (((eq_pr u (c 50)).and ((le_pr (add_pr v (c_pr 1)) (t 10)).and (le_pr (t 10) (add_pr v (c_pr 2))))).or
       ((le_pr (c 50) (add_pr u (c_pr 2))).and ((le_pr u (c 52)).and (eq_pr (add_pr v (c_pr 3)) (t 10)))))))))
  have K : PrimrecPred fun a => Knob (I a) (x a) (y a) :=
    ex_pr (c_pr 4) (ex_pr (M_pr (up hI)) (ex_pr (spots_pr (up (up hI))) (l.and (b.and
      (((eq_pr u (c 50)).and ((le_pr (t 10) v).and (le_pr v (t 11)))).or
       ((le_pr (c 50) (add_pr u (c_pr 2))).and ((le_pr u (c 52)).and (eq_pr v (t 12)))))))))
  exact (((le_pr (c_pr 3) hx).and ((lt_pr hx (add_pr (W_pr hI) (c_pr 3))).and ((le_pr (c_pr 3) hy).and
    (lt_pr hy (add_pr (H_pr hI) (c_pr 3)))))).and D.not).or K

/-- **The polyomino is computed from the input.** -/
theorem cells_pr : Primrec cells := by
  have i : Primrec fun q : (Input × ℕ) × ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have x : Primrec fun q : (Input × ℕ) × ℕ => q.1.2 := Primrec.snd.comp Primrec.fst
  have y : Primrec fun q : (Input × ℕ) × ℕ => q.2 := Primrec.snd
  refine Primrec.list_flatMap (Primrec.list_range.comp (add_pr (W_pr Primrec.id) (c_pr 6))) ?_
  refine Primrec.list_flatMap (Primrec.list_range.comp (add_pr (H_pr Primrec.fst) (c_pr 6))) ?_
  exact Primrec.ite (InP_pr i x y) (one (Primrec.pair x y)) (Primrec.const [])
end
end TwoPoly

open LeanWang StickPolyhex StickPolyhex.ABSim

namespace TwoPoly
open SquareStick

/-! ### The list describes the polyomino of `Grd.ofStick` -/

def sd : ℕ → Side | 0 => .t | 1 => .r | 2 => .b | _ => .l
theorem sd_surj (s : Side) : ∃ σ < 4, sd σ = s := by
  cases s
  · exact ⟨0, by omega, rfl⟩
  · exact ⟨1, by omega, rfl⟩
  · exact ⟨2, by omega, rfl⟩
  · exact ⟨3, by omega, rfl⟩
theorem sn_sd {σ : ℕ} (h : σ < 4) : Grd.sn (sd σ) = σ := by
  rcases (by omega : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3) with rfl | rfl | rfl | rfl <;> rfl
theorem sd_inj {σ τ : ℕ} (h : σ < 4) (h' : τ < 4) (e : sd σ = sd τ) : σ = τ := by
  have := congrArg Grd.sn e; rw [sn_sd h, sn_sd h'] at this; exact_mod_cast this
theorem len_sd {m σ : ℕ} (h : σ < 4) : (Grd.stk m).len (sd σ) = len m σ := by
  rcases (by omega : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3) with rfl | rfl | rfl | rfl <;> simp [sd, len, Grd.stk, Prof.len]
theorem len_lt {m σ p : ℕ} (h : p < len m σ) : p < 2*m + 2 := by unfold len at h; split at h <;> omega

theorem shift_iff' (I : Input) (a : ℕ) : shift I ((a : ℤ) - 2*(I.1 : ℤ)) ↔
    (2*I.1 ≤ a ∧ (true, a - 2*I.1) ∈ I.2.2) ∨ (a ≤ 2*I.1 ∧ (false, 2*I.1 - a) ∈ I.2.2) := by
  constructor
  · rintro ⟨n, ⟨h, e⟩ | ⟨h, e⟩⟩
    · exact Or.inl ⟨by omega, by rwa [show a - 2*I.1 = n by omega]⟩
    · exact Or.inr ⟨by omega, by rwa [show 2*I.1 - a = n by omega]⟩
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact ⟨_, Or.inl ⟨h', by omega⟩⟩
    · exact ⟨_, Or.inr ⟨h', by omega⟩⟩

theorem allowed_iff (I : Input) (a b c : Bool) (n : ℕ) : allowed I a b c n ↔ (a, b, c, n) ∈ I.2.1 := by
  constructor
  · rintro ⟨k, e, h⟩; rwa [show n = k by exact_mod_cast e]
  · intro h; exact ⟨n, rfl, h⟩

theorem LL_iff (I : Input) (p p' : ℕ) {e : ℕ} (he : e < 2) :
    LL I p p' e ↔ Grd.LL I.1 (shift I) p p' (decide (e = 1)) := by
  unfold LL Grd.LL
  have s := shift_iff' I (p + p' + 1)
  rw [show (((p + p' + 1 : ℕ) : ℤ)) - 2*(I.1 : ℤ) = (p : ℤ) + p' + 1 - 2*(I.1 : ℤ) by push_cast; ring] at s
  rw [s]
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
  · simp only [Nat.zero_ne_one, false_and, false_or, true_and, decide_false, Bool.false_eq_true]
    exact or_congr (by omega) (and_congr (by omega) Iff.rfl)
  · simp

theorem EL_iff (I : Input) (hm : 1 ≤ I.1) (a b : Bool) {p p' e : ℕ} (hp : p < 2) (hp' : p' < 2*I.1) (he : e < 2) :
    EL I a p b p' e ↔ Grd.EL I.1 (allowed I) a p b p' (decide (e = 1)) := by
  have hd : ((dl p e : ℕ) : ℤ) = if decide (e = 1) = true then (p : ℤ) else 1 - p := by
    unfold dl; by_cases h : e = 1 <;> simp [h]; omega
  have hd2 : dl p e < 2 := by unfold dl; split <;> omega
  unfold Grd.EL
  rw [← hd]
  unfold EL
  by_cases r : p' < dl p e ∨ 2*I.1 - 2 + dl p e < p'
  · constructor
    · intro _ q hq q0 q1; exfalso; cases b <;> simp at hq <;> omega
    · intro _; rcases r with r | r
      · exact Or.inl r
      · exact Or.inr (Or.inl r)
  · have hs : ((st I.1 p b p' e : ℕ) : ℤ) = if b = true then (p' : ℤ) - (dl p e : ℕ) else 2*(I.1 : ℤ) - 2 - ((p' : ℤ) - (dl p e : ℕ)) := by
      unfold st; cases b <;> simp <;> omega
    have hr : st I.1 p b p' e ≤ 2*I.1 - 2 := by unfold st; cases b <;> simp <;> omega
    rw [← hs]
    generalize st I.1 p b p' e = q at *
    have R : ∀ {X Y : Prop}, (∀ z : ℤ, z = (q : ℤ) → 0 ≤ z → z ≤ 2*(I.1 : ℤ) - 2 → (z % 2 = 0 → X) ∧
        (z % 2 = 1 → allowed I b a (!decide (e = 1)) ((z - 1)/2))) ↔
        (((q : ℤ) % 2 = 0 → X) ∧ ((q : ℤ) % 2 = 1 → allowed I b a (!decide (e = 1)) (((q : ℤ) - 1)/2))) := by
      intro X _
      exact ⟨fun h => h _ rfl (by omega) (by omega), fun h z hz _ _ => by subst hz; exact h⟩
    rw [R (Y := True)]
    push Not at r
    rcases Nat.mod_two_eq_zero_or_one q with o | o
    · have o' : (q : ℤ) % 2 = 0 := by omega
      simp only [o, o', true_and, forall_true_left, false_and, or_false, Nat.zero_ne_one, zero_ne_one, false_implies, and_true,
        not_lt.2 r.1, not_lt.2 r.2, false_or]
      rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;> cases a <;> cases b <;> simp
    · have o' : (q : ℤ) % 2 = 1 := by omega
      have k : ((q : ℤ) - 1)/2 = (((q - 1)/2 : ℕ) : ℤ) := by omega
      rw [k]
      simp only [o, o', true_and, forall_true_left, false_and, false_or, one_ne_zero, false_implies, allowed_iff,
        not_lt.2 r.1, not_lt.2 r.2]
      rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;> simp

theorem Good_iff (I : Input) (hm : 1 ≤ I.1) {σ p σ' p' e : ℕ} (hs : σ < 4) (hs' : σ' < 4) (hp : p < len I.1 σ) (hp' : p' < len I.1 σ')
    (he : e < 2) : Good I σ p σ' p' e ↔ Grd.Good I.1 (allowed I) (shift I) (sd σ) p (sd σ') p' (decide (e = 1)) := by
  rcases (by omega : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3) with rfl | rfl | rfl | rfl <;>
  rcases (by omega : σ' = 0 ∨ σ' = 1 ∨ σ' = 2 ∨ σ' = 3) with rfl | rfl | rfl | rfl <;>
  simp [len] at hp hp' <;> simp only [Good, Grd.Good, sd] <;> norm_num
  · exact EL_iff I hm _ _ (by omega) (by omega) he
  · exact LL_iff I p p' he
  · exact EL_iff I hm _ _ (by omega) (by omega) he
  · exact EL_iff I hm _ _ (by omega) (by omega) he
  · exact EL_iff I hm _ _ (by omega) (by omega) he
  · exact LL_iff I p' p he
  · exact EL_iff I hm _ _ (by omega) (by omega) he
  · omega
  · exact EL_iff I hm _ _ (by omega) (by omega) he
  · exact EL_iff I hm _ _ (by omega) (by omega) he
  · exact EL_iff I hm _ _ (by omega) (by omega) he

/-- The grid data of the input. -/
abbrev grd (I : Input) : Grd := Grd.ofStick I.1 (allowed I) (shift I)

theorem code_cast {M σ p σ' p' e : ℕ} (hs : σ < 4) (hs' : σ' < 4) (he : e < 2) :
    ((code M σ p σ' p' e : ℕ) : ℤ) = Grd.code M (sd σ) p (sd σ') p' (decide (e = 1)) := by
  unfold code Grd.code
  rw [sn_sd hs, sn_sd hs']
  rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl <;> simp
theorem codes_cast (M : ℕ) : ((codes M : ℕ) : ℤ) = Grd.codes M := by unfold codes Grd.codes; push_cast; ring
theorem N_cast (I : Input) : (grd I).N = (spots I : ℕ) := by
  show 2 * Grd.codes (2*(I.1 : ℤ) + 2) = _
  unfold spots; push_cast; rw [codes_cast]; push_cast; rfl
theorem E_cast (I : Input) : (grd I).E = (E I : ℕ) := by unfold Grd.E E; rw [N_cast]; push_cast; ring
theorem W_cast (I : Input) : (grd I).big.W = (W I : ℕ) := by
  show (grd I).E * (2 * (I.1 : ℤ)) = _; unfold W; rw [E_cast]; push_cast; ring
theorem H_cast (I : Input) : (grd I).big.H = (H I : ℕ) := by
  show (grd I).E * 2 = _; unfold H; rw [E_cast]; push_cast; ring

theorem Bump_iff (I : Input) (hm : 1 ≤ I.1) {σ p k : ℕ} (hs : σ < 4) : Bump I σ p k ↔ (grd I).bm (sd σ) p k := by
  have M : ((2*I.1 + 2 : ℕ) : ℤ) = 2*(I.1 : ℤ) + 2 := by push_cast; ring
  have N := N_cast I
  change 2 * Grd.codes (2*(I.1 : ℤ) + 2) = _ at N
  constructor
  · rintro ⟨σ1, h1, p1, -, σ2, h2, p2, -, e, he, l1, l2, g, h⟩
    have c := code_cast (M := 2*I.1+2) (p := p1) (p' := p2) h1 h2 he
    rw [M] at c
    refine ⟨sd σ1, p1, sd σ2, p2, decide (e = 1), ⟨by omega, by rw [len_sd h1]; exact_mod_cast l1⟩,
      ⟨by omega, by rw [len_sd h2]; exact_mod_cast l2⟩, fun g' => g ((Good_iff I hm h1 h2 l1 l2 he).2 g'), ?_⟩
    rcases h with ⟨h, h'⟩ | ⟨h, rfl, rfl, rfl⟩
    · refine Or.inl ⟨by rw [← c]; exact_mod_cast h, ?_⟩
      rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl, rfl⟩
    · exact Or.inr ⟨by rw [← c, N]; omega, rfl, rfl, rfl⟩
  · rintro ⟨s1, q1, s2, q2, f, ⟨a1, a2⟩, ⟨b1, b2⟩, g, h⟩
    obtain ⟨σ1, h1, rfl⟩ := sd_surj s1; obtain ⟨σ2, h2, rfl⟩ := sd_surj s2
    obtain ⟨p1, rfl⟩ := Int.eq_ofNat_of_zero_le a1; obtain ⟨p2, rfl⟩ := Int.eq_ofNat_of_zero_le b1
    rw [len_sd h1] at a2; rw [len_sd h2] at b2
    have a2 : p1 < len I.1 σ1 := by exact_mod_cast a2
    have b2 : p2 < len I.1 σ2 := by exact_mod_cast b2
    obtain ⟨e, he, rfl⟩ : ∃ e < 2, f = decide (e = 1) := by
      cases f
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
    have c := code_cast (M := 2*I.1+2) (p := p1) (p' := p2) h1 h2 he
    rw [M] at c
    refine ⟨σ1, h1, p1, len_lt a2, σ2, h2, p2, len_lt b2, e, he, a2, b2, fun g' => g ((Good_iff I hm h1 h2 a2 b2 he).1 g'), ?_⟩
    rcases h with ⟨h, h'⟩ | ⟨h, h3, h4, h5⟩
    · refine Or.inl ⟨by rw [← c] at h; exact_mod_cast h, ?_⟩
      rcases h' with ⟨h4, h5⟩ | ⟨h3, h4, h5⟩
      · exact Or.inl ⟨sd_inj hs h1 h4, by exact_mod_cast h5⟩
      · exact Or.inr ⟨by simpa using h3, sd_inj hs h2 h4, by exact_mod_cast h5⟩
    · refine Or.inr ⟨by rw [← c, N] at h; omega, ?_, sd_inj hs h2 h4, by exact_mod_cast h5⟩
      have : ¬ e = 1 := by simpa using h3
      omega

theorem U_cast (I : Input) {σ x y : ℕ} (hs : σ < 4) (hx : x < W I + 6) (hy : y < H I + 6) :
    ((U I σ x y : ℕ) : ℤ) = (grd I).big.U (sd σ) ((x : ℤ) - 3) ((y : ℤ) - 3) + 10 := by
  rcases (by omega : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3) with rfl | rfl | rfl | rfl <;>
    simp [U, sd, Prof.U, W_cast, H_cast] <;> omega
theorem V_cast (I : Input) {σ x y : ℕ} (hs : σ < 4) (hx : x < W I + 6) (hy : y < H I + 6) :
    ((V I σ x y : ℕ) : ℤ) = (grd I).big.V (sd σ) ((x : ℤ) - 3) ((y : ℤ) - 3) + (H I + W I + 10 : ℕ) := by
  rcases (by omega : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3) with rfl | rfl | rfl | rfl <;>
    simp [V, sd, Prof.V, W_cast, H_cast] <;> omega

/-- The spots with natural numbers. -/
theorem spot_ex (I : Input) (hm : 1 ≤ I.1) (B : Prop → Prop) (hB : ∀ {p q : Prop}, (p ↔ q) → (B p ↔ B q)) (F : Side → ℤ → Prop) :
    (∃ s u, (grd I).big.sp s u ∧ B ((grd I).big.bp s u) ∧ F s u) ↔
    ∃ σ < 4, ∃ p < 2*I.1 + 2, ∃ k < spots I, p < len I.1 σ ∧ B (Bump I σ p k) ∧ F (sd σ) ((E I * p + 40 + 20*k : ℕ) : ℤ) := by
  have O : (grd I).Ok := Grd.ofStick_ok (by exact_mod_cast hm)
  have L : ∀ s, (grd I).unit.len s = (Grd.stk I.1).len s := by intro s; cases s <;> rfl
  constructor
  · rintro ⟨s, u, ⟨p, k, a, rfl⟩, b, f⟩
    have b := (hB (O.bump_iff a)).1 b
    obtain ⟨p0, p1, k0, k1⟩ := a
    obtain ⟨σ, hs, rfl⟩ := sd_surj s
    obtain ⟨p, rfl⟩ := Int.eq_ofNat_of_zero_le p0; obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le k0
    rw [L, len_sd hs] at p1
    have p1 : p < len I.1 σ := by exact_mod_cast p1
    rw [N_cast] at k1
    refine ⟨σ, hs, p, len_lt p1, k, by exact_mod_cast k1, p1, (hB (Bump_iff I hm hs)).2 b, ?_⟩
    rw [E_cast] at f; push_cast; exact f
  · rintro ⟨σ, hs, p, -, k, k1, p1, b, f⟩
    have a : (grd I).Spot (sd σ) p k :=
      ⟨by omega, by rw [L, len_sd hs]; exact_mod_cast p1, by omega, by rw [N_cast]; exact_mod_cast k1⟩
    refine ⟨sd σ, _, ⟨p, k, a, rfl⟩, (hB (O.bump_iff a)).2 ((hB (Bump_iff I hm hs)).1 b), ?_⟩
    rw [E_cast]; push_cast at f; exact f

theorem InP_iff (I : Input) (hm : 1 ≤ I.1) {x y : ℕ} (hx : x < W I + 6) (hy : y < H I + 6) :
    InP I x y ↔ (grd I).big.P ((x : ℤ) - 3) ((y : ℤ) - 3) := by
  have D : Dent I x y ↔ (grd I).big.hole ((x : ℤ) - 3) ((y : ℤ) - 3) := by
    unfold Dent Prof.hole
    rw [spot_ex I hm (fun p => ¬ p) (fun h => not_congr h)
      (fun s u => hf ((grd I).big.U s ((x : ℤ) - 3) ((y : ℤ) - 3) - u) (-1 - (grd I).big.V s ((x : ℤ) - 3) ((y : ℤ) - 3)))]
    refine exists_congr fun σ => and_congr_right fun hs => exists_congr fun p => and_congr_right fun _ => exists_congr fun k =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    have u := U_cast I hs hx hy; have v := V_cast I hs hx hy
    generalize E I * p = z
    unfold hf; omega
  have K : Knob I x y ↔ (grd I).big.knob ((x : ℤ) - 3) ((y : ℤ) - 3) := by
    unfold Knob Prof.knob
    rw [spot_ex I hm (fun p => p) (fun h => h)
      (fun s u => hf ((grd I).big.U s ((x : ℤ) - 3) ((y : ℤ) - 3) - u) ((grd I).big.V s ((x : ℤ) - 3) ((y : ℤ) - 3)))]
    refine exists_congr fun σ => and_congr_right fun hs => exists_congr fun p => and_congr_right fun _ => exists_congr fun k =>
      and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
    have u := U_cast I hs hx hy; have v := V_cast I hs hx hy
    generalize E I * p = z
    unfold hf; omega
  unfold InP Prof.P Prof.body
  rw [D, K, W_cast, H_cast]
  exact or_congr (and_congr (by omega) Iff.rfl) Iff.rfl

theorem P_bd (I : Input) (hm : 1 ≤ I.1) {x y : ℤ} (h : (grd I).big.P x y) : -3 ≤ x ∧ x < W I + 3 ∧ -3 ≤ y ∧ y < H I + 3 := by
  have O : (grd I).big.Ok := (Grd.ofStick_ok (by exact_mod_cast hm)).big
  rw [← W_cast, ← H_cast]
  rcases h with ⟨h, -⟩ | ⟨s, u, hs, -, h⟩
  · unfold Prof.body at h; omega
  · have := Prof.hf_bd h; have := O.rng hs; have := O.hW; have := O.hH
    cases s <;> simp only [Prof.U, Prof.V, Prof.len] at * <;> omega

/-! ### The statement -/

/-- The set of cells of a list. -/
def cellSet (L : List (ℕ × ℕ)) : Cells := fun x y => ∃ c ∈ L, x = (c.1 : ℤ) ∧ y = (c.2 : ℤ)

/-- Two cells share an edge. -/
def Adj (a b : ℕ × ℕ) : Prop := (a.1 = b.1 ∧ (a.2 = b.2 + 1 ∨ b.2 = a.2 + 1)) ∨ (a.2 = b.2 ∧ (a.1 = b.1 + 1 ∨ b.1 = a.1 + 1))

/-- A polyomino: a nonempty list of cells, any two linked by a path of cells sharing edges. -/
def Connected (L : List (ℕ × ℕ)) : Prop := L ≠ [] ∧ ∀ a ∈ L, ∀ b ∈ L, Relation.ReflTransGen (fun a b => b ∈ L ∧ Adj a b) a b

/-- The fixed second polyomino: 14 cells in the shape of the letter I. -/
def filler : List (ℕ × ℕ) :=
  [(0,0), (1,0), (2,0), (3,0), (4,0), (2,1), (2,2), (2,3), (2,4), (0,5), (1,5), (2,5), (3,5), (4,5)]

theorem cellSet_cells (I : Input) (hm : 1 ≤ I.1) (x y : ℤ) : cellSet (cells I) x y ↔ (grd I).big.P (x - 3) (y - 3) := by
  constructor
  · rintro ⟨⟨a, b⟩, h, rfl, rfl⟩
    obtain ⟨h1, h2, h3⟩ := (mem_cells I a b).1 h
    exact (InP_iff I hm h1 h2).1 h3
  · intro h
    have bd := P_bd I hm h
    obtain ⟨a, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ x by omega); obtain ⟨b, rfl⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ y by omega)
    exact ⟨(a, b), (mem_cells I a b).2 ⟨by omega, by omega, (InP_iff I hm (by omega) (by omega)).2 h⟩, rfl, rfl⟩

theorem cellSet_filler (x y : ℤ) : cellSet filler x y ↔ full (x - 2) (y - 3) := by
  simp only [cellSet, filler, List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left, full, hf]
  omega

theorem copy_shift {K K' t : Cells} (a b : ℤ) (h : ∀ x y, K' x y ↔ K (x - a) (y - b)) : Copy K' t ↔ Copy K t := by
  constructor
  · intro k
    obtain ⟨g, k⟩ := copy_iff.1 k
    refine copy_iff.2 ⟨⟨g.sw, g.ex, g.ey, g.tx - a, g.ty - b⟩, fun x y => ?_⟩
    rw [k, h]; simp only [Iso.X, Iso.Y]; rw [show ∀ u v w : ℤ, u + v - w = u - w + v by intros; ring, show ∀ u v w : ℤ, u + v - w = u - w + v by intros; ring]
  · intro k
    obtain ⟨g, k⟩ := copy_iff.1 k
    refine copy_iff.2 ⟨⟨g.sw, g.ex, g.ey, g.tx + a, g.ty + b⟩, fun x y => ?_⟩
    rw [k, h]; simp only [Iso.X, Iso.Y]; rw [show ∀ u v w : ℤ, u + w + v - w = u + v by intros; ring, show ∀ u v w : ℤ, u + w + v - w = u + v by intros; ring]

theorem tiles_iff (I : Input) (hm : 1 ≤ I.1) : Tiles I ↔ TilePlane (cellSet (cells I)) (cellSet filler) := by
  unfold Tiles
  rw [Grd.stick_iff (by exact_mod_cast hm)]
  unfold TilePlane
  refine exists_congr fun F => and_congr (forall_congr' fun t => imp_congr Iff.rfl ?_) Iff.rfl
  exact or_congr (copy_shift 3 3 (cellSet_cells I hm)).symm (copy_shift 2 3 cellSet_filler).symm

/-- **The polyomino is connected.** -/
theorem connected (I : Input) (hm : 1 ≤ I.1) : Connected (cells I) := by
  have O : (grd I).big.Ok := (Grd.ofStick_ok (by exact_mod_cast hm)).big
  have mem : ∀ {a b : ℕ}, (a, b) ∈ cells I ↔ (grd I).big.P ((a : ℤ) - 3) ((b : ℤ) - 3) := by
    intro a b; rw [← cellSet_cells I hm]
    constructor
    · intro h; exact ⟨_, h, rfl, rfl⟩
    · rintro ⟨⟨c, d⟩, h, h1, h2⟩
      have h1 : a = c := by exact_mod_cast h1
      have h2 : b = d := by exact_mod_cast h2
      rw [h1, h2]; exact h
  constructor
  · have : (6, 6) ∈ cells I := by
      have := O.hW; have := O.hH
      have := Grd.deep (Q := (grd I).big) (x := 3) (y := 3) (by omega)
      exact mem.2 (by norm_num; exact this)
    exact List.ne_nil_of_mem this
  · rintro ⟨a, b⟩ ha ⟨c, d⟩ hc
    have L := O.linked (mem.1 ha) (mem.1 hc)
    have key : ∀ {u v : ℤ}, Lk (grd I).big.P ((a : ℤ) - 3) ((b : ℤ) - 3) u v → ∀ c d : ℕ, u = (c : ℤ) - 3 → v = (d : ℤ) - 3 →
        Relation.ReflTransGen (fun a b => b ∈ cells I ∧ Adj a b) (a, b) (c, d) := by
      intro u v L
      induction L with
      | refl _ => intro c d h1 h2; obtain rfl : a = c := by omega
                  obtain rfl : b = d := by omega
                  exact .refl
      | @step u v u' v' L' k n ih =>
        intro c d h1 h2
        have bd := P_bd I hm L'.right_mem
        obtain ⟨u0, hu⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ u + 3 by omega)
        obtain ⟨v0, hv⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ v + 3 by omega)
        refine (ih u0 v0 (by omega) (by omega)).tail ⟨mem.2 (by rw [← h1, ← h2]; exact k), ?_⟩
        unfold Nbr at n; unfold Adj; simp only; omega
    exact key L c d rfl rfl

instance (a b : ℕ × ℕ) : Decidable (Adj a b) := by unfold Adj; infer_instance

theorem filler_connected : Connected filler := by
  refine ⟨by simp [filler], ?_⟩
  -- every cell has a neighbour nearer to the cell (2, 2)
  let nx : ℕ × ℕ → ℕ × ℕ := fun a => if a.1 = 2 then (if a.2 < 2 then (2, a.2 + 1) else (2, a.2 - 1)) else
    if a.1 < 2 then (a.1 + 1, a.2) else (a.1 - 1, a.2)
  let rk : ℕ × ℕ → ℕ := fun a => (a.1 - 2) + (2 - a.1) + (a.2 - 2) + (2 - a.2)
  have st : ∀ a ∈ filler, a = (2, 2) ∨ (nx a ∈ filler ∧ Adj a (nx a) ∧ Adj (nx a) a ∧ rk (nx a) < rk a) := by decide
  have key : ∀ n, ∀ a ∈ filler, rk a = n → Relation.ReflTransGen (fun a b => b ∈ filler ∧ Adj a b) a (2, 2) ∧
      Relation.ReflTransGen (fun a b => b ∈ filler ∧ Adj a b) (2, 2) a := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro a ha hn
      rcases st a ha with rfl | ⟨h1, h2, h3, h4⟩
      · exact ⟨.refl, .refl⟩
      · have := ih _ (hn ▸ h4) _ h1 rfl
        exact ⟨.head ⟨h1, h2⟩ this.1, this.2.tail ⟨ha, h3⟩⟩
  exact fun a ha b hb => (key _ a ha rfl).1.trans (key _ b hb rfl).2

/-- The polyomino of a Wang tile set. -/
def poly (T : TileSet) : List (ℕ × ℕ) := cells (toInput (reduceSpecData T))

theorem poly_computable : Computable poly := (cells_pr.comp (toInput_pr.comp reduceSpecData_primrec)).to_comp

theorem poly_ok (T : TileSet) : 1 ≤ (toInput (reduceSpecData T)).1 := by
  show 1 ≤ _ * _ + 1; omega

/-- **Reduction.**  A Wang tile set tiles the plane exactly when its connected polyomino and the filler do. -/
theorem poly_iff (T : TileSet) : Connected (poly T) ∧ (TilesPlane T ↔ TilePlane (cellSet (poly T)) (cellSet filler)) :=
  ⟨connected _ (poly_ok T), (reduction T).trans (tiles_iff _ (poly_ok T))⟩

/-- If Wang tiling is undecidable (Berger 1966), no algorithm decides, for every connected polyomino `P`, whether copies of
`P` and of the 14-cell filler tile the plane. -/
theorem two_of_wang (h : ¬ ComputablePred TilesPlane) :
    ¬ ∃ d : List (ℕ × ℕ) → Bool, Computable d ∧ ∀ P, Connected P → (d P = true ↔ TilePlane (cellSet P) (cellSet filler)) := by
  rintro ⟨d, hd, H⟩
  refine h ?_
  have e : ∀ T, d (poly T) = true ↔ TilesPlane T := fun T => (H _ (poly_iff T).1).trans (poly_iff T).2.symm
  classical
  refine ⟨inferInstance, (hd.comp poly_computable).of_eq fun T => ?_⟩
  by_cases t : TilesPlane T
  · rw [(e T).2 t]; simp [t]
  · have : d (poly T) = false := by rw [← Bool.not_eq_true]; exact fun k => t ((e T).1 k)
    rw [this]; simp [t]

/-- **Two connected polyominoes: tiling the plane is undecidable**, even when one of them is fixed.  Tiles may be moved,
turned by quarter turns and reflected.  The undecidability of Wang tiling is `lean-wang`'s, whose proof uses `native_decide`. -/
theorem two_undecidable :
    ¬ ∃ d : List (ℕ × ℕ) → Bool, Computable d ∧ ∀ P, Connected P → (d P = true ↔ TilePlane (cellSet P) (cellSet filler)) :=
  two_of_wang LeanWang.domino_problem_undecidable

/-- The same with both polyominoes as input. -/
theorem pair_of_wang (h : ¬ ComputablePred TilesPlane) :
    ¬ ∃ d : List (ℕ × ℕ) × List (ℕ × ℕ) → Bool, Computable d ∧
      ∀ P Q, Connected P → Connected Q → (d (P, Q) = true ↔ TilePlane (cellSet P) (cellSet Q)) := by
  rintro ⟨d, hd, H⟩
  exact two_of_wang h ⟨fun P => d (P, filler), hd.comp (Computable.id.pair (Computable.const filler)),
    fun P hP => H P filler hP filler_connected⟩

/-- **No algorithm decides, for every two connected polyominoes, whether their copies tile the plane.** -/
theorem pair_undecidable :
    ¬ ∃ d : List (ℕ × ℕ) × List (ℕ × ℕ) → Bool, Computable d ∧
      ∀ P Q, Connected P → Connected Q → (d (P, Q) = true ↔ TilePlane (cellSet P) (cellSet Q)) :=
  pair_of_wang LeanWang.domino_problem_undecidable

/-! ### Checks of the statement -/

/-- Unit squares tile, so `TilePlane` can hold. -/
theorem square_tiles : TilePlane (cellSet [(0, 0)]) (cellSet filler) := by
  refine ⟨fun t => ∃ a b : ℤ, ∀ x y, t x y ↔ (x = a ∧ y = b), ?_, ?_⟩
  · rintro t ⟨a, b, h⟩
    refine Or.inl ⟨⟨false, true, true, a, b⟩, fun x y => ?_⟩
    rw [h]; simp [cellSet, Iso.X, Iso.Y, sgn]; omega
  · intro x y
    refine ⟨fun u v => u = x ∧ v = y, ⟨⟨x, y, fun _ _ => Iff.rfl⟩, rfl, rfl⟩, ?_⟩
    rintro t ⟨a, b, h⟩ k
    obtain ⟨rfl, rfl⟩ := (h x y).1 k
    funext u v; exact propext (h u v)

/-- The filler alone does not tile, so `TilePlane` can fail, and every tiling by the two tiles uses the first one. -/
theorem filler_alone : ¬ TilePlane (cellSet filler) (cellSet filler) := by
  rintro ⟨F, hF, cov⟩
  have hc : ∀ t, F t → Copy full t := fun t h => (copy_shift 2 3 cellSet_filler).1 ((hF t h).elim id id)
  let Q : Prof := ⟨0, 0, fun _ _ => False, fun _ _ => False⟩
  have em : ∀ x y, ¬ Q.P x y := by
    rintro x y (⟨⟨h1, h2, -, -⟩, -⟩ | ⟨_, _, h, -⟩)
    · exact absurd h2 (not_lt.2 h1)
    · exact h
  obtain ⟨R, T⟩ := Grd.to_tl (Q := Q) ⟨F, fun t h => Or.inr (hc t h), cov⟩
  have T' : Q.Tl fun κ g => κ = false ∧ R κ g := by
    constructor
    · intro x y
      obtain ⟨κ, g, r, h⟩ := T.cov x y
      cases κ
      · exact ⟨false, g, ⟨rfl, r⟩, h⟩
      · exact (em _ _ h).elim
    · intro x y κ g κ' g' r h r' h'; exact T.uniq r.2 h r'.2 h'
  obtain ⟨g, r, -⟩ := Grd.some_copy T'
  exact absurd r (by decide)

end TwoPoly

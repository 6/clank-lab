import Seed

namespace TwoAnchors
open Finset
open scoped Classical
variable {V : Type} {R : Ranks V} {S : Finset V} {K : Paint V} {n : ℕ}

def Ranks.pos (R : Ranks V) (n : ℕ) (o b i : V) :=
  if R.atV o i < R.atV o b then R.atV o i + n else R.atV o i

def Numbered (R : Ranks V) (n : ℕ) := ∀ o i, R.atV o i < n

theorem Ranks.bound (h : Numbered R n) (a b i : V) : R.pos n a b i < 2*n := by
  have hi := h a i
  unfold Ranks.pos
  split <;> omega

theorem Ranks.inj_pos (h : Numbered R n) (a b : V) : Function.Injective (R.pos n a b) := by
  intro i j he
  have hi := h a i
  have hj := h a j
  apply R.inj a
  unfold Ranks.pos at he
  split at he <;> split at he <;> omega

theorem Ranks.cut (h : Numbered R n) (a b i j : V) :
    R.cmp a b i j = true ↔ R.pos n a b i < R.pos n a b j := by
  have hi := h a i
  have hj := h a j
  unfold Ranks.cmp Ranks.earlier Ranks.pos
  by_cases hi' : R.atV a i < R.atV a b <;> by_cases hj' : R.atV a j < R.atV a b <;>
    by_cases hij : R.atV a i < R.atV a j <;> simp [hi', hj', hij] <;> omega

theorem Ranks.turn (R : Ranks V) (a : V) {x b y : V}
    (h₁ : x ≠ b) (h₂ : x ≠ y) (h₃ : b ≠ y) :
    R.cmp a x b y = !(R.cmp a b x y) := by
  have hi := (R.inj a).ne h₁
  have hj := (R.inj a).ne h₂
  have hk := (R.inj a).ne h₃
  unfold Ranks.cmp Ranks.earlier
  rcases lt_or_gt_of_ne hi with i | i <;> rcases lt_or_gt_of_ne hj with j | j <;>
    rcases lt_or_gt_of_ne hk with k | k <;> simp [i, j, k, i.not_gt, j.not_gt, k.not_gt]

def Clean (S : Finset V) (K : Paint V) : Prop :=
  ∀ a ∈ S, ∀ x ∈ S, a ≠ x → ∀ v, ∀ y ∈ K a x v, y ∈ S ∧ a ≠ y ∧ x ≠ y

def Link (R : Ranks V) (K : Paint V) (o b : V) (v : Bool) (x y : V) :=
  y ∈ K o x v ∧ R.agree o x b y

/-- The rows form a block between the two sets of columns when ordered after
    b at o. True columns are earlier in this order, false columns later. -/
structure Strips (S : Finset V) (R : Ranks V) (o b : V) (X : Finset V)
    (T : Bool → Finset V) : Prop where
  row : ∀ x ∈ X, x ∈ S ∧ o ≠ x ∧ x ≠ b
  col : ∀ u, ∀ y ∈ T u, y ∈ S ∧ o ≠ y ∧ b ≠ y
  sep : ∀ u x, x ∈ X → ∀ y ∈ T u, side u (R.pos S.card o b y) (R.pos S.card o b x)

def density := 268435456

theorem block (num : Numbered R S.card) (hcov : Covered S K (2*(S.card/4096)))
    (hclean : Clean S K) (hn : 4096 ≤ S.card) :
    ∃ o ∈ S, ∃ b ∈ S, o ≠ b ∧ ∃ (v : Bool) (X : Finset V) (T : Bool → Finset V),
      Strips S R o b X T ∧ S.card ≤ 2*density*X.card ∧
      ∀ u x, x ∈ X → S.card ≤ density * ((T u).filter (Link R K o b v x)).card := by
  let w := S.card/4096
  have wp : 0 < w := by unfold w; omega
  have lo : 2048*(2*w) ≤ S.card := by unfold w; omega
  have hi : S.card ≤ 8192*w := by unfold w; omega
  have sub (o) (ho : o ∈ S) (x) (hx : x ∈ S) (hox : o ≠ x) (v) : K o x v ⊆ S :=
    fun y hy => (hclean o ho x hx hox v y hy).1
  obtain ⟨o, ho, b, hb, v, W, hw, cnt, hm⟩ := focus R hcov sub lo (by omega)
  change 2*w ≤ 8*W.card at cnt
  let r := R.pos S.card o b
  let f := fun i => r i / w
  have maps (x) (_ : x ∈ W) : f x ∈ range 16384 := by
    have h' : r x < 2*S.card := Ranks.bound num _ _ _
    exact mem_range.mpr ((Nat.div_lt_iff_lt_mul wp).mpr (by omega))
  obtain ⟨k, _, X, hx, eq, size⟩ := bigCell W _ (nonempty_range_iff.mpr (by decide)) f maps
  rw [card_range] at size
  have enough : S.card ≤ 2*density*X.card := by unfold density; omega
  have info (x) (h : x ∈ X) :
      x ∈ S ∧ o ≠ x ∧ x ≠ b ∧ o ≠ b := by
    have hh := hm _ (hx h)
    have clean := hclean o ho x (hw (hx h)) hh.1 v b (mem_filter.mp hh.2).1
    exact ⟨hw (hx h), hh.1, clean.2.2, clean.2.1⟩
  obtain ⟨x₀, hx₀⟩ := card_pos.mp (show 0 < X.card by omega)
  let T := fun u => S.filter fun y => o ≠ y ∧ b ≠ y ∧ side u (f y) k
  let M := S.filter fun y => f y = k
  have cost : M.card ≤ w := by
    rw [← card_range w]
    apply card_le_card_of_injOn (fun i => r i % w)
    · exact fun _ _ => mem_range.mpr (Nat.mod_lt _ wp)
    intro i hi' j hj' he
    change r i % w = r j % w at he
    have hi'' : r i / w = k := (mem_filter.mp hi').2
    have hj'' : r j / w = k := (mem_filter.mp hj').2
    apply Ranks.inj_pos num o b
    change r i = r j
    rw [← Nat.mod_add_div (r i) w, ← Nat.mod_add_div (r j) w, he, hi'', hj'']
  refine ⟨o, ho, b, hb, (info _ hx₀).2.2.2, v, X, T, ?_, enough, ?_⟩
  · constructor
    · intro x h
      obtain ⟨h₁, h₂, h₃, _⟩ := info x h
      exact ⟨h₁,h₂,h₃⟩
    · intro u y h
      obtain ⟨h₁,h₂,h₃,_⟩ := mem_filter.mp h
      exact ⟨h₁,h₂,h₃⟩
    · intro u x h y h'
      have hs := (mem_filter.mp h').2.2.2
      rw [← eq _ h] at hs
      cases u
      · exact lt_of_not_ge fun l => (show f x < f y from hs).not_ge (Nat.div_le_div_right l)
      · exact lt_of_not_ge fun l => (show f y < f x from hs).not_ge (Nat.div_le_div_right l)
  intro u x h
  obtain ⟨hxs, hox, hxb, _⟩ := info x h
  let A := (K o x v).filter (R.charge o x u b)
  have count : 2*w ≤ A.card := (mem_filter.mp (hm x (hx h)).2).2 u
  have good : A \ M ⊆ (T u).filter (Link R K o b v x) := by
    intro y hy
    obtain ⟨hay, hmy⟩ := mem_sdiff.mp hy
    obtain ⟨hky, hby, hagree, hdir⟩ := mem_filter.mp hay
    obtain ⟨hys, hoy, hxy⟩ := hclean o ho x hxs hox v y hky
    have ne : f y ≠ k := fun he => hmy (mem_filter.mpr ⟨hys, he⟩)
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨hys,hoy,hby,?_⟩, hky,hagree⟩
    rw [R.turn o hxb hxy hby] at hdir
    have comp := Ranks.cut num o b x y
    cases u
    · have hh : r x < r y := comp.mp (by simpa using hdir)
      have eq' : f x ≤ f y := Nat.div_le_div_right hh.le
      exact lt_of_le_of_ne ((eq _ h) ▸ eq') ne.symm
    · have hh : r y ≤ r x := le_of_not_gt fun lt => by rw [comp.mpr lt] at hdir; exact Bool.false_ne_true hdir
      have eq' : f y ≤ f x := Nat.div_le_div_right hh
      exact lt_of_le_of_ne ((eq _ h) ▸ eq') ne
  have ht := (card_le_card_sdiff_add_card (s := A) (t := M)).trans
    (Nat.add_le_add (card_le_card good) cost)
  unfold density
  omega

#print axioms block
end TwoAnchors

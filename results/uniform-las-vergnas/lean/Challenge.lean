import Uniform

/-! Self-contained statement and axiom checks for the rank-53 uniform
oriented matroid on 96 elements with no mutation. All statements and
unit tests below are checked by `lake build`. -/

namespace Challenge

/-- A subset of `Fin n`, represented by its indicator function. -/
abbrev Subset (n : Nat) := Fin n → Bool

/-- Cardinality of a subset of `Fin n`. -/
def card {n : Nat} (s : Subset n) : Nat :=
  ((List.finRange n).filter s).length

/-- Insert a point into a subset of `Fin n`. -/
def insert {n : Nat} (s : Subset n) (i : Fin n) : Subset n :=
  fun j => s j || decide (i = j)

/-- Uniform three-term Grassmann-Plucker condition on a sign assignment
`f : Subset n → Bool` (`false` = `+1`, `true` = `-1`, XOR = product)
restricted to subsets of size `k`. For every `(k - 2)`-subset `u` and
every strictly increasing quartet `x < y < z < t` outside `u`, the three
signed products `p(x,y)p(z,t)`, `-p(x,z)p(y,t)`, `p(x,t)p(y,z)` are not
all equal, which in bit encoding is `a = b ∨ b = c`. -/
def UniformChirotope (k : Nat) (f : Subset n → Bool) : Prop :=
  ∀ (u : Subset n) (x y z t : Fin n), card u + 2 = k →
  x < y → y < z → z < t → ¬ u x → ¬ u y → ¬ u z → ¬ u t →
  let p := fun i j => f (insert (insert u i) j)
  let a := p x y ^^ p z t
  let b := p x z ^^ p y t
  let c := p x t ^^ p y z
  a = b ∨ b = c

/-- Negate the sign of a single subset `b` while leaving all other signs unchanged. -/
noncomputable def flipSign {n : Nat} (f : Subset n → Bool) (b u : Subset n) : Bool := by
  classical
  exact if u = b then !(f u) else f u

/-- Headline theorem: there exists a uniform rank-53 chirotope on `Fin 96`
such that reversing the sign of any single 53-subset breaks the uniform
three-term Grassmann-Plucker relations (so no 53-subset is a mutation). -/
theorem uniform_no_mutation :
    UniformChirotope 53 LV.witness ∧
    ∀ b : Subset 96, card b = 53 → ¬ UniformChirotope 53 (flipSign LV.witness b) :=
  LV.counterexample

/-- Wrapper combining `LV.onlyRow`, `LV.factor_of_flip`, and `LV.normalize` for Lemma 2. -/
theorem factor_D_of_flip {n : Nat} {A : LV.Board n} (law : LV.Laws A) (reg : LV.Regular A)
    (gp : LV.Grassmann A) (s : A.S) (lo : 0 < A.size s) (hi : A.size s < n)
    (fl : LV.rowGP (LV.flip A s) (A.size s)) :
    ∃ r c : A.E → Bool, ∀ x y, A.has s x → ¬ A.has s y → LV.D A s x y = (r x ^^ c y) :=
  LV.normalize (LV.factor_of_flip law reg gp s lo hi (LV.onlyRow reg gp s fl))

/-- Wrapper combining the four block identities of `Blocks.lean` for Lemma 3(i). -/
theorem four_blocks {n : Nat} {A : LV.Board n} (w : LV.Weight) (h : LV.Regular A)
    (u v : A.S) :
    (∀ x y, A.has u x → ¬ A.has u y →
      LV.D (LV.join A w) (u, v) (.inl x) (.inl y) = (LV.ll w (A.size u) (A.size v) ^^ LV.D A u x y)) ∧
    (∀ x y, A.has v x → ¬ A.has v y →
      LV.D (LV.join A w) (u, v) (.inr x) (.inr y) = (LV.rr w (A.size u) (A.size v) ^^ LV.D A v x y)) ∧
    (∀ x y, A.has u x → ¬ A.has v y →
      LV.D (LV.join A w) (u, v) (.inl x) (.inr y) = LV.lr w (A.size u) (A.size v)) ∧
    (∀ x y, A.has v x → ¬ A.has u y →
      LV.D (LV.join A w) (u, v) (.inr x) (.inl y) = LV.rl w (A.size u) (A.size v)) :=
  ⟨fun x y hx hy => LV.leftBlock w h u v x y hx hy,
   fun x y hx hy => LV.rightBlock w h u v x y hx hy,
   fun x y hx hy => LV.lrBlock w h u v x y hx hy,
   fun x y hx hy => LV.rlBlock w h u v x y hx hy⟩

/-- Direct wrapper for Lemma 3(ii): if `D_f(U ∪ V) ≡ d` for `f = a ⊗_w a`,
then all four block conclusions hold at the split `(|U|, |V|)`. -/
theorem block_constancy {n : Nat} {A : LV.Board n} (w : LV.Weight) (h : LV.Regular A)
    (u v : A.S) (d : Bool) (flat : LV.Flat (LV.join A w) (u, v) d) :
    (∃ u' : A.S, A.size u' = A.size u ∧ LV.Flat A u' (LV.ll w (A.size u) (A.size v) ^^ d)) ∧
    (∃ v' : A.S, A.size v' = A.size v ∧ LV.Flat A v' (LV.rr w (A.size u) (A.size v) ^^ d)) ∧
    (0 < A.size u → A.size v < n → LV.lr w (A.size u) (A.size v) = d) ∧
    (0 < A.size v → A.size u < n → LV.rl w (A.size u) (A.size v) = d) := by
  refine ⟨⟨u, rfl, ?_⟩, ⟨v, rfl, ?_⟩, ?_, ?_⟩
  · intro x y hx hy
    apply LV.move
    rw [← LV.leftBlock w h u v x y hx hy]
    exact flat (.inl x) (.inl y) hx hy
  · intro x y hx hy
    apply LV.move
    rw [← LV.rightBlock w h u v x y hx hy]
    exact flat (.inr x) (.inr y) hx hy
  · intro hi hj
    obtain ⟨x, hx⟩ := h.inside u hi
    obtain ⟨y, hy⟩ := h.outside v hj
    rw [← LV.lrBlock w h u v x y hx hy]
    exact flat (.inl x) (.inr y) hx hy
  · intro hj hi
    obtain ⟨x, hx⟩ := h.inside v hj
    obtain ⟨y, hy⟩ := h.outside u hi
    rw [← LV.rlBlock w h u v x y hx hy]
    exact flat (.inr x) (.inl y) hx hy

/-- Direct wrapper for Lemma 3(iii): on a 24-element board with any weight `w`,
if `|U| + |V| = 5` and every row of `D_f(U ∪ V)` is individually constant, then
`ll_w(i,j) lr_w(i,j) ∈ P_a(i)` and `rr_w(i,j) rl_w(i,j) ∈ P_a(j)`. -/
theorem block_rows_size5 {B : LV.Board 24} (w : LV.Weight) (h : LV.Regular B)
    (u v : B.S) (sz : B.size u + B.size v = 5) (rows : LV.Rows (LV.join B w) (u, v)) :
    (∃ u' : B.S, B.size u' = B.size u ∧
      LV.Flat B u' (LV.ll w (B.size u) (B.size v) ^^ LV.lr w (B.size u) (B.size v))) ∧
    (∃ v' : B.S, B.size v' = B.size v ∧
      LV.Flat B v' (LV.rr w (B.size u) (B.size v) ^^ LV.rl w (B.size u) (B.size v))) := by
  refine ⟨⟨u, rfl, ?_⟩, ⟨v, rfl, ?_⟩⟩
  · obtain ⟨z, hz⟩ := h.outside v (by omega)
    intro x y hx hy
    apply LV.move
    rw [← LV.leftBlock w h u v x y hx hy, ← LV.lrBlock w h u v x z hx hz]
    exact rows (.inl x) (.inl y) (.inr z) hx hy hz
  · obtain ⟨z, hz⟩ := h.outside u (by omega)
    intro x y hx hy
    apply LV.move
    rw [← LV.rightBlock w h u v x y hx hy, ← LV.rlBlock w h u v x z hx hz]
    exact rows (.inr x) (.inr y) (.inl z) hx hy hz

/-- Wrapper combining `LV.goodSeed`, `LV.seedGap`, and `LV.checked` for Lemma 4. -/
theorem seed_flag_and_gap : LV.Flag LV.seed ∧ LV.Covers LV.seed LV.seedBound :=
  ⟨LV.goodSeed LV.checked, LV.seedGap LV.checked⟩

/-- The 24-element flag `F = h ⊗_{w₁} h`. -/
def flagF : LV.Board 24 := LV.join LV.seed LV.w1

/-- The 48-element flag `G = F ⊗_{w₂} F`. -/
def flagG : LV.Board 48 := LV.join flagF LV.w2

/-- Direct wrapper for Proposition 1(i): `P_F(3) = ∅` and `P_F(k) ⊆ {+1}` for `4 ≤ k ≤ 15`. -/
theorem prop_grid_F : LV.Covers flagF LV.middle :=
  LV.coverStep LV.w1 (LV.goodSeed LV.checked) (LV.seedGap LV.checked) LV.grid1

/-- Direct wrapper for Proposition 1(ii): `P_G(k) = ∅` for `3 ≤ k ≤ 15` and `P_G(k) ⊆ {+1}` for `16 ≤ k ≤ 37`. -/
theorem prop_grid_G : LV.Covers flagG LV.upper :=
  LV.coverStep LV.w2 (LV.products LV.seed LV.w1 (LV.goodSeed LV.checked)) prop_grid_F LV.grid2

/-- Direct wrapper for Proposition 1(iii): no 5-subset of `G` has every row of `D_G(S)` individually constant. -/
theorem prop_rows_G : ∀ s, flagG.size s = 5 → ¬ LV.Rows flagG s :=
  LV.endStep LV.w2 LV.boundary (LV.products LV.seed LV.w1 (LV.goodSeed LV.checked)) prop_grid_F

-- Small unit tests on the definitions.
-- Every constant sign function on rank 2 of Fin 4 satisfies the 3-term GP condition
-- (a = false, b = false, c = false, so a = b), and flipping one 2-subset {0, 1}
-- violates it (a = true, b = false, c = false -> still holds for {0,1} because b = c;
-- flipping {0, 2} gives a = false, b = true, c = false, which fails).
private def allPos : Subset 4 → Bool := fun _ => false
private def pair02 : Subset 4 := fun i => i.val == 0 || i.val == 2

example : UniformChirotope 2 allPos := by
  intro u x y z t _ _ _ _ _ _ _ _
  left; rfl

example : ¬ UniformChirotope 2 (flipSign allPos pair02) := by
  intro h
  let empty : Subset 4 := fun _ => false
  have hcard : card empty + 2 = 2 := rfl
  have hgp := h empty (0 : Fin 4) (1 : Fin 4) (2 : Fin 4) (3 : Fin 4)
    hcard (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h01 : insert (insert empty (0 : Fin 4)) (1 : Fin 4) ≠ pair02 := by
    intro eq; have := congrFun eq (1 : Fin 4); simp [insert, empty, pair02] at this
  have h23 : insert (insert empty (2 : Fin 4)) (3 : Fin 4) ≠ pair02 := by
    intro eq; have := congrFun eq (0 : Fin 4); simp [insert, empty, pair02] at this
  have h02 : insert (insert empty (0 : Fin 4)) (2 : Fin 4) = pair02 := by
    funext ⟨k, hk⟩
    match k, hk with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
  have h13 : insert (insert empty (1 : Fin 4)) (3 : Fin 4) ≠ pair02 := by
    intro eq; have := congrFun eq (0 : Fin 4); simp [insert, empty, pair02] at this
  have h03 : insert (insert empty (0 : Fin 4)) (3 : Fin 4) ≠ pair02 := by
    intro eq; have := congrFun eq (2 : Fin 4); simp [insert, empty, pair02] at this
  have h12 : insert (insert empty (1 : Fin 4)) (2 : Fin 4) ≠ pair02 := by
    intro eq; have := congrFun eq (0 : Fin 4); simp [insert, empty, pair02] at this
  simp [flipSign, allPos, h01, h23, h02, h13, h03, h12] at hgp

end Challenge

/-- info: 'Challenge.uniform_no_mutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.uniform_no_mutation

/-- info: 'LV.counterexample' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LV.counterexample

/-- info: 'LV.noMutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LV.noMutation

/-- info: 'LV.noSimplex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms LV.noSimplex

/-- info: 'Challenge.factor_D_of_flip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.factor_D_of_flip

/-- info: 'Challenge.four_blocks' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.four_blocks

/-- info: 'Challenge.block_constancy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.block_constancy

/-- info: 'Challenge.block_rows_size5' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.block_rows_size5

/-- info: 'Challenge.seed_flag_and_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.seed_flag_and_gap

/-- info: 'Challenge.prop_grid_F' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.prop_grid_F

/-- info: 'Challenge.prop_grid_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.prop_grid_G

/-- info: 'Challenge.prop_rows_G' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Challenge.prop_rows_G

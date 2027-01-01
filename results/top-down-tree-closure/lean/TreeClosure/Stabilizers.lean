import TreeClosure.Published

/-!
# Finite covers with idempotent stabilizers (Le Saëc, Pin, Weil, Theorem 1.1)

Proves `Cited.StabiliserCover`, as stated in `Published.lean`.

The construction is that of the paper, rewritten. Let `M` be the semigroup with an
identity added, and `rk x` a rank that grows going down the `J`-order. For a word `h`
and a level `i`:
* `W h i` is the value of the longest suffix of `h` of rank at most `i`;
* `C h i` counts how often the left end of that suffix moved while `h` was read.
Two words are identified if, read after any word, they lead to the same `W` and to the
same `C` modulo `N + 1`, at all levels up to the largest rank `N`.
(The paper stores the strict `L`-chain, which is the same information as `W`.)

Words are lists with the LAST letter first, so `v ++ u` is the word `u` followed by `v`.
-/
namespace Cited

/-! ## Monoids with a rank -/

class Mon (M : Type) extends Mul M, One M where
  assoc : ∀ a b c : M, a * b * c = a * (b * c)
  one_mul' : ∀ a : M, 1 * a = a
  mul_one' : ∀ a : M, a * 1 = a

structure Rank (M : Type) [Mon M] where
  rk : M → Nat
  one : rk 1 = 0
  left : ∀ x y, rk x ≤ rk (x * y)
  right : ∀ x y, rk y ≤ rk (x * y)
  /-- `x y J x` gives `x y R x`. -/
  stabR : ∀ x y, rk (x * y) ≤ rk x → ∃ c, x = x * y * c
  /-- `x y J y` gives `x y L y`. -/
  stabL : ∀ x y, rk (x * y) ≤ rk y → ∃ c, y = c * (x * y)
  N : Nat
  bound : ∀ x, rk x ≤ N

section
variable {M A : Type} [Mon M] (r : Rank M) (g : A → M)

/-- The first of `w j a, w (j-1) a, ..., w 0 a, 1` of rank at most `i`. -/
def srch (w : Nat → M) (a : M) (i : Nat) : Nat → M
  | 0 => if r.rk (w 0 * a) ≤ i then w 0 * a else 1
  | j + 1 => if r.rk (w (j + 1) * a) ≤ i then w (j + 1) * a else srch w a i j

def val : List A → M
  | [] => 1
  | a :: h => val h * g a

def W : List A → Nat → M
  | [] => fun _ => 1
  | a :: h => fun i => srch r (W h) (g a) i i

def C : List A → Nat → Nat
  | [] => fun _ => 0
  | a :: h => fun i => C h i + if r.rk (W r g h i * g a) ≤ i then 0 else 1

theorem val_append (v u : List A) : val g (v ++ u) = val g u * val g v := by
  induction v with
  | nil => simp [val, Mon.mul_one']
  | cons a v ih => simp [val, ih, Mon.assoc]

theorem srch_rk (w : Nat → M) (a : M) (i j : Nat) : r.rk (srch r w a i j) ≤ i := by
  induction j with
  | zero =>
    unfold srch; split
    · assumption
    · simp [r.one]
  | succ j ih =>
    unfold srch; split
    · assumption
    · exact ih

theorem W_rk (h : List A) (i : Nat) : r.rk (W r g h i) ≤ i := by
  cases h with
  | nil => simp [W, r.one]
  | cons a h => exact srch_rk ..

theorem srch_pos {w : Nat → M} {a : M} {i : Nat} (h : r.rk (w i * a) ≤ i) :
    srch r w a i i = w i * a := by
  cases i <;> simp [srch, h]

theorem srch_fac (w : Nat → M) (a : M) (i j : Nat) (t : M) (h : ∀ j, ∃ x, t = x * w j) :
    ∃ x, t * a = x * srch r w a i j := by
  induction j with
  | zero =>
    unfold srch; split
    · obtain ⟨x, hx⟩ := h 0; exact ⟨x, by rw [hx, Mon.assoc]⟩
    · exact ⟨t * a, (Mon.mul_one' _).symm⟩
  | succ j ih =>
    unfold srch; split
    · obtain ⟨x, hx⟩ := h (j + 1); exact ⟨x, by rw [← Mon.assoc, ← hx]⟩
    · exact ih

/-- A window is a suffix. -/
theorem val_fac (h : List A) : ∀ i, ∃ x, val g h = x * W r g h i := by
  induction h with
  | nil => intro i; exact ⟨1, (Mon.one_mul' _).symm⟩
  | cons a h ih => intro i; exact srch_fac r _ _ _ _ _ ih

theorem srch_congr {w w' : Nat → M} (a : M) (i : Nat) : ∀ j, (∀ k ≤ j, w k = w' k) →
    srch r w a i j = srch r w' a i j := by
  intro j
  induction j with
  | zero => intro h; simp [srch, h 0 (Nat.le_refl _)]
  | succ j ih =>
    intro h
    simp only [srch, h (j + 1) (Nat.le_refl _), ih fun k hk => h k (Nat.le_succ_of_le hk)]

/-- After reading `v`, the windows of level below `rk v` depend on `v` only; the
others contain `v`. -/
theorem W_split (v : List A) :
    (∀ z z' i, i < r.rk (val g v) → W r g (v ++ z) i = W r g (v ++ z') i) ∧
    (∀ z i, r.rk (val g v) ≤ i → ∃ x, W r g (v ++ z) i = x * val g v) := by
  induction v with
  | nil =>
    refine ⟨fun z z' i h => ?_, fun z i _ => ⟨W r g z i, (Mon.mul_one' _).symm⟩⟩
    simp [val, r.one] at h
  | cons a v ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · intro z z' i hi
      have big : ∀ z j, r.rk (val g v) ≤ j → ¬ r.rk (W r g (v ++ z) j * g a) ≤ i := by
        intro z j hj h
        obtain ⟨x, hx⟩ := ih2 z j hj
        rw [hx, Mon.assoc] at h
        have := r.right x (val g v * g a)
        simp only [val] at hi
        omega
      have key : ∀ j, srch r (W r g (v ++ z)) (g a) i j = srch r (W r g (v ++ z')) (g a) i j := by
        intro j
        induction j with
        | zero =>
          by_cases h : r.rk (val g v) ≤ 0
          · simp [srch, big z 0 h, big z' 0 h]
          · simp [srch, ih1 z z' 0 (by omega)]
        | succ j ih =>
          by_cases h : r.rk (val g v) ≤ j + 1
          · simp [srch, big z _ h, big z' _ h, ih]
          · simp [srch, ih1 z z' (j + 1) (by omega), ih]
      exact key i
    · intro z i hi
      simp only [val] at hi ⊢
      have low : ∀ x, r.rk (x * val g v) ≤ r.rk (val g v) → r.rk (x * val g v * g a) ≤ i := by
        intro x hx
        obtain ⟨c, hc⟩ := r.stabL _ _ hx
        have h1 := r.right c (x * val g v * g a)
        rw [← Mon.assoc c, ← hc] at h1
        omega
      have key : ∀ j, r.rk (val g v) ≤ j →
          ∃ x, srch r (W r g (v ++ z)) (g a) i j = x * (val g v * g a) := by
        intro j
        induction j with
        | zero =>
          intro hj
          obtain ⟨x, hx⟩ := ih2 z 0 hj
          have h0 := W_rk r g (v ++ z) 0
          rw [hx] at h0
          have := low x (by omega)
          exact ⟨x, by rw [← Mon.assoc]; simp only [srch, hx, this, ite_true]⟩
        | succ j ih =>
          intro hj
          obtain ⟨x, hx⟩ := ih2 z (j + 1) hj
          by_cases h : r.rk (x * val g v * g a) ≤ i
          · exact ⟨x, by rw [← Mon.assoc]; simp only [srch, hx, h, ite_true]⟩
          · have h0 := W_rk r g (v ++ z) (j + 1)
            rw [hx] at h0
            have hne : r.rk (val g v) ≠ j + 1 := fun he => h (low x (by omega))
            obtain ⟨y, hy⟩ := ih (by omega)
            exact ⟨y, by simp [srch, hx, h, hy]⟩
      exact key i (Nat.le_trans (r.left _ _) hi)

/-- Windows up to level `i` determine the later ones and the later moves. -/
theorem det (v : List A) {z z' : List A} {i : Nat} (h : ∀ j ≤ i, W r g z j = W r g z' j) :
    (∀ j ≤ i, W r g (v ++ z) j = W r g (v ++ z') j) ∧
    (∀ j ≤ i, C r g (v ++ z) j + C r g z' j = C r g (v ++ z') j + C r g z j) := by
  induction v with
  | nil => exact ⟨h, fun j _ => Nat.add_comm _ _⟩
  | cons a v ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · intro j hj
      exact srch_congr r _ _ _ fun k hk => ih1 k (Nat.le_trans hk hj)
    · intro j hj
      have := ih2 j hj
      simp only [List.cons_append, C, ih1 j hj]
      omega

/-- If the window times `v` still has small rank, the window only grows. -/
theorem no_move (v z : List A) (i : Nat) (h : r.rk (W r g z i * val g v) ≤ i) :
    W r g (v ++ z) i = W r g z i * val g v ∧ C r g (v ++ z) i = C r g z i := by
  induction v with
  | nil => exact ⟨(Mon.mul_one' _).symm, rfl⟩
  | cons a v ih =>
    simp only [val, ← Mon.assoc] at h ⊢
    obtain ⟨h1, h2⟩ := ih (Nat.le_trans (r.left _ _) h)
    have h' : r.rk (W r g (v ++ z) i * g a) ≤ i := by rw [h1]; exact h
    constructor
    · rw [← h1]; exact srch_pos r h'
    · simp [C, h', h2]

theorem C_mono (v z : List A) (i : Nat) : C r g z i ≤ C r g (v ++ z) i := by
  induction v with
  | nil => exact Nat.le_refl _
  | cons a v ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem no_move' (v z : List A) (i : Nat) (h : C r g (v ++ z) i = C r g z i) :
    W r g (v ++ z) i = W r g z i * val g v := by
  induction v with
  | nil => exact (Mon.mul_one' _).symm
  | cons a v ih =>
    have h1 := C_mono r g v z i
    simp only [List.cons_append, C] at h
    have h2 : r.rk (W r g (v ++ z) i * g a) ≤ i := by
      refine Classical.byContradiction fun hn => ?_
      simp only [hn, ite_false] at h
      omega
    have h3 := ih (by omega)
    simp only [val, ← Mon.assoc, ← h3]
    exact srch_pos r h2

/-- While `v` is read, the window of level `i ≥ rk v` moves at most `rk v` times. -/
theorem few_moves (v z : List A) (i : Nat) (h : r.rk (val g v) ≤ i) :
    C r g (v ++ z) i ≤ C r g z i + r.rk (val g v) := by
  induction v with
  | nil => simp [val, r.one]
  | cons a v ih =>
    simp only [val] at h
    have h1 := r.left (val g v) (g a)
    have h2 := ih (Nat.le_trans h1 h)
    simp only [List.cons_append, C, val]
    split
    · omega
    · rename_i hn
      have : ¬ r.rk (val g v * g a) ≤ r.rk (val g v) := by
        intro hle
        obtain ⟨c, hc⟩ := r.stabR _ _ hle
        obtain ⟨x, hx⟩ := (W_split r g v).2 z i (Nat.le_trans h1 h)
        apply hn
        have h3 := r.left (x * (val g v * g a)) c
        rw [Mon.assoc x, ← hc, ← hx] at h3
        rw [hx, Mon.assoc]
        exact Nat.le_trans h3 (W_rk r g _ i)
      omega

/-! ## The congruence -/

theorem mod_aux {k a a' c c' : Nat} (h : a + c' = a' + c) (hm : c % k = c' % k) :
    a % k = a' % k := by
  have h1 := Nat.div_add_mod c k
  have h2 := Nat.div_add_mod c' k
  have h3 : a + k * (c' / k) = a' + k * (c / k) := by omega
  rw [← Nat.add_mul_mod_self_left a k (c' / k), h3, Nat.add_mul_mod_self_left]

/-- Same windows, and same counts modulo `N + 1`. -/
def Sim (z z' : List A) : Prop :=
  ∀ i ≤ r.N, W r g z i = W r g z' i ∧ C r g z i % (r.N + 1) = C r g z' i % (r.N + 1)

def Eqv (v v' : List A) : Prop := ∀ z, Sim r g (v ++ z) (v' ++ z)

theorem Sim.append {z z' : List A} (v : List A) (h : Sim r g z z') :
    Sim r g (v ++ z) (v ++ z') := by
  intro i hi
  obtain ⟨h1, h2⟩ := det r g v (i := i) fun j hj => (h j (Nat.le_trans hj hi)).1
  refine ⟨h1 i (Nat.le_refl _), ?_⟩
  have h3 := h2 i (Nat.le_refl _)
  exact mod_aux h3 (h i hi).2

theorem Eqv.mul {u u' v v' : List A} (hu : Eqv r g u u') (hv : Eqv r g v v') :
    Eqv r g (v ++ u) (v' ++ u') := by
  intro z i hi
  have h1 := (hu z).append r g v i hi
  have h2 := hv (u' ++ z) i hi
  simp only [List.append_assoc]
  exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem Eqv.val {v v' : List A} (h : Eqv r g v v') : val g v = val g v' := by
  have key : ∀ v : List A, W r g (v ++ []) r.N = Cited.val g v := by
    intro v
    have := (no_move r g v [] r.N (r.bound _)).1
    simpa [W, Mon.one_mul'] using this
  rw [← key v, ← key v', (h [] r.N (Nat.le_refl _)).1]

/-- The main step: of two elements of a right stabilizer, the one of larger rank
absorbs the other on its right. -/
theorem absorb {u v w : List A} (hv : Eqv r g (v ++ u) u) (hw : Eqv r g (w ++ u) u)
    (hr : r.rk (val g w) ≤ r.rk (val g v)) : Eqv r g (w ++ v) v := by
  have hv0 : Sim r g (v ++ u) u := by simpa using hv []
  have hw0 : Sim r g (w ++ u) u := by simpa using hw []
  -- the counter shows that the window of level `rk w` of `u` is fixed by `w`
  have hN := r.bound (val g w)
  have hfix : W r g u (r.rk (val g w)) * val g w = W r g u (r.rk (val g w)) := by
    obtain ⟨h1, h2⟩ := hw0 _ hN
    have h3 := few_moves r g w u _ (Nat.le_refl _)
    have h4 := C_mono r g w u (r.rk (val g w))
    have h5 : C r g (w ++ u) (r.rk (val g w)) = C r g u (r.rk (val g w)) := by
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h4
      rw [hk] at h2 h3 ⊢
      have h6 : (C r g u (r.rk (val g w)) + k - C r g u (r.rk (val g w))) % (r.N + 1) = 0 :=
        Nat.sub_mod_eq_zero_of_mod_eq h2
      rw [Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (by omega)] at h6
      omega
    rw [← no_move' r g w u _ h5, h1]
  -- hence `v w = v` in `M`
  have hvw : val g v * val g w = val g v := by
    have : ∃ y, val g v = y * W r g u (r.rk (val g w)) := by
      rw [← (hv0 _ hN).1]
      by_cases h : r.rk (val g w) < r.rk (val g v)
      · rw [(W_split r g v).1 u [] _ h, List.append_nil]
        exact val_fac r g v _
      · obtain ⟨x, hx⟩ := (W_split r g v).2 u _ (Nat.le_of_not_lt h)
        have h1 := W_rk r g (v ++ u) (r.rk (val g w))
        rw [hx] at h1 ⊢
        exact r.stabL _ _ (Nat.le_trans h1 hr)
    obtain ⟨y, hy⟩ := this
    rw [hy, Mon.assoc, hfix]
  intro z i hi
  rw [List.append_assoc]
  by_cases h : i < r.rk (val g v)
  · have h1 : ∀ j ≤ i, W r g (v ++ z) j = W r g u j := fun j hj => by
      rw [(W_split r g v).1 z u j (by omega)]
      exact (hv0 j (Nat.le_trans hj hi)).1
    obtain ⟨h2, h3⟩ := det r g w h1
    have h4 := h3 i (Nat.le_refl _)
    obtain ⟨h5, h6⟩ := hw0 i hi
    refine ⟨by rw [h2 i (Nat.le_refl _), h5, h1 i (Nat.le_refl _)], ?_⟩
    exact mod_aux (h4.trans (Nat.add_comm _ _)) h6
  · obtain ⟨x, hx⟩ := (W_split r g v).2 z i (Nat.le_of_not_lt h)
    have h1 : W r g (v ++ z) i * val g w = W r g (v ++ z) i := by
      rw [hx, Mon.assoc, hvw]
    obtain ⟨h2, h3⟩ := no_move r g w (v ++ z) i (by rw [h1]; exact W_rk r g _ i)
    exact ⟨h2.trans h1, by rw [h3]⟩

end

/-! ## Finite types, as types with a complete list -/

def Listable (α : Type) : Prop := ∃ l : List α, ∀ x, x ∈ l

theorem Listable.fin (n : Nat) : Listable (Fin n) := ⟨List.finRange n, List.mem_finRange⟩

theorem Listable.option {α : Type} (h : Listable α) : Listable (Option α) := by
  obtain ⟨l, hl⟩ := h
  exact ⟨none :: l.map some, fun x => by cases x <;> simp [hl]⟩

theorem Listable.prod {α β : Type} (h : Listable α) (h' : Listable β) : Listable (α × β) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨l', hl'⟩ := h'
  exact ⟨l.flatMap fun a => l'.map fun b => (a, b), fun ⟨a, b⟩ => by simp [hl, hl']⟩

theorem Listable.funFin {β : Type} (h : Listable β) : ∀ n, Listable (Fin n → β)
  | 0 => ⟨[fun i => i.elim0], fun f => by
      simp only [List.mem_singleton]; funext i; exact i.elim0⟩
  | n + 1 => by
    obtain ⟨l, hl⟩ := h.prod (Listable.funFin h n)
    refine ⟨l.map fun p i => if hi : i.val < n then p.2 ⟨i.val, hi⟩ else p.1, fun f => ?_⟩
    refine List.mem_map.2 ⟨(f ⟨n, by omega⟩, fun i => f ⟨i.val, by omega⟩), hl _, ?_⟩
    funext i
    by_cases hi : i.val < n
    · simp [hi]
    · have : i = ⟨n, by omega⟩ := Fin.ext (by have := i.isLt; simp; omega)
      rw [this]; simp

/-- The values of a map into a finite type can be numbered. -/
theorem index {X β : Type} (h : Listable β) (f : X → β) :
    ∃ (m : Nat) (q : X → Fin m) (s : Fin m → X),
      (∀ i, q (s i) = i) ∧ ∀ x y, q x = q y ↔ f x = f y := by
  obtain ⟨l, hl⟩ := h
  have nod : ∀ l : List β, ∃ l' : List β, l'.Nodup ∧
      ∀ b, b ∈ l' ↔ (b ∈ l ∧ ∃ x, f x = b) := by
    intro l
    induction l with
    | nil => exact ⟨[], by simp, by simp⟩
    | cons b l ih =>
      obtain ⟨l', h1, h2⟩ := ih
      by_cases hb : b ∉ l' ∧ ∃ x, f x = b
      · refine ⟨b :: l', List.nodup_cons.2 ⟨hb.1, h1⟩, fun c => ?_⟩
        rw [List.mem_cons, List.mem_cons, h2]
        constructor
        · rintro (rfl | h)
          · exact ⟨Or.inl rfl, hb.2⟩
          · exact ⟨Or.inr h.1, h.2⟩
        · rintro ⟨rfl | h, hx⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h, hx⟩
      · refine ⟨l', h1, fun c => ?_⟩
        rw [List.mem_cons]
        constructor
        · intro h; exact ⟨Or.inr ((h2 c).1 h).1, ((h2 c).1 h).2⟩
        · rintro ⟨rfl | h, hx⟩
          · exact Classical.byContradiction fun hn => hb ⟨hn, hx⟩
          · exact (h2 c).2 ⟨h, hx⟩
  obtain ⟨l', h1, h2⟩ := nod l
  have hs : ∀ i : Fin l'.length, ∃ x, f x = l'[i] := fun i =>
    ((h2 _).1 (List.getElem_mem i.isLt)).2
  have hq : ∀ x, ∃ i : Fin l'.length, l'[i] = f x := fun x => by
    obtain ⟨i, hi, h⟩ := List.getElem_of_mem ((h2 (f x)).2 ⟨hl _, x, rfl⟩)
    exact ⟨⟨i, hi⟩, h⟩
  have inj : ∀ i j : Fin l'.length, l'[i] = l'[j] → i = j := fun i j h =>
    Fin.ext (h1.getElem_inj.1 h)
  refine ⟨l'.length, fun x => Classical.choose (hq x), fun i => Classical.choose (hs i), ?_, ?_⟩
  · intro i
    apply inj
    rw [Classical.choose_spec (hq _), Classical.choose_spec (hs i)]
  · intro x y
    have hx := Classical.choose_spec (hq x)
    have hy := Classical.choose_spec (hq y)
    constructor
    · intro h; rw [← hx, ← hy]; exact congrArg (fun i : Fin l'.length => l'[i]) h
    · intro h; apply inj; rw [hx, hy, h]

/-! ## The rank of a finite monoid -/

open Classical in
noncomputable def cnt {M : Type} (l : List M) (P : M → Prop) : Nat :=
  l.countP fun x => decide (P x)

theorem cnt_mono {M : Type} (l : List M) {P Q : M → Prop} (h : ∀ x, P x → Q x) :
    cnt l P ≤ cnt l Q :=
  List.countP_mono_left fun x _ hx => by simpa using h x (by simpa using hx)

theorem cnt_eq {M : Type} (l : List M) {P Q : M → Prop} (h : ∀ x, P x → Q x)
    (hc : cnt l Q ≤ cnt l P) : ∀ x ∈ l, Q x → P x := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have h1 := cnt_mono l h
    unfold cnt at hc h1 ih
    simp only [List.countP_cons] at hc
    intro x hx hQ
    have h2 := h a
    by_cases hP : P a
    · simp only [hP, h2 hP] at hc
      rcases List.mem_cons.1 hx with rfl | hx
      · exact hP
      · exact ih (by omega) x hx hQ
    · by_cases hq : Q a
      · simp [hP, hq] at hc; omega
      · simp only [hP, hq] at hc
        rcases List.mem_cons.1 hx with rfl | hx
        · exact absurd hQ hq
        · exact ih (by omega) x hx hQ

theorem pigeon {M : Type} (h : Listable M) (f : Nat → M) : ∃ i k, f i = f (i + (k + 1)) := by
  obtain ⟨l, hl⟩ := h
  refine Classical.byContradiction fun hn => ?_
  have key : ∀ k, k ≤ cnt l fun x => ∃ i, i < k ∧ f i = x := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      refine Classical.byContradiction fun hlt => ?_
      obtain ⟨i, hi, he⟩ := cnt_eq l (P := fun x => ∃ i, i < k ∧ f i = x)
        (Q := fun x => ∃ i, i < k + 1 ∧ f i = x)
        (fun x ⟨i, hi, h⟩ => ⟨i, by omega, h⟩) (by omega) (f k) (hl _) ⟨k, by omega, rfl⟩
      exact hn ⟨i, k - i - 1, by rw [he]; congr 1; omega⟩
  have h1 := key (l.length + 1)
  have h2 : cnt l (fun x => ∃ i, i < l.length + 1 ∧ f i = x) ≤ l.length := List.countP_le_length
  omega

def pw {M : Type} (op : M → M → M) (e c : M) : Nat → M
  | 0 => e
  | k + 1 => op c (pw op e c k)

/-- `x = a x c` implies `x = x c d`, for any associative operation, so also for the
reversed one. -/
theorem stab {M : Type} (h : Listable M) (op : M → M → M) (e : M)
    (assoc : ∀ a b c, op (op a b) c = op a (op b c)) (el : ∀ a, op e a = a)
    (er : ∀ a, op a e = a) {x a c : M} (hx : x = op (op a x) c) : ∃ d, x = op (op x c) d := by
  have add : ∀ i j, pw op e c (i + j) = op (pw op e c i) (pw op e c j) := by
    intro i j
    induction i with
    | zero => simp [pw, el]
    | succ i ih => rw [Nat.succ_add]; simp only [pw, ih, assoc]
  have key : ∀ k, ∃ b, x = op b (op x (pw op e c k)) := by
    intro k
    induction k with
    | zero => exact ⟨e, by simp [pw, el, er]⟩
    | succ k ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨op a b, ?_⟩
      have h1 : pw op e c 1 = c := by simp [pw, er]
      have h2 := hx
      rw [hb] at h2
      rw [add k 1, h1]
      calc x = op b (op x (pw op e c k)) := hb
        _ = _ := h2
        _ = _ := by simp only [assoc]
  obtain ⟨i, k, hik⟩ := pigeon h (pw op e c)
  obtain ⟨b, hb⟩ := key i
  refine ⟨pw op e c k, ?_⟩
  have h3 : op b (op x (pw op e c (i + (k + 1)))) = op x (pw op e c (k + 1)) := by
    rw [add, ← assoc x, ← assoc b, ← hb]
  rw [← hik, ← hb] at h3
  rw [assoc]; exact h3

theorem exists_rank {M : Type} [Mon M] (h : Listable M) : Nonempty (Rank M) := by
  obtain ⟨l, hl⟩ := h
  have h : Listable M := ⟨l, hl⟩
  -- `y` is counted for `x` when it lies outside the ideal of `x`
  let Out : M → M → Prop := fun x y => ¬ ∃ a b, y = a * x * b
  have hl1 : ∀ x y z, Out x z → Out (x * y) z := by
    rintro x y z h ⟨a, b, rfl⟩
    exact h ⟨a, y * b, by simp only [Mon.assoc]⟩
  have hr1 : ∀ x y z, Out y z → Out (x * y) z := by
    rintro x y z h ⟨a, b, rfl⟩
    exact h ⟨a * x, b, by simp only [Mon.assoc]⟩
  have self : ∀ x, ¬ Out x x := fun x h => h ⟨1, 1, by simp [Mon.one_mul', Mon.mul_one']⟩
  refine ⟨⟨fun x => cnt l (Out x), ?_, ?_, ?_, ?_, ?_, l.length,
    fun x => List.countP_le_length⟩⟩
  · unfold cnt
    rw [List.countP_eq_zero]
    intro y _
    simp only [decide_eq_true_eq]
    exact fun h => h ⟨y, 1, by simp [Mon.mul_one']⟩
  · intro x y; exact cnt_mono l (hl1 x y)
  · intro x y; exact cnt_mono l (hr1 x y)
  · intro x y hle
    obtain ⟨a, b, hab⟩ := Classical.byContradiction fun hn =>
      self x (cnt_eq l (hl1 x y) hle x (hl x) hn)
    obtain ⟨d, hd⟩ := stab h (fun a b : M => a * b) 1 Mon.assoc Mon.one_mul' Mon.mul_one'
      (x := x) (a := a) (c := y * b) (by simpa only [Mon.assoc] using hab)
    exact ⟨b * d, by simpa only [Mon.assoc] using hd⟩
  · intro x y hle
    obtain ⟨a, b, hab⟩ := Classical.byContradiction fun hn =>
      self y (cnt_eq l (hr1 x y) hle y (hl y) hn)
    obtain ⟨d, hd⟩ := stab h (fun a b : M => b * a) 1 (fun a b c => (Mon.assoc c b a).symm)
      Mon.mul_one' Mon.one_mul' (x := y) (a := b) (c := a * x)
      (by simpa only [Mon.assoc] using hab)
    exact ⟨d * a, by simpa only [Mon.assoc] using hd⟩

/-! ## The cover -/

theorem cover {M A : Type} [Mon M] (hM : Listable M) (g : A → M) :
    ∃ (m : Nat) (mul' : Fin m → Fin m → Fin m) (p : Fin m → M),
      (∀ a b c, mul' (mul' a b) c = mul' a (mul' b c)) ∧
      (∀ a b, p (mul' a b) = p a * p b) ∧
      (∀ a, ∃ b, p b = g a) ∧
      (∀ b, ∃ v, v ≠ [] ∧ p b = val g v) ∧
      ∀ s x y, mul' s x = s → mul' s y = s →
        mul' x x = x ∧ mul' (mul' x y) x = mul' x y := by
  obtain ⟨r⟩ := exists_rank hM
  let code : List A → Fin (r.N + 1) → M × Fin (r.N + 1) := fun z i =>
    (W r g z i, ⟨C r g z i % (r.N + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩)
  have hcode : ∀ z z', code z = code z' ↔ Sim r g z z' := by
    intro z z'
    constructor
    · intro h i hi
      have := congrFun h ⟨i, by omega⟩
      simpa [code] using this
    · intro h
      funext i
      have := h i.val (by omega)
      simp [code, this.1, this.2]
  -- number the codes that occur; a word acts on them
  have hQ : Listable (Fin (r.N + 1) → M × Fin (r.N + 1)) := (hM.prod (.fin _)).funFin _
  obtain ⟨n, q, s, hqs, hq⟩ := index hQ code
  have hact : Listable (Fin n → Fin n) := (Listable.fin n).funFin n
  let X := { v : List A // v ≠ [] }
  obtain ⟨m, t, w, htw, ht⟩ := index (X := X) hact fun v i => q (v.1 ++ s i)
  have hE : ∀ u v : X, t u = t v ↔ Eqv r g u.1 v.1 := by
    intro u v
    rw [ht]
    constructor
    · intro h z i hi
      have hz : Sim r g z (s (q z)) := (hcode _ _).1 ((hq _ _).1 (hqs _).symm)
      have h1 := hz.append r g u.1 i hi
      have h2 := hz.append r g v.1 i hi
      have h3 := (hcode _ _).1 ((hq _ _).1 (congrFun h (q z))) i hi
      exact ⟨h1.1.trans (h3.1.trans h2.1.symm), h1.2.trans (h3.2.trans h2.2.symm)⟩
    · intro h
      funext i
      exact (hq _ _).2 ((hcode _ _).2 (h (s i)))
  let mw : X → X → X := fun u v => ⟨v.1 ++ u.1, by simp [v.2]⟩
  let mul' : Fin m → Fin m → Fin m := fun a b => t (mw (w a) (w b))
  have hw : ∀ v : X, Eqv r g (w (t v)).1 v.1 := fun v => (hE _ _).1 (htw _)
  have hmul : ∀ u v : X, mul' (t u) (t v) = t (mw u v) := fun u v =>
    (hE _ _).2 ((hw u).mul r g (hw v))
  have onto : ∀ a, ∃ v, t v = a := fun a => ⟨w a, htw a⟩
  have hp : ∀ v : X, val g (w (t v)).1 = val g v.1 := fun v => (hw v).val r g
  have abs : ∀ u v v' : X, mul' (t u) (t v) = t u → mul' (t u) (t v') = t u →
      r.rk (val g v'.1) ≤ r.rk (val g v.1) → mul' (t v) (t v') = t v := by
    intro u v v' h1 h2 hle
    rw [hmul] at h1 h2 ⊢
    exact (hE _ _).2 (absorb r g ((hE _ _).1 h1) ((hE _ _).1 h2) hle)
  have assoc : ∀ a b c, mul' (mul' a b) c = mul' a (mul' b c) := by
    intro a b c
    obtain ⟨a, rfl⟩ := onto a
    obtain ⟨b, rfl⟩ := onto b
    obtain ⟨c, rfl⟩ := onto c
    simp only [hmul]
    congr 1
    simp [mw]
  refine ⟨m, mul', fun a => val g (w a).1, assoc, ?_, ?_, fun b => ⟨_, (w b).2, rfl⟩, ?_⟩
  · intro a b
    simp only [mul', hp]
    exact val_append g _ _
  · intro a
    exact ⟨t ⟨[a], by simp⟩, (hp _).trans (Mon.one_mul' _)⟩
  · intro a x y hx hy
    obtain ⟨u, rfl⟩ := onto a
    obtain ⟨v, rfl⟩ := onto x
    obtain ⟨v', rfl⟩ := onto y
    have hid := abs u v v hx hx (Nat.le_refl _)
    refine ⟨hid, ?_⟩
    rcases Nat.le_total (r.rk (val g v'.1)) (r.rk (val g v.1)) with h | h
    · rw [abs u v v' hx hy h, hid]
    · rw [assoc, abs u v' v hy hx h]

/-- `Fin n` with an identity added. -/
@[instance_reducible] def adj {n : Nat} (mul : Fin n → Fin n → Fin n)
    (h : ∀ a b c, mul (mul a b) c = mul a (mul b c)) : Mon (Option (Fin n)) where
  mul
    | none, b => b
    | a, none => a
    | some a, some b => some (mul a b)
  one := none
  assoc a b c := by
    cases a <;> cases b <;> cases c <;> first | rfl | exact congrArg some (h _ _ _)
  one_mul' a := by cases a <;> rfl
  mul_one' a := by cases a <;> rfl

/-- **Le Saëc, Pin, Weil, Theorem 1.1.** -/
theorem stabiliserCover : StabiliserCover := by
  intro n mul h
  letI : Mon (Option (Fin n)) := adj mul h
  obtain ⟨m, mul', p, h1, h2, h3, h4, h5⟩ := cover (Listable.fin n).option (some : Fin n → _)
  have hv : ∀ v : List (Fin n), v ≠ [] → ∃ a, val (some : Fin n → Option (Fin n)) v = some a := by
    intro v hv
    cases v with
    | nil => exact absurd rfl hv
    | cons a v =>
      show ∃ b, val some v * some a = some b
      cases val (some : Fin n → Option (Fin n)) v with
      | none => exact ⟨a, rfl⟩
      | some b => exact ⟨mul b a, rfl⟩
  have hπ : ∀ b, ∃ a, p b = some a := fun b => by
    obtain ⟨v, hv0, hb⟩ := h4 b
    rw [hb]; exact hv v hv0
  refine ⟨m, mul', fun b => Classical.choose (hπ b), h1, ?_, ?_, h5⟩
  · intro a b
    have ha := Classical.choose_spec (hπ a)
    have hb := Classical.choose_spec (hπ b)
    have hab := Classical.choose_spec (hπ (mul' a b))
    apply Option.some.inj
    rw [← hab, h2, ha, hb]
    rfl
  · intro a
    obtain ⟨b, hb⟩ := h3 a
    exact ⟨b, Option.some.inj ((Classical.choose_spec (hπ b)).symm.trans hb)⟩

end Cited

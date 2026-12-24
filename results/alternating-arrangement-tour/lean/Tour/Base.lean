import Tour.Next

/-! Words of length five, written out. -/
namespace Rows
set_option autoImplicit false

instance (n k : ℕ) (x : W) : Decidable (T n k x) := by unfold T; infer_instance
instance : DecidablePred Lo := fun x => by unfold Lo; split <;> infer_instance
instance (n k : ℕ) (f : W → W) (x : W) : Decidable (St (T n k) f x) := by
  unfold St; infer_instance
def nbB : W → W → Bool
  | a :: l, b :: m => if a = b then nbB l m else l == m
  | _, _ => false
theorem nb_of : ∀ {x y : W}, nbB x y = true → Nb x y
  | a :: l, b :: m, h => by
    unfold nbB at h; split_ifs at h with e
    · subst e; exact .tail _ (nb_of h)
    · have : b = !a := by cases a <;> cases b <;> simp_all
      subst this; rw [eq_of_beq h]; exact .head _ _

/-- The next word on a closed list. -/
def look : List (W × W) → W → W
  | (a, b) :: l, x => if x = a then b else look l x
  | [], x => x
def nexts (L : List W) : List (W × W) := L.zip (L.tail ++ L.take 1)
def flip2 (L : List (W × W)) : List (W × W) := L.map fun q => (q.2, q.1)

def bits (L : List ℕ) : List W :=
  L.map fun n => [n / 16 % 2 == 1, n / 8 % 2 == 1, n / 4 % 2 == 1, n / 2 % 2 == 1, n % 2 == 1]

/-- Circuits on five letters, words read as binary numbers. -/
def L2 : List W := bits [0b00000, 0b01000, 0b11000, 0b10000, 0b10001, 0b10011, 0b11011, 0b11001,
  0b11101, 0b11100, 0b11110, 0b11111, 0b10111, 0b00111, 0b01111, 0b01110, 0b01100, 0b00100,
  0b00110, 0b00010, 0b00011, 0b00001]
def L3 : List W := bits [0b00000, 0b01000, 0b11000, 0b10000, 0b10100, 0b11100, 0b11110, 0b10110,
  0b10010, 0b11010, 0b11011, 0b10011, 0b10001, 0b11001, 0b11101, 0b11111, 0b10111, 0b00111,
  0b01111, 0b01011, 0b00011, 0b00001, 0b01001, 0b01101, 0b00101, 0b00100, 0b01100, 0b01110,
  0b00110, 0b00010]
def L4 : List W := bits [0b01000, 0b00000, 0b00001, 0b00011, 0b00010, 0b00110, 0b00111, 0b00101,
  0b00100, 0b01100, 0b01101, 0b01111, 0b01110, 0b01010, 0b01011, 0b01001]
def L4' : List W := L4.map (List.map (!·))

def P2 := nexts L2
def P3 := nexts L3
def P4 := nexts L4 ++ nexts L4'
def f0 (k : ℕ) : W → W := look (if k = 2 then P2 else if k = 3 then P3 else P4)
def g0 (k : ℕ) : W → W := look (flip2 (if k = 2 then P2 else if k = 3 then P3 else P4))

theorem five {P : W → Prop} (h : ∀ a b c d e, P [a, b, c, d, e]) : ∀ x : W, x.length = 5 → P x := by
  intro x hx
  match x, hx with
  | [a, b, c, d, e], _ => exact h a b c d e

theorem chain_pure {S : W → Prop} {f : W → W} {p : W → Prop} (k : Pure S f p) :
    ∀ (L : List W) (x : W), (x :: L).IsChain (fun x y => S x ∧ f x = y) → ∀ y ∈ x :: L, p y = p x
  | [], x, _, y, hy => by rw [List.mem_singleton.mp hy]
  | z :: L, x, h, y, hy => by
    rw [List.isChain_cons_cons] at h
    rcases List.mem_cons.mp hy with rfl | hy
    · rfl
    · rw [chain_pure k L z h.2 y hy, ← h.1.2, k h.1.1]

theorem mv0 (k : ℕ) (h : 2 ≤ k) (h' : k ≤ 5) : Mv (T 5 k) (f0 k) (g0 k) := by
  have key : ∀ x : W, x.length = 5 → T 5 k x →
      T 5 k (f0 k x) ∧ T 5 k (g0 k x) ∧ g0 k (f0 k x) = x ∧ f0 k (g0 k x) = x ∧
        nbB x (f0 k x) = true := by
    apply five
    interval_cases k <;> decide +kernel
  exact ⟨fun x s => (key x s.1 s).1, fun x s => (key x s.1 s).2.1, fun x s => (key x s.1 s).2.2.1,
    fun x s => (key x s.1 s).2.2.2.1, fun x s => nb_of (key x s.1 s).2.2.2.2⟩

def u0 (a : Bool) : W := [a, a, a, a, !a]
def v0 (a : Bool) : W := [a, a, a, !a, !a]
def u0' (a : Bool) : W := [a, a, !a, !a, a]
def v0' (a : Bool) : W := [a, a, !a, !a, !a]

theorem ends5 (r : W) : Ends 5 r ↔ ∃ a, r = B a 2 3 := by
  constructor
  · rintro ⟨a, i, j, e, rfl⟩
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩; exact ⟨a, 0, 0, rfl, rfl⟩

theorem conn0 (k : ℕ) (h : 2 ≤ k) (h' : k ≤ 3) : Conn (T 5 k) (f0 k) := by
  intro p kp
  have all : ∀ x, T 5 k x → p x = p [false, false, false, false, false] := by
    intro x s
    rcases (by omega : k = 2 ∨ k = 3) with rfl | rfl
    · refine chain_pure kp L2.tail _ (by decide +kernel) x ?_
      have : ∀ x : W, x.length = 5 → T 5 2 x → x ∈ [false,false,false,false,false] :: L2.tail :=
        five (by decide +kernel)
      exact this x s.1 s
    · refine chain_pure kp L3.tail _ (by decide +kernel) x ?_
      have : ∀ x : W, x.length = 5 → T 5 3 x → x ∈ [false,false,false,false,false] :: L3.tail :=
        five (by decide +kernel)
      exact this x s.1 s
  intro x y sx sy; rw [all x sx, all y sy]

theorem half0 (k : ℕ) (h : 4 ≤ k) (h' : k ≤ 5) (p : W → Prop) (kp : Pure (T 5 k) (f0 k) p)
    (a : Bool) (l l' : W) (s : T 5 k (a :: l)) (s' : T 5 k (a :: l')) :
    p (a :: l) = p (a :: l') := by
  have all : ∀ x, x.length = 5 → p x = p (x.head?.getD true :: [!(x.head?.getD true),
      x.head?.getD true, x.head?.getD true, x.head?.getD true]) := by
    have c0 : ∀ x : W, x.length = 5 → x.head? = some false →
        x ∈ [false, true, false, false, false] :: L4.tail := five (by decide +kernel)
    have c1 : ∀ x : W, x.length = 5 → x.head? = some true →
        x ∈ [true, false, true, true, true] :: L4'.tail := five (by decide +kernel)
    have d0 : ([false, true, false, false, false] :: L4.tail).IsChain
        (fun x y => T 5 k x ∧ f0 k x = y) := by interval_cases k <;> decide +kernel
    have d1 : ([true, false, true, true, true] :: L4'.tail).IsChain
        (fun x y => T 5 k x ∧ f0 k x = y) := by interval_cases k <;> decide +kernel
    intro x hx
    match x, hx with
    | false :: m, hx => exact chain_pure kp L4.tail _ d0 _ (c0 _ hx rfl)
    | true :: m, hx => exact chain_pure kp L4'.tail _ d1 _ (c1 _ hx rfl)
  rw [all _ s.1, all _ s'.1]; rfl

theorem word0 (s : Bool → W) (h : ∀ a, (s a).head? = some a ∧ T 5 2 (s a) ∧
    ∀ b, s a ≠ Z 0 b ∧ s a ≠ X 0 b ∧ s a ≠ Wd 0 b) : Word 0 s := by
  refine ⟨fun a => ?_, fun a => (h a).2.1, fun a b => ((h a).2.2 b).1, fun a b => ((h a).2.2 b).2.1,
    fun a b => ((h a).2.2 b).2.2⟩
  have := (h a).1
  cases e : s a with
  | nil => rw [e] at this; simp at this
  | cons b l => rw [e] at this; simp at this; exact ⟨l, by rw [this]⟩

theorem lev0 : Lev 0 f0 g0 u0 v0 u0' v0' := by
  have L5 : 2*0+5 = 5 := rfl
  refine ⟨⟨rfl, le_rfl, mv0 2 le_rfl (by omega), ?_⟩, ?_, ?_, mv0, ?_, ?_, ?_, ?_, half0, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r
    rw [ends5]
    constructor
    · intro s
      have key : ∀ x : W, x.length = 5 → St (T 5 2) (f0 2) x → ∃ a, fl x = B a 2 3 :=
        five (by decide +kernel)
      obtain ⟨a, h⟩ := key _ s.1.1 s
      exact ⟨a, by rw [← h, fl_fl]⟩
    · rintro ⟨a, rfl⟩; revert a; decide +kernel
  · exact (conn0 2 le_rfl (by omega)).meets (r := B true 2 3) (by decide +kernel)
      ((ends5 _).mpr ⟨_, rfl⟩)
  · intro q hq
    refine ⟨fun a => hq.1 _ ((X_T 0 a)) (by revert a; decide +kernel), fun r hr hn => ?_⟩
    obtain ⟨a, rfl⟩ := (ends5 r).mp hr
    exact absurd rfl (hn a)
  · intro k h h' x s
    have key : ∀ x : W, x.length = 5 → St (T 5 k) (f0 k) x → Lo (f0 k x) := by
      apply five
      have : k ≤ 5 := h'
      interval_cases k <;> decide +kernel
    exact key x s.1.1 s
  · intro k h ev h' x
    have key : ∀ x : W, x.length = 5 → (St (T 5 k) (f0 k) x ↔ St (T 5 (k+1)) (f0 (k+1)) x) := by
      apply five
      have : k ≤ 4 := by omega
      interval_cases k
      · decide +kernel
      · omega
      · decide +kernel
    exact ⟨fun s => (key x s.1.1).mp s, fun s => (key x s.1.1).mpr s⟩
  · intro k h h' _; exact conn0 k h h'
  · intro k h h' a
    have : k ≤ 3 := h'
    refine ⟨[!a, a, a, a], ?_⟩
    interval_cases k <;> revert a <;> decide +kernel
  · intro k h h' x s
    have key : ∀ x : W, x.length = 5 → ¬ St (T 5 k) (f0 k) x := by
      apply five
      have : 4 ≤ k := h
      have : k ≤ 5 := h'
      interval_cases k <;> decide +kernel
    exact key x s.1.1 s
  · intro k h h' a
    have : k ≤ 5 := h'
    interval_cases k <;> revert a <;> unfold Dir sgn <;> decide +kernel
  · intro k h h' a
    have : k ≤ 3 := h'
    interval_cases k; revert a; unfold Dir sgn; decide +kernel
  · intro k h h' a
    have : k ≤ 5 := h'
    interval_cases k <;> revert a <;> decide +kernel
  · intro k h h' a
    have : k ≤ 5 := h'
    interval_cases k <;> revert a <;> decide +kernel
  · exact word0 _ (by decide +kernel)
  · exact word0 _ (by decide +kernel)
  · exact word0 _ (by decide +kernel)
  · exact word0 _ (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro k h h' a
    have : 4 ≤ k := h
    have : k ≤ 5 := h'
    interval_cases k <;> revert a <;> decide +kernel
  · intro k h h' a
    have : 2 ≤ k := h
    have : k ≤ 3 := h'
    interval_cases k <;> revert a <;> decide +kernel

/-- Circuits exist at every level. -/
theorem levels : ∀ m, ∃ f g : ℕ → W → W, ∃ u v u' v' : Bool → W, Lev m f g u v u' v' ∧
    ∃ F G, Out m f u' v' 4 F G
  | 0 => ⟨f0, g0, u0, v0, u0', v0', lev0, lev0.outTop (j := 2) (by omega) (by omega)⟩
  | m+1 => by
    obtain ⟨f, g, u, v, u', v', L, four⟩ := levels m
    exact L.next four
end Rows

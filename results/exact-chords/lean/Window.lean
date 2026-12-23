import Close

/-! Pigeonhole along the chain: for each parent, a long window in which every block is of the
first shape with exactly one contact in its detour, unless a cycle with `k` chords exists. -/
namespace ExactChords
open Classical

variable {V : Type*} {G : SimpleGraph V}

/-- Four induced routes covering a block outside its detour. -/
def Kd.alt : ℕ → Kd V → List V
  | _, .t1 pre _ suf => pre ++ suf
  | 0, .t2 pre x y _ _ _ _ _ suf => pre ++ x :: y :: suf
  | 1, .t2 pre _ y b _ _ _ _ suf => pre ++ b :: y :: suf
  | 2, .t2 pre _ _ b _ _ v1 _ suf => pre ++ b :: v1 :: suf
  | _, .t2 pre _ _ _ _ u _ v2 suf => pre ++ u :: v2 :: suf

theorem alt_facts {K : Kd V} {r e : V} {S Y : Set V} (h : Placed G K r e S Y) (a : ℕ) :
    Ind G (K.alt a) ∧ (∀ v ∈ K.alt a, v ∈ K.verts) ∧ (K.alt a).head? = some r ∧
      (K.alt a).getLast? = some e := by
  have h1 := h.ok
  have h2 : K.pre.head? = some r := h.head
  have h3 : K.suf.getLast? = some e := h.last
  cases K with
  | t1 pre D suf =>
    simp only [Kd.pre, Kd.suf] at h2 h3
    refine ⟨h1.2.2.2.1, ?_, ?_, last_append h3⟩
    · intro v hv; simp [Kd.alt, Kd.verts] at hv ⊢; tauto
    · simp [Kd.alt, List.head?_append, h2]
  | t2 pre x y b D u v1 v2 suf =>
    simp only [Kd.pre, Kd.suf] at h2 h3
    have hl : ∀ p q, (pre ++ p :: q :: suf).getLast? = some e := fun p q =>
      last_append (last_append (A := [p, q]) h3)
    have hh : ∀ l, (pre ++ l).head? = some r := fun l => by simp [List.head?_append, h2]
    obtain ⟨-, -, -, o1, o2, -, -, -, o3, o4, -⟩ := h1
    match a with
    | 0 => exact ⟨o1, fun v hv => by simp [Kd.alt, Kd.verts] at hv ⊢; tauto, hh _, hl _ _⟩
    | 1 => exact ⟨o2, fun v hv => by simp [Kd.alt, Kd.verts] at hv ⊢; tauto, hh _, hl _ _⟩
    | 2 => exact ⟨o3, fun v hv => by simp [Kd.alt, Kd.verts] at hv ⊢; tauto, hh _, hl _ _⟩
    | n + 3 => exact ⟨o4, fun v hv => by simp [Kd.alt, Kd.verts] at hv ⊢; tauto, hh _, hl _ _⟩

theorem frame_alt (K : Kd V) : ∀ v ∈ K.frame, ∃ a < 4, v ∈ K.alt a := by
  intro v hv
  cases K with
  | t1 pre D suf => exact ⟨0, by omega, hv⟩
  | t2 pre x y b D u v1 v2 suf =>
    simp only [Kd.frame, List.mem_append, List.mem_singleton] at hv
    rcases hv with (((((((h | h) | h) | h) | h) | h) | h) | h)
    · exact ⟨0, by omega, by simp [Kd.alt, h]⟩
    · exact ⟨0, by omega, by simp [Kd.alt, h]⟩
    · exact ⟨0, by omega, by simp [Kd.alt, h]⟩
    · exact ⟨1, by omega, by simp [Kd.alt, h]⟩
    · exact ⟨3, by omega, by simp [Kd.alt, h]⟩
    · exact ⟨2, by omega, by simp [Kd.alt, h]⟩
    · exact ⟨3, by omega, by simp [Kd.alt, h]⟩
    · exact ⟨0, by omega, by simp [Kd.alt, h]⟩

theorem cnt_all {p : ℕ → Prop} {i n : ℕ} (h : ∀ m, i ≤ m → m < i + n → p m) : cnt p i n = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cnt_add, ih (fun m h1 h2 => h m h1 (by omega)), cnt_one, ite_eq_left (h _ (by omega) (by omega))]

/-- The first and the last of many marked indices, with many others between them. -/
theorem ends (S : ℕ → Prop) {i n c : ℕ} (h : c + 2 ≤ cnt S i n) :
    ∃ p m, i ≤ p ∧ p + 1 + m < i + n ∧ S p ∧ S (p + 1 + m) ∧ c ≤ cnt S (p + 1) m := by
  obtain ⟨p, m, h1, h2, h3, h4⟩ := cnt_first S (c + 1) n i h
  obtain ⟨m', h5, h6, h7⟩ := cnt_last S c m (p + 1) h4
  exact ⟨p, m', h1, by omega, h3, h6, h7⟩

/-- Window needed to find `M` consecutive good blocks. -/
def wn (k M : ℕ) : ℕ := (M * (k + 2) ^ (k + 3) + 1) * (k + 2) ^ 4

section
variable {A H : Set V} {N k : ℕ} {b : ℕ → Blk V} (c : Chn G A H N b) (hno : ¬ HasCyc G k)
include c hno

omit hno in
theorem f_notMem {i j : ℕ} (hi : i < N) (hj : j < N) {P : List V}
    (h : ∀ v ∈ P, v ∈ insert (b i).r (b i).X) : (b j).f ∉ P := fun hm =>
  (c.good j hj).fH (W_H c hi (h _ hm))

/-- A window whose blocks have no contact outside their detours. -/
theorem clean_window {i j M : ℕ} (hj : j < N) (hij : i + (M + 1) * (k + 2) ^ 4 ≤ j) :
    ∃ i', i ≤ i' ∧ i' + M ≤ i + (M + 1) * (k + 2) ^ 4 ∧
      ∀ m, i' ≤ m → m < i' + M → Clean G [(b j).f] (b m) := by
  let T : ℕ → ℕ → Prop := fun a m => ∃ v ∈ ((b m).K.alt a).tail, G.Adj (b j).f v
  obtain ⟨i1, h1, h2, h3⟩ := thin_list (k + 2) (M + 1) [T 0, T 1, T 2, T 3] i (by
    have key : ∀ a, cnt (T a) i ((M + 1) * (k + 2) ^ 4) < k + 2 := by
      intro a
      obtain ⟨L, l1, l2, -, l4⟩ := run_ind c (fun m => (b m).K.alt a) (b j).f i
        ((M + 1) * (k + 2) ^ 4) (by omega) (fun m _ h2 => alt_facts (c.good m (by omega)).placed a)
      have hpos : 0 < (M + 1) * (k + 2) ^ 4 := by positivity
      have := offpath hno l1 (f_notMem c (i := i) (by omega) hj l2.mem)
      exact lt_of_le_of_lt l4 (by omega)
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;> exact key _)
  simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd] at h2
  have hT : ∀ a < 4, ∀ m, i1 ≤ m → m < i1 + (M + 1) → ¬ T a m := by
    intro a ha
    have : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> exact h3 _ (by simp)
  refine ⟨i1 + 1, by omega, by omega, ?_⟩
  intro m hm1 hm2
  refine X_eq_zero.2 fun a ha v hv hav => ?_
  rw [List.mem_singleton.1 ha] at hav
  obtain ⟨a, ha4, hva⟩ := frame_alt _ v hv
  obtain ⟨-, -, f3, -⟩ := alt_facts (c.good m (by omega)).placed a
  cases hL : (b m).K.alt a with
  | nil => rw [hL] at f3; simp at f3
  | cons z L =>
    rw [hL] at f3 hva
    obtain rfl : z = (b m).r := by simpa using f3
    rcases List.mem_cons.1 hva with rfl | hva
    · -- the anchor is the last vertex of the previous block
      obtain ⟨m, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
      have hg := c.good m (by omega)
      obtain ⟨-, -, g3, g4⟩ := alt_facts hg.placed 0
      refine hT 0 (by omega) m (by omega) (by omega) ⟨(b (m + 1)).r, ?_, hav⟩
      rw [← (c.link m (by omega)).1]
      cases hL' : (b m).K.alt 0 with
      | nil => rw [hL'] at g3; simp at g3
      | cons z' L' =>
        rw [hL'] at g3 g4
        obtain rfl : z' = (b m).r := by simpa using g3
        refine (List.mem_cons.1 (List.mem_of_getLast? g4)).resolve_left fun e => ?_
        exact hg.rX (e ▸ hg.eX)
    · exact hT a ha4 m (by omega) (by omega) ⟨v, by rw [hL]; exact hva, hav⟩

variable {i j n : ℕ} (hj : j < N) (hij : i + n < j)
  (hcl : ∀ m, i ≤ m → m < i + n → Clean G [(b j).f] (b m))
include hj hij hcl

/-- Cycles through one parent, entering and leaving in two detours. -/
theorem through {p m w1 w2 : ℕ} {S : ℕ → Prop} (hp : i ≤ p) (hm : p + 1 + m < i + n)
    (h1 : LE G [(b j).f] (b p) (b j).f w1) (h2 : RE G [(b j).f] (b (p + 1 + m)) (b j).f w2)
    (ws : List ℕ) (hc : ws.length ≤ cnt S (p + 1) m)
    (hS : ∀ q, i ≤ q → q < i + n → S q → ∀ w ∈ ws, OF G [(b j).f] (b q) w) :
    w1 + ws.sum + w2 ≠ k + 2 := by
  intro hw
  obtain ⟨P, p1, p2, p3, p4, p5, -, p7⟩ := thru c (S := S) (by omega) (by simp)
    (fun q h1 h2 => hcl q (by omega) (by omega)) h1 h2 ws
    (fun q h1 h2 => hS q (by omega) (by omega)) hc
  exact hno (cyc_via p1 (f_notMem c (i := p) (by omega) hj p3) p2 p4 p5 (hw ▸ p7))

/-- First shape, `d ≥ 1` contacts. -/
theorem col_d {d x y z : ℕ} (hx : x < d) (hy : y < d) (h : x + y + (d + 1) * z = k) :
    cnt (fun m => IsT1 (b m).K ∧ X G [(b j).f] (b m).K.D = d) i n < k + 2 := by
  by_contra hlt
  obtain ⟨p, m, h1, h2, h3, h4, h5⟩ := ends _ (not_lt.1 hlt)
  obtain ⟨B, b1, -, b2⟩ := le_t1 (c.good p (by omega)) (hcl p h1 (by omega)) h3.1 (b j).f
    (c := x + 1) (by omega) (by rw [h3.2]; omega)
  obtain ⟨B', b1', -, b2'⟩ := re_t1 (c.good _ (by omega)) (hcl _ (by omega) h2) h4.1 (b j).f
    (c := y + 1) (by omega) (by rw [h4.2]; omega)
  rw [b1] at b2
  rw [b1'] at b2'
  have hz : z ≤ (d + 1) * z := Nat.le_mul_of_pos_left _ (by omega)
  refine through c hno hj hij hcl h1 h2 b2 b2' (List.replicate z (d + 1))
    (le_trans (by rw [List.length_replicate]; omega : _ ≤ k) h5) ?_ ?_
  · intro q q1 q2 q3 w hw
    rw [List.eq_of_mem_replicate hw, ← q3.2]
    exact of_t1 (c.good q (by omega)) (hcl q q1 q2) q3.1
  · rw [List.sum_replicate, smul_eq_mul, Nat.mul_comm z]; omega

/-- First shape, more than `k` contacts. -/
theorem col_many : cnt (fun m => IsT1 (b m).K ∧ k + 1 ≤ X G [(b j).f] (b m).K.D) i n < k + 2 := by
  by_contra hlt
  obtain ⟨p, m, h1, h2, h3, h4, h5⟩ := ends _ (not_lt.1 hlt)
  obtain ⟨B, b1, -, b2⟩ := le_t1 (c.good p (by omega)) (hcl p h1 (by omega)) h3.1 (b j).f
    (c := k + 1) (by omega) h3.2
  obtain ⟨B', b1', -, b2'⟩ := re_t1 (c.good _ (by omega)) (hcl _ (by omega) h2) h4.1 (b j).f
    (c := 1) (by omega) (by omega)
  rw [b1] at b2
  rw [b1'] at b2'
  exact through c hno hj hij hcl (S := fun _ => True) h1 h2 b2 b2' [] (by simp) (fun _ _ _ _ w hw => by simp at hw)
    (by simp)

/-- Second shape, with contacts. -/
theorem col_two (hk : 4 ≤ k) :
    cnt (fun m => ¬ IsT1 (b m).K ∧ 1 ≤ X G [(b j).f] (b m).K.D) i n < k + 2 := by
  by_contra hlt
  obtain ⟨p, m, h1, h2, h3, h4, h5⟩ := ends _ (not_lt.1 hlt)
  obtain ⟨s, hs, b2⟩ := le_t2 (c.good p (by omega)) (hcl p h1 (by omega)) h3.1 h3.2
  obtain ⟨s', hs', b2'⟩ := re_t2 (c.good _ (by omega)) (hcl _ (by omega) h2) h4.1 h4.2
  have harith : ∃ w w' z, (w = 0 ∨ w = 1 + s) ∧ (w' = 0 ∨ w' = 1 + s') ∧ w + w' + 3 * z = k := by
    have h3 : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    have e1 : s = 0 ∨ s = 1 := by omega
    have e2 : s' = 0 ∨ s' = 1 := by omega
    rcases h3 with h3 | h3 | h3
    · exact ⟨0, 0, k / 3, by omega, by omega, by omega⟩
    · rcases e1 with rfl | rfl
      · exact ⟨1, 0, k / 3, by omega, by omega, by omega⟩
      · rcases e2 with rfl | rfl
        · exact ⟨0, 1, k / 3, by omega, by omega, by omega⟩
        · exact ⟨2, 2, k / 3 - 1, by omega, by omega, by omega⟩
    · rcases e1 with rfl | rfl
      · rcases e2 with rfl | rfl
        · exact ⟨1, 1, k / 3, by omega, by omega, by omega⟩
        · exact ⟨0, 2, k / 3, by omega, by omega, by omega⟩
      · exact ⟨2, 0, k / 3, by omega, by omega, by omega⟩
  obtain ⟨w, w', z, e1, e2, e3⟩ := harith
  refine through c hno hj hij hcl h1 h2 (b2 w e1) (b2' w' e2) (List.replicate z 3)
    (le_trans (by rw [List.length_replicate]; omega : _ ≤ k) h5) ?_ ?_
  · intro q q1 q2 q3 w hw
    rw [List.eq_of_mem_replicate hw]
    exact of_t2_three (c.good q (by omega)) (hcl q q1 q2) q3.1
  · rw [List.sum_replicate, smul_eq_mul]; omega

variable (cA : Conn G A) (mA : ∀ a ∈ A, Miss G a H) (dA : ∀ a ∈ A, a ∉ H)
include cA mA dA

/-- No contacts, first shape. -/
theorem col_zero1 : cnt (fun m => IsT1 (b m).K ∧ X G [(b j).f] (b m).K.D = 0) i n < k + 2 := by
  by_contra hlt
  obtain ⟨p, m, h1, h2, h3, h4⟩ := cnt_first _ k n i (le_trans (by omega : k + 1 ≤ k + 2) (not_lt.1 hlt))
  refine hno (close_top c cA mA dA (i := p) (n := m) (j := j) (by omega) hj
    (fun q q1 q2 => hcl q (by omega) (by omega)) (List.replicate k 1) ?_
    (by rw [List.length_replicate]; exact h4) (by simp))
  intro q q1 q2 q3 w hw
  have := of_t1 (c.good q (by omega)) (hcl q (by omega) (by omega)) q3.1
  rw [q3.2] at this
  rw [List.eq_of_mem_replicate hw]; exact this

/-- No contacts, second shape. -/
theorem col_zero2 (hk : 4 ≤ k) :
    cnt (fun m => ¬ IsT1 (b m).K ∧ X G [(b j).f] (b m).K.D = 0) i n < k + 2 := by
  by_contra hlt
  obtain ⟨p, m, h1, h2, h3, h4⟩ := cnt_first _ k n i (le_trans (by omega : k + 1 ≤ k + 2) (not_lt.1 hlt))
  have hws : ∃ ws : List ℕ, ws.sum = k ∧ ws.length ≤ k ∧ ∀ w ∈ ws, w = 2 ∨ w = 3 := by
    by_cases he : k % 2 = 0
    · refine ⟨List.replicate (k / 2) 2, ?_, ?_, fun w hw => Or.inl (List.eq_of_mem_replicate hw)⟩
      · rw [List.sum_replicate, smul_eq_mul]; omega
      · rw [List.length_replicate]; omega
    · refine ⟨3 :: List.replicate ((k - 3) / 2) 2, ?_, ?_, fun w hw => ?_⟩
      · rw [List.sum_cons, List.sum_replicate, smul_eq_mul]; omega
      · rw [List.length_cons, List.length_replicate]; omega
      · rcases List.mem_cons.1 hw with h | h
        · exact Or.inr h
        · exact Or.inl (List.eq_of_mem_replicate h)
  obtain ⟨ws, w1, w2, w3⟩ := hws
  refine hno (close_top c cA mA dA (i := p) (n := m) (j := j) (by omega) hj
    (fun q q1 q2 => hcl q (by omega) (by omega)) ws ?_ (w2.trans h4) w1)
  intro q q1 q2 q3 w hw
  have hg := c.good q (by omega)
  have hq := hcl q (by omega) (by omega)
  rcases w3 w hw with rfl | rfl
  · have := of_t2_two hg hq q3.1
    rwa [q3.2] at this
  · exact of_t2_three hg hq q3.1
omit hj hij hcl

/-- A long window of blocks of the first shape with exactly one contact each. -/
theorem good_window (hk : 4 ≤ k) {i j M : ℕ} (hj : j < N) (hij : i + wn k M < j) :
    ∃ i', i ≤ i' ∧ i' + M ≤ i + wn k M ∧ ∀ m, i' ≤ m → m < i' + M →
      Clean G [(b j).f] (b m) ∧ IsT1 (b m).K ∧ X G [(b j).f] (b m).K.D = 1 := by
  unfold wn at *
  obtain ⟨i1, h1, h2, h3⟩ := clean_window c hno hj hij.le
  set d : ℕ → ℕ := fun m => X G [(b j).f] (b m).K.D with hd
  let ps : List (ℕ → Prop) := [fun m => IsT1 (b m).K ∧ d m = 0, fun m => ¬ IsT1 (b m).K ∧ d m = 0,
    fun m => ¬ IsT1 (b m).K ∧ 1 ≤ d m, fun m => IsT1 (b m).K ∧ k + 1 ≤ d m] ++
    (List.range (k - 1)).map fun e m => IsT1 (b m).K ∧ d m = e + 2
  have hlen : ps.length = k + 3 := by simp [ps]; omega
  have hij1 : i1 + M * (k + 2) ^ (k + 3) < j := by omega
  obtain ⟨i2, g1, g2, g3⟩ := thin_list (k + 2) M ps i1 (by
    rw [hlen]
    intro p hp
    simp only [ps, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map,
      List.mem_range] at hp
    rcases hp with (rfl | rfl | rfl | rfl) | ⟨e, he, rfl⟩
    · exact col_zero1 c hno hj hij1 h3 cA mA dA
    · exact col_zero2 c hno hj hij1 h3 cA mA dA hk
    · exact col_two c hno hj hij1 h3 hk
    · exact col_many c hno hj hij1 h3
    · have hm := Nat.mod_lt k (show 0 < e + 3 by omega)
      have hdm := Nat.mod_add_div k (e + 3)
      exact col_d c hno hj hij1 h3 (d := e + 2) (x := k % (e + 3) / 2)
        (y := k % (e + 3) - k % (e + 3) / 2) (z := k / (e + 3)) (by omega) (by omega)
        (by rw [show e + 2 + 1 = e + 3 by omega]; omega))
  rw [hlen] at g2
  refine ⟨i2, by omega, by omega, ?_⟩
  intro m m1 m2
  have a0 := g3 (fun m => IsT1 (b m).K ∧ d m = 0) (by simp [ps]) m m1 m2
  have a1 := g3 (fun m => ¬ IsT1 (b m).K ∧ d m = 0) (by simp [ps]) m m1 m2
  have a2 := g3 (fun m => ¬ IsT1 (b m).K ∧ 1 ≤ d m) (by simp [ps]) m m1 m2
  have a3 := g3 (fun m => IsT1 (b m).K ∧ k + 1 ≤ d m) (by simp [ps]) m m1 m2
  have a4 : ∀ e < k - 1, ¬ (IsT1 (b m).K ∧ d m = e + 2) := fun e he =>
    g3 (fun m => IsT1 (b m).K ∧ d m = e + 2)
      (List.mem_append_right _ (List.mem_map.2 ⟨e, List.mem_range.2 he, rfl⟩)) m m1 m2
  have ht : IsT1 (b m).K := by
    by_contra ht
    simp only [ht, not_false_eq_true, true_and] at a1 a2
    omega
  simp only [ht, true_and] at a0 a3 a4
  refine ⟨h3 m (by omega) (by omega), ht, ?_⟩
  show d m = 1
  by_contra h1
  exact a4 (d m - 2) (by omega) (by omega)
end
end ExactChords

import Tour.Cube
import Tour.Parity

/-! Rank three for odd `n`: words with at most two changes are circular intervals. -/
namespace Alternating
open List
set_option autoImplicit false
variable {n : ℕ}

theorem dec_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : decide P = decide Q :=
  decide_eq_decide.mpr h
theorem dec_compl {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ ¬ Q) :
    (true ^^ decide Q) = decide P := by
  by_cases q : Q <;> simp [h, q]

/-- The word that is minus on the `j` circular sites beginning at `-s`. -/
def W (n j s : ℕ) : Sign n := fun i => decide ((i.val + s) % n < j)

theorem md {i s : ℕ} (h : i < n) (h' : s ≤ n) :
    (i + s) % n = if i + s < n then i + s else i + s - n := by
  split
  · exact Nat.mod_eq_of_lt (by assumption)
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

theorem W_period (j : ℕ) : W n j n = W n j 0 := by
  funext i; simp [W]

theorem W_zero (s : ℕ) : W n 0 s = fun _ => false := by funext i; simp [W]
theorem W_full (s : ℕ) : W n n s = fun _ => true := by
  funext i; simp [W, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)]

theorem adj_of_flip {x y : Sign n} (j : ℕ) (hj : j < n) (a : y ⟨j, hj⟩ ≠ x ⟨j, hj⟩)
    (b : ∀ i : Fin n, i.val ≠ j → y i = x i) : Adj x y := by
  refine ⟨⟨j, hj⟩, fun i => ?_⟩
  split
  · next h => subst h; revert a; cases y _ <;> cases x _ <;> simp
  · next h => exact b i fun e => h (Fin.ext e)

/-- Lengthen at the far end. -/
theorem adj_far {j s : ℕ} (h : j < n) (hs : s ≤ n) : Adj (W n j s) (W n (j+1) s) := by
  refine adj_of_flip (if s ≤ j then j - s else j + n - s) (by split <;> omega) ?_ ?_
  · simp only [W]
    rw [md (by split <;> omega) hs]
    split <;> split <;> simp <;> omega
  · intro i hi
    simp only [W]
    rw [md i.isLt hs]
    have := i.isLt
    split at hi <;> split <;> simp <;> omega

/-- Lengthen at the near end. -/
theorem adj_near {j s : ℕ} (h : j < n) (hs : s < n) : Adj (W n j s) (W n (j+1) (s+1)) := by
  refine adj_of_flip (n - 1 - s) (by omega) ?_ ?_
  · simp only [W]
    rw [md (by omega) hs.le, md (by omega) (by omega)]
    split <;> split <;> simp <;> omega
  · intro i hi
    simp only [W]
    rw [md i.isLt hs.le, md i.isLt (by omega)]
    have := i.isLt
    split <;> split <;> simp <;> omega

theorem W_inj {j j' s s' : ℕ} (h : 1 ≤ j) (h' : 1 ≤ j') (l : j < n) (l' : j' < n)
    (hs : s < n) (hs' : s' < n) (e : W n j s = W n j' s') : j = j' ∧ s = s' := by
  have at' : ∀ i (hi : i < n), (((if i + s < n then i + s else i + s - n) < j) ↔
      ((if i + s' < n then i + s' else i + s' - n) < j')) := by
    intro i hi
    have := congrFun e ⟨i, hi⟩
    simp only [W, decide_eq_decide] at this
    rwa [md hi hs.le, md hi hs'.le] at this
  have ss : s = s' := by
    have a := at' (if s = 0 then 0 else n - s) (by split <;> omega)
    have b := at' (n - 1 - s) (by omega)
    split at a <;> split at a <;> (try split at a) <;> split at b <;> (try split at b) <;> omega
  subst ss
  refine ⟨?_, rfl⟩
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with c | c
  · have a := at' (if s ≤ j then j - s else j + n - s) (by split <;> omega)
    split at a <;> split at a <;> omega
  · have a := at' (if s ≤ j' then j' - s else j' + n - s) (by split <;> omega)
    split at a <;> split at a <;> omega

/-- Few changes: an initial value flipped on one interval of sites. -/
theorem shape (x : Sign n) (hn : 0 < n) (h : Changes x ≤ 2) :
    ∃ p q, p ≤ q ∧ q < n ∧ ∀ i : Fin n, x i = (x ⟨0, hn⟩ ^^ decide (p < i.val ∧ i.val ≤ q)) := by
  set u : Marks n := fun i => if h : i.val+1 < n then x i ^^ x ⟨i.val+1,h⟩ else false with hu
  have key : ∀ m, m < n →
      (count u m = 0 → ∀ i : Fin n, i.val ≤ m → x i = x ⟨0, hn⟩) ∧
      (count u m = 1 → ∃ p, p < m ∧ ∀ i : Fin n, i.val ≤ m →
        x i = (x ⟨0, hn⟩ ^^ decide (p < i.val))) ∧
      (count u m = 2 → ∃ p q, p < q ∧ q < m ∧ ∀ i : Fin n, i.val ≤ m →
        x i = (x ⟨0, hn⟩ ^^ decide (p < i.val ∧ i.val ≤ q))) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ i hi => congrArg x (Fin.ext (by simpa using hi)), ?_, ?_⟩ <;> simp [count]
    | succ m ih =>
      intro hm
      obtain ⟨h0, h1, h2⟩ := ih (by omega)
      have cm : count u (m+1) = count u m + (x ⟨m, by omega⟩ ^^ x ⟨m+1, hm⟩).toNat := by
        rw [count, dite_eq_left (show m < n by omega)]
        simp [hu, hm]
      have ext : ∀ (P : ℕ → Prop) [DecidablePred P],
          (∀ i : Fin n, i.val ≤ m → x i = (x ⟨0, hn⟩ ^^ decide (P i.val))) →
          x ⟨m+1, hm⟩ = (x ⟨0, hn⟩ ^^ decide (P (m+1))) →
          ∀ i : Fin n, i.val ≤ m+1 → x i = (x ⟨0, hn⟩ ^^ decide (P i.val)) := by
        intro P _ a b i hi
        rcases Nat.lt_or_ge i.val (m+1) with c | c
        · exact a i (by omega)
        · have : i = ⟨m+1, hm⟩ := Fin.ext (by simp; omega)
          rw [this]; exact b
      rw [cm]
      cases same : (x ⟨m, by omega⟩ ^^ x ⟨m+1, hm⟩) with
      | false =>
        have eq : x ⟨m+1, hm⟩ = x ⟨m, by omega⟩ := by
          revert same; cases x ⟨m, _⟩ <;> cases x ⟨m+1, _⟩ <;> simp
        simp only [Bool.toNat_false, add_zero]
        refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩
        · have := ext (fun _ => False) (by simpa using h0 c) (by simp [eq, h0 c ⟨m, by omega⟩])
          simpa using this
        · obtain ⟨p, hp, f⟩ := h1 c
          refine ⟨p, by omega, ext (fun i => p < i) f ?_⟩
          rw [eq, f _ le_rfl]; simp [hp, show p < m+1 by omega]
        · obtain ⟨p, q, hp, hq, f⟩ := h2 c
          refine ⟨p, q, hp, by omega, ext (fun i => p < i ∧ i ≤ q) f ?_⟩
          rw [eq, f _ le_rfl]; simp [show ¬ m ≤ q by omega, show ¬ m+1 ≤ q by omega]
      | true =>
        have eq : x ⟨m+1, hm⟩ = !x ⟨m, by omega⟩ := by
          revert same; cases x ⟨m, _⟩ <;> cases x ⟨m+1, _⟩ <;> simp
        simp only [Bool.toNat_true]
        refine ⟨fun c => by omega, fun c => ?_, fun c => ?_⟩
        · refine ⟨m, by omega, ext (fun i => m < i) (fun i hi => ?_) ?_⟩
          · simp [h0 (by omega) i hi, show ¬ m < i.val by omega]
          · rw [eq, h0 (by omega) _ le_rfl]; simp
        · obtain ⟨p, hp, f⟩ := h1 (by omega)
          refine ⟨p, m, hp, by omega, ext (fun i => p < i ∧ i ≤ m) (fun i hi => ?_) ?_⟩
          · rw [f i hi]; simp [hi]
          · rw [eq, f _ le_rfl]; simp [hp]
  obtain ⟨h0, h1, h2⟩ := key (n-1) (by omega)
  have hc : count u (n-1) ≤ 2 := h
  have le : ∀ i : Fin n, i.val ≤ n-1 := fun i => by have := i.isLt; omega
  rcases (by omega : count u (n-1) = 0 ∨ count u (n-1) = 1 ∨ count u (n-1) = 2) with c | c | c
  · exact ⟨0, 0, le_rfl, hn, fun i => by
      rw [h0 c i (le i), decide_eq_false (show ¬ (0 < i.val ∧ i.val ≤ 0) by omega), Bool.xor_false]⟩
  · obtain ⟨p, hp, f⟩ := h1 c
    exact ⟨p, n-1, by omega, by omega, fun i => by rw [f i (le i)]; simp [le i]⟩
  · obtain ⟨p, q, a, b, f⟩ := h2 c
    exact ⟨p, q, by omega, by omega, fun i => f i (le i)⟩

theorem interval_of_tope (x : Sign n) (hn : 0 < n) (h : Changes x ≤ 2) :
    x = (fun _ => false) ∨ x = (fun _ => true) ∨
      ∃ j s, 1 ≤ j ∧ j < n ∧ s < n ∧ x = W n j s := by
  obtain ⟨p, q, pq, qn, f⟩ := shape x hn h
  cases h0 : x ⟨0, hn⟩ with
  | false =>
    rw [h0] at f
    rcases Nat.eq_or_lt_of_le pq with rfl | lt
    · left; funext i; rw [f, decide_eq_false (by omega)]; rfl
    · refine .inr (.inr ⟨q-p, n-1-p, by omega, by omega, by omega, ?_⟩)
      funext i
      rw [f, W, md i.isLt (by omega), Bool.false_xor]
      have := i.isLt
      exact dec_congr (by split <;> omega)
  | true =>
    rw [h0] at f
    rcases Nat.eq_or_lt_of_le pq with rfl | lt
    · right; left; funext i; rw [f, decide_eq_false (by omega)]; rfl
    · refine .inr (.inr ⟨n-(q-p), n-1-q, by omega, by omega, by omega, ?_⟩)
      funext i
      rw [f, W, md i.isLt (by omega)]
      have := i.isLt
      exact dec_compl (by split <;> omega)

theorem count_le_two {u : Marks n} (a b : ℕ) (h : ∀ i, u i = true → i.val = a ∨ i.val = b) :
    ∀ m, m ≤ n → count u m ≤ (if a < m then 1 else 0) + (if b < m then 1 else 0)
  | 0, _ => by simp [count]
  | m+1, hm => by
    have ih := count_le_two a b h m (by omega)
    rw [count, dite_eq_left (show m < n by omega)]
    cases c : u ⟨m, by omega⟩ with
    | false => simp only [Bool.toNat_false]; split at ih <;> split at ih <;> split <;> split <;> omega
    | true =>
      have := h _ c
      simp only [Bool.toNat_true]
      split at ih <;> split at ih <;> split <;> split <;> simp at this <;> omega

theorem tope_W {j s : ℕ} (hs : s < n) : Changes (W n j s) ≤ 2 := by
  have := count_le_two (u := fun i : Fin n => if h : i.val+1 < n then
      W n j s i ^^ W n j s ⟨i.val+1,h⟩ else false)
    (if s + 1 ≤ j then j - s - 1 else j + n - s - 1) (n - 1 - s) ?_ (n-1) (by omega)
  · unfold Changes; split_ifs at this <;> omega
  · intro i hi
    split at hi
    · next h =>
      simp only [W] at hi
      rw [md i.isLt hs.le, md h hs.le] at hi
      split at hi <;> split at hi <;> split <;> simp at hi <;> omega
    · simp at hi

/-- Two consecutive steps of the rotation of intervals of lengths `j` and `j+1`. -/
def blk (n j s : ℕ) : List (Sign n) := [W n j s, W n (j+1) (s+1)]
/-- The rotation is cut into a long part and a single remaining block. -/
def seg (n : ℕ) (c : Bool) (j : ℕ) : List (Sign n) :=
  if c then (List.range (n-1)).flatMap (blk n j) else blk n j (n-1)
def st (n : ℕ) (c : Bool) : ℕ := if c then 0 else n-1
def path (n : ℕ) : ℕ → Bool → ℕ → List (Sign n)
  | 0, _, _ => []
  | r+1, c, j => seg n c j ++ path n r (!c) (j+2)

/-- Chain together with its last vertex. -/
def Run (u : Sign n) (l : List (Sign n)) (v : Sign n) : Prop :=
  (u :: l).IsChain Adj ∧ (u :: l).getLast (by simp) = v

theorem Run.append {u v w : Sign n} {l m : List (Sign n)} (a : Run u l v) (b : Run v m w) :
    Run u (l ++ m) w := by
  induction l generalizing u with
  | nil => obtain ⟨_, h⟩ := a; simp at h; subst h; simpa using b
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := a
    rw [List.isChain_cons_cons] at h1
    rw [List.getLast_cons_cons] at h2
    obtain ⟨g1, g2⟩ := ih ⟨h1.2, h2⟩
    refine ⟨?_, ?_⟩
    · rw [List.cons_append, List.isChain_cons_cons]; exact ⟨h1.1, g1⟩
    · simpa only [List.cons_append, List.getLast_cons_cons] using g2

theorem run_blk {j s : ℕ} {u : Sign n} (hj : j < n) (hs : s < n) (h : Adj u (W n j s)) :
    Run u (blk n j s) (W n (j+1) (s+1)) :=
  ⟨by simp [blk, h, adj_near hj hs], by simp [blk]⟩

theorem run_seg (c : Bool) {j : ℕ} (hn : 2 ≤ n) (h1 : 1 ≤ j) (hj : j < n) :
    Run (W n (j-1) (st n c)) (seg n c j) (W n (j+1) (st n (!c))) := by
  have a : ∀ s, s ≤ n → Adj (W n (j-1) s) (W n j s) := by
    intro s hs
    have := adj_far (n := n) (j := j-1) (s := s) (by omega) hs
    rwa [Nat.sub_add_cancel h1] at this
  cases c with
  | false =>
    have := run_blk (u := W n (j-1) (n-1)) hj (show n-1 < n by omega) (a _ (by omega))
    rw [show n-1+1 = n by omega, W_period] at this
    simpa [seg, st] using this
  | true =>
    have key : ∀ m, m + 1 ≤ n - 1 →
        Run (W n (j-1) 0) ((List.range (m+1)).flatMap (blk n j)) (W n (j+1) (m+1)) := by
      intro m
      induction m with
      | zero => intro _; simpa using run_blk hj (show 0 < n by omega) (a 0 (by omega))
      | succ m ih =>
        intro hm
        rw [List.range_succ, List.flatMap_append]
        refine (ih (by omega)).append ?_
        simpa using run_blk hj (show m+1 < n by omega) (adj_far hj (by omega)).symm
    have := key (n-2) (by omega)
    rw [show n-2+1 = n-1 by omega] at this
    simpa [seg, st] using this

theorem run_path (hn : 2 ≤ n) : ∀ (r : ℕ) (c : Bool) (j : ℕ), 1 ≤ j → j + 2*r ≤ n + 1 →
    ∃ s, s ≤ n ∧ Run (W n (j-1) (st n c)) (path n r c j) (W n (j-1+2*r) s)
  | 0, c, j, _, _ => ⟨st n c, by unfold st; split <;> omega, by simp [path], by simp [path]⟩
  | r+1, c, j, h1, h => by
    obtain ⟨s, hs, R⟩ := run_path hn r (!c) (j+2) (by omega) (by omega)
    refine ⟨s, hs, ?_⟩
    have := (run_seg c hn h1 (by omega)).append (by simpa using R)
    rwa [show j - 1 + 2*(r+1) = j + 2 - 1 + 2*r by omega]

theorem mem_seg {c : Bool} {j : ℕ} {x : Sign n} : x ∈ seg n c j ↔
    ∃ s, (if c then s < n-1 else s = n-1) ∧ (x = W n j s ∨ x = W n (j+1) (s+1)) := by
  cases c <;> simp [seg, blk]

theorem mem_path {x : Sign n} : ∀ (r : ℕ) (c : Bool) (j : ℕ), x ∈ path n r c j ↔
    ∃ i, i < r ∧ x ∈ seg n (c ^^ decide (i % 2 = 1)) (j+2*i)
  | 0, c, j => by simp [path]
  | r+1, c, j => by
    rw [path, List.mem_append, mem_path r]
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨0, by omega, by simpa using h⟩
      · refine ⟨i+1, by omega, ?_⟩
        rw [show j + 2*(i+1) = j+2+2*i by ring]
        convert h using 2
        rcases Nat.mod_two_eq_zero_or_one i with e | e <;> cases c <;>
          simp [e, show (i+1)%2 = 1 - i%2 by omega]
    · rintro ⟨_ | i, hi, h⟩
      · left; simpa using h
      · right
        refine ⟨i, by omega, ?_⟩
        rw [show j+2+2*i = j + 2*(i+1) by ring]
        convert h using 2
        rcases Nat.mod_two_eq_zero_or_one i with e | e <;> cases c <;>
          simp [e, show (i+1)%2 = 1 - i%2 by omega]

/-- Normal form of the members of a segment. -/
theorem seg_code {c : Bool} {j : ℕ} {x : Sign n} (hn : 2 ≤ n) (h : x ∈ seg n c j) :
    ∃ s t, (if c then s < n-1 else s = n-1) ∧ t < n ∧
      ((x = W n j t ∧ t = s) ∨ (x = W n (j+1) t ∧ (t = s+1 ∨ (t = 0 ∧ s+1 = n)))) := by
  obtain ⟨s, hs, h⟩ := mem_seg.mp h
  have sn : s < n := by split at hs <;> omega
  rcases h with rfl | rfl
  · exact ⟨s, s, hs, sn, .inl ⟨rfl, rfl⟩⟩
  · rcases Nat.lt_or_ge (s+1) n with g | g
    · exact ⟨s, s+1, hs, g, .inr ⟨rfl, .inl rfl⟩⟩
    · have e : s+1 = n := by omega
      exact ⟨s, 0, hs, by omega, .inr ⟨by rw [e, W_period], .inr ⟨rfl, e⟩⟩⟩

theorem seg_disjoint {c c' : Bool} {j j' : ℕ} {x : Sign n} (hn : 2 ≤ n) (h1 : 1 ≤ j)
    (h1' : 1 ≤ j') (hj : j+1 < n) (hj' : j'+1 < n) (p : j % 2 = j' % 2)
    (h : x ∈ seg n c j) (h' : x ∈ seg n c' j') : j = j' ∧ c = c' := by
  obtain ⟨s, t, a, b, d⟩ := seg_code hn h
  obtain ⟨s', t', a', b', d'⟩ := seg_code hn h'
  have key : j = j' ∧ s = s' := by
    rcases d with ⟨e, f⟩ | ⟨e, f⟩ <;> rcases d' with ⟨e', f'⟩ | ⟨e', f'⟩ <;>
      have := W_inj (by omega) (by omega) (by omega) (by omega) b b' (e.symm.trans e') <;> omega
  refine ⟨key.1, ?_⟩
  cases c <;> cases c' <;> simp at a a' ⊢ <;> omega

theorem nodup_seg (c : Bool) {j : ℕ} (hn : 2 ≤ n) (h1 : 1 ≤ j) (hj : j+1 < n) :
    (seg n c j).Nodup := by
  have nb : ∀ s, s < n → (blk n j s).Nodup := by
    intro s hs
    simp only [blk, List.nodup_cons, List.mem_singleton, List.not_mem_nil, not_false_eq_true,
      List.nodup_nil, and_true]
    intro e
    rcases Nat.lt_or_ge (s+1) n with g | g
    · have := W_inj h1 (by omega) (by omega) hj hs g e; omega
    · rw [show s+1 = n by omega, W_period] at e
      have := W_inj h1 (by omega) (by omega) hj hs (by omega) e; omega
  cases c with
  | false => simpa [seg] using nb (n-1) (by omega)
  | true =>
    simp only [seg, ite_true]
    rw [List.nodup_flatMap]
    refine ⟨fun s hs => nb s (by simp at hs; omega), ?_⟩
    refine (List.nodup_range (n := n-1)).pairwise_of_forall_ne ?_
    intro s hs t ht ne x hx hy
    simp only [List.mem_range] at hs ht
    simp only [blk, List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with e | e <;> rcases hy with e' | e' <;>
      have := W_inj (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (e.symm.trans e') <;> omega

theorem nodup_path (hn : 2 ≤ n) : ∀ (r : ℕ) (c : Bool) (j : ℕ), 1 ≤ j → j + 2*r ≤ n →
    (path n r c j).Nodup
  | 0, _, _, _, _ => by simp [path]
  | r+1, c, j, h1, h => by
    rw [path, List.nodup_append]
    refine ⟨nodup_seg c hn h1 (by omega), nodup_path hn r _ _ (by omega) (by omega), ?_⟩
    rintro a ha b hb rfl
    obtain ⟨i, hi, hb⟩ := (mem_path _ _ _).mp hb
    have := (seg_disjoint hn h1 (by omega) (by omega) (by omega) (by omega) ha hb).1
    omega

theorem ham_three (n : ℕ) (h : 3 ≤ n) (o : n % 2 = 1) : Ham (@Tope n 2) Adj := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2*m+1 := ⟨n/2, by omega⟩
  set n := 2*m+1 with hn
  have hn2 : 2 ≤ n := by omega
  let e : Sign n := fun _ => false
  let f : Sign n := fun _ => true
  obtain ⟨s, hs, A1, A2⟩ := run_path hn2 m true 1 le_rfl (by omega)
  obtain ⟨t, ht, B1, B2⟩ := run_path hn2 m false 1 le_rfl (by omega)
  simp only [show 1 - 1 = 0 from rfl, W_zero, Nat.zero_add] at A1 A2 B1 B2
  set P := path n m true 1 with hP
  set Q := path n m false 1 with hQ
  have cov : ∀ x, x ∈ P ∨ x ∈ Q ↔ ∃ j s, 1 ≤ j ∧ j < n ∧ s < n ∧ x = W n j s := by
    intro x
    constructor
    · intro hx
      have : ∃ c i, i < m ∧ x ∈ seg n c (1+2*i) := by
        rcases hx with hx | hx <;> obtain ⟨i, hi, hx⟩ := (mem_path _ _ _).mp hx <;>
          exact ⟨_, i, hi, hx⟩
      obtain ⟨c, i, hi, hx⟩ := this
      obtain ⟨s, t, _, ht, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ := seg_code hn2 hx
      · exact ⟨_, t, by omega, by omega, ht, rfl⟩
      · exact ⟨_, t, by omega, by omega, ht, rfl⟩
    · rintro ⟨j, s, h1, h2, h3, rfl⟩
      obtain ⟨i, s', hi, hs', hx⟩ : ∃ i s', i < m ∧ s' < n ∧
          (W n j s = W n (1+2*i) s' ∨ W n j s = W n (1+2*i+1) (s'+1)) := by
        rcases Nat.mod_two_eq_zero_or_one j with p | p
        · refine ⟨j/2-1, if s = 0 then n-1 else s-1, by omega, by split <;> omega, .inr ?_⟩
          rw [show 1 + 2*(j/2-1) + 1 = j by omega]
          split
          · next z => rw [show n - 1 + 1 = n by omega, W_period, z]
          · rw [show s - 1 + 1 = s by omega]
        · exact ⟨j/2, s, by omega, h3, .inl (by rw [show 1 + 2*(j/2) = j by omega])⟩
      have : ∀ c : Bool, (if c then s' < n-1 else s' = n-1) → W n j s ∈ seg n c (1+2*i) :=
        fun c hc => mem_seg.mpr ⟨s', hc, hx⟩
      have ex : ∃ c : Bool, (if c then s' < n-1 else s' = n-1) := by
        by_cases g : s' < n-1
        · exact ⟨true, by simpa using g⟩
        · exact ⟨false, by simp; omega⟩
      obtain ⟨c, hc⟩ := ex
      have hm := this c hc
      by_cases g : c = (true ^^ decide (i % 2 = 1))
      · left; exact (mem_path _ _ _).mpr ⟨i, hi, g ▸ hm⟩
      · right; refine (mem_path _ _ _).mpr ⟨i, hi, ?_⟩
        have : c = (false ^^ decide (i % 2 = 1)) := by
          revert g; cases c <;> cases decide (i % 2 = 1) <;> simp
        exact this ▸ hm
  have nW : ∀ j s, 1 ≤ j → j < n → s < n → W n j s ≠ e ∧ W n j s ≠ f := by
    intro j s h1 h2 h3
    constructor
    · intro z
      have := congrFun z ⟨if s = 0 then 0 else n - s, by split <;> omega⟩
      simp only [W, e, decide_eq_false_iff_not] at this
      rw [md (by split <;> omega) h3.le] at this
      split at this <;> split at this <;> omega
    · intro z
      have := congrFun z ⟨n-1-s, by omega⟩
      simp only [W, f, decide_eq_true_eq] at this
      rw [md (by omega) h3.le] at this
      split at this <;> omega
  have eP : e ∉ P ∧ f ∉ P ∧ e ∉ Q ∧ f ∉ Q := by
    refine ⟨fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_⟩
    · obtain ⟨j, s, a, b, c, d⟩ := (cov e).mp (.inl z); exact (nW j s a b c).1 d.symm
    · obtain ⟨j, s, a, b, c, d⟩ := (cov f).mp (.inl z); exact (nW j s a b c).2 d.symm
    · obtain ⟨j, s, a, b, c, d⟩ := (cov e).mp (.inr z); exact (nW j s a b c).1 d.symm
    · obtain ⟨j, s, a, b, c, d⟩ := (cov f).mp (.inr z); exact (nW j s a b c).2 d.symm
  have ef : e ≠ f := fun z => by simpa [e, f] using congrFun z ⟨0, by omega⟩
  have top : ∀ s, s ≤ n → Adj (W n (2*m) s) f := by
    intro s hs
    have := adj_far (n := n) (j := 2*m) (by omega) hs
    rwa [← hn, W_full] at this
  have Qne : Q ≠ [] := by
    obtain ⟨r, rfl⟩ : ∃ r, m = r+1 := ⟨m-1, by omega⟩
    simp [hQ, path, seg, blk]
  have Qlast : Q.getLast Qne = W n (2*m) t := by
    rw [← B2, List.getLast_cons Qne]
  have Qhead : Adj e (Q.head Qne) := by
    obtain ⟨a, l, hl⟩ := List.exists_cons_of_ne_nil Qne
    simp only [hl] at B1 ⊢
    exact (List.isChain_cons_cons.mp B1).1
  refine ham_of_chain ((e :: P) ++ f :: Q.reverse) ?_ ?_ ?_ (fun _ _ => Adj.symm) ?_ ?_
  · have := List.length_pos_of_ne_nil Qne
    simp; omega
  · rw [List.nodup_append]
    refine ⟨List.nodup_cons.mpr ⟨eP.1, nodup_path hn2 _ _ _ le_rfl (by omega)⟩,
      List.nodup_cons.mpr ⟨by simpa using eP.2.2.2,
        List.nodup_reverse.mpr (nodup_path hn2 _ _ _ le_rfl (by omega))⟩, ?_⟩
    rintro a ha b hb rfl
    simp only [List.mem_cons, List.mem_reverse] at ha hb
    rcases ha with rfl | ha <;> rcases hb with hb | hb
    · exact ef hb
    · exact eP.2.2.1 hb
    · subst hb; exact eP.2.1 ha
    · obtain ⟨i, hi, ha⟩ := (mem_path _ _ _).mp ha
      obtain ⟨i', hi', hb⟩ := (mem_path _ _ _).mp hb
      obtain ⟨a1, a2⟩ := seg_disjoint hn2 (by omega) (by omega) (by omega) (by omega) (by omega) ha hb
      have : i = i' := by omega
      subst this
      simp at a2
  · intro x
    simp only [List.mem_append, List.mem_cons, List.mem_reverse]
    constructor
    · intro hx
      rcases interval_of_tope x (by omega) hx with h | h | h
      · exact .inl (.inl h)
      · exact .inr (.inl h)
      · rcases (cov x).mpr h with h | h
        · exact .inl (.inr h)
        · exact .inr (.inr h)
    · intro hx
      have : x = e ∨ x = f ∨ (x ∈ P ∨ x ∈ Q) := by tauto
      rcases this with h | h | h
      · rw [h, show e = W n 0 0 from (W_zero 0).symm]; exact tope_W (by omega)
      · rw [h, show f = W n n 0 from (W_full 0).symm]; exact tope_W (by omega)
      · obtain ⟨j, s, _, _, hs, rfl⟩ := (cov x).mp h; exact tope_W hs
  · rw [List.isChain_append]
    refine ⟨A1, ?_, ?_⟩
    · obtain ⟨a, l, hl⟩ : ∃ a l, Q.reverse = a :: l :=
        List.exists_cons_of_ne_nil (by simpa using Qne)
      have ha : a = W n (2*m) t := by
        rw [← Qlast, List.getLast_eq_head_reverse]; simp [hl]
      rw [hl, List.isChain_cons_cons, ← hl]
      refine ⟨ha ▸ (top t ht).symm, List.isChain_reverse.mpr ?_⟩
      exact (List.IsChain.tail B1).imp fun _ _ h => h.symm
    · intro a ha b hb
      rw [List.getLast?_eq_getLast_of_ne_nil (by simp), A2] at ha
      simp only [Option.mem_def, Option.some.injEq, List.head?_cons] at ha hb
      subst ha hb
      exact top s hs
  · intro a ha b hb
    simp only [Option.mem_def, List.cons_append, List.head?_cons, Option.some.injEq] at hb
    subst hb
    have : ((e :: P) ++ f :: Q.reverse).getLast? = some (Q.head Qne) := by
      rw [List.getLast?_append, List.getLast?_cons, List.getLast?_reverse, List.head?_eq_some_head Qne]
      simp
    rw [this] at ha
    simp only [Option.mem_def, Option.some.injEq] at ha
    subst ha
    exact Qhead.symm

end Alternating

import Tour.Even
import Tour.ListCycle
import Tour.Parity
import Tour.Cube
import Tour.Intervals

/-! The circuits in the language of functions, and the classification for sign words. -/
namespace Rows
set_option autoImplicit false
open Alternating (Ham Tope Adj Changes Sign)

/-- One cycle through a finite set with at least three words is a Hamilton circuit. -/
theorem ham_of_conn {S : W → Prop} {f g : W → W} (h : Mv S f g) (fin : {x | S x}.Finite)
    (c : Conn S f) {x y z : W} (sx : S x) (sy : S y) (sz : S z) (xy : x ≠ y) (xz : x ≠ z)
    (yz : y ≠ z) : Ham S Nb := by
  classical
  have ex := h.period fin sx
  set L := Nat.find ex with hL
  obtain ⟨L1, Lx⟩ := Nat.find_spec ex
  have mod : ∀ i, f^[i % L] x = f^[i] x := by
    intro i
    have : ∀ q, f^[L * q] x = x := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih => rw [Nat.mul_succ, Function.iterate_add_apply, Lx, ih]
    conv_rhs => rw [← Nat.mod_add_div i L, Function.iterate_add_apply, this]
  have reach : ∀ w, S w → ∃ i, i < L ∧ f^[i] x = w := by
    intro w sw
    have e := c (fun w => ∃ i, f^[i] x = w) (by
      intro w s
      apply propext
      constructor
      · rintro ⟨i, hi⟩
        refine ⟨i + (L-1), ?_⟩
        have a : f^[i + L] x = f w := by
          rw [Function.iterate_add_apply, Lx, hi]
        rw [show i + L = (i + (L-1)) + 1 by omega, Function.iterate_succ_apply'] at a
        exact h.inj (h.iter sx _) s a
      · rintro ⟨i, hi⟩
        exact ⟨i+1, by rw [Function.iterate_succ_apply', hi]⟩) sx sw
    obtain ⟨i, hi⟩ := e.mp ⟨0, rfl⟩
    exact ⟨i % L, Nat.mod_lt _ (by omega), by rw [mod, hi]⟩
  have inj : ∀ i j, i < j → j < L → f^[i] x ≠ f^[j] x := by
    intro i j ij jL e
    have : f^[j-i] x = x := by
      have a := h.back sx i
      have b := h.back (h.iter sx (j-i)) i
      rw [← Function.iterate_add_apply f, show i + (j-i) = j by omega, ← e, a] at b
      exact b.symm
    exact Nat.find_min ex (m := j-i) (by omega) ⟨by omega, this⟩
  have L3 : 3 ≤ L := by
    obtain ⟨i, hi, rfl⟩ := reach y sy
    obtain ⟨j, hj, rfl⟩ := reach z sz
    have i0 : i ≠ 0 := by rintro rfl; exact xy rfl
    have j0 : j ≠ 0 := by rintro rfl; exact xz rfl
    have ij : i ≠ j := by rintro rfl; exact yz rfl
    omega
  refine Alternating.ham_of_list ((List.range L).map fun i => f^[i] x) (by simpa using L3) ?_ ?_
    (fun _ _ => Nb.symm) ?_ ?_
  · refine List.Nodup.map_on ?_ List.nodup_range
    intro i hi j hj e
    simp only [List.mem_range] at hi hj
    rcases Nat.lt_trichotomy i j with q | q | q
    · exact absurd e (inj i j q hj)
    · exact q
    · exact absurd e.symm (inj j i q hi)
  · intro w
    simp only [List.mem_map, List.mem_range]
    constructor
    · intro s; exact reach w s
    · rintro ⟨i, _, rfl⟩; exact h.iter sx i
  · intro i hi
    simp only [List.getElem_map, List.getElem_range, Function.iterate_succ_apply']
    exact h.nb (h.iter sx i)
  · simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range,
      Function.iterate_zero, id]
    have := h.nb (h.iter sx (L-1))
    rwa [← Function.iterate_succ_apply' f, show (L-1).succ = L by omega, Lx] at this

theorem chg_ofFn : ∀ {n : ℕ} (x : Sign (n+1)), chg (List.ofFn x) = Changes x
  | 0, x => by rw [Alternating.changes_eq]; simp [chg]
  | n+1, x => by
    obtain ⟨b, y, rfl⟩ : ∃ b y, x = (Fin.cons b y : Sign (n+2)) :=
      ⟨x 0, Fin.tail x, (Fin.cons_self_tail x).symm⟩
    rw [Alternating.changes_cons, ← chg_ofFn y, List.ofFn_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [List.ofFn_succ (f := y)]
    cases b <;> cases y 0 <;> simp [chg]

def fn (n : ℕ) (l : W) : Sign n := fun i => l.getD i.val false

theorem ofFn_fn {n : ℕ} {l : W} (h : l.length = n) : List.ofFn (fn n l) = l := by
  subst h
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [fn, List.getElem?_eq_getElem h2]
theorem fn_ofFn {n : ℕ} (x : Sign n) : fn n (List.ofFn x) = x := by
  funext i; simp [fn]

theorem nb_getD {l m : W} (h : Nb l m) :
    ∃ j, j < l.length ∧ ∀ i, m.getD i false = if i = j then !(l.getD i false) else l.getD i false := by
  induction h with
  | head a l =>
    refine ⟨0, by simp, fun i => ?_⟩
    cases i <;> simp
  | tail a _ ih =>
    obtain ⟨j, hj, e⟩ := ih
    refine ⟨j+1, by simpa using hj, fun i => ?_⟩
    cases i with
    | zero => simp
    | succ i => simpa using e i

theorem ham_fn {n k : ℕ} (hn : 1 ≤ n) (h : Ham (T n k) Nb) : Ham (@Tope n k) Adj := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
  refine Alternating.transfer (fn (m+1)) (fun x => List.ofFn x) (fun l s => ?_) (fun x s => ?_)
    (fun l s => ofFn_fn s.1) (fun x _ => fn_ofFn x) (fun l l' s _ a => ?_) h
  · show Changes _ ≤ k
    rw [← chg_ofFn, ofFn_fn s.1]; exact s.2
  · refine ⟨by simp, ?_⟩
    show chg (List.ofFn x) ≤ k
    rw [chg_ofFn]; exact s
  · obtain ⟨j, hj, e⟩ := nb_getD a
    refine ⟨⟨j, by rw [← s.1]; exact hj⟩, fun i => ?_⟩
    simp only [fn, e, Fin.ext_iff]

theorem ham_words' {n k : ℕ} (hn : 3 ≤ n) (hk : 1 ≤ k) {f g : W → W} (h : Mv (T n k) f g)
    (c : Conn (T n k) f) : Ham (@Tope n k) Adj := by
  refine ham_fn (by omega) (ham_of_conn h (finite_T n k) c (x := B true n 0) (y := B false n 0)
    (z := B true (n-1) 1) ⟨by simp [B_len], by rw [chg_const]; omega⟩
    ⟨by simp [B_len], by rw [chg_const]; omega⟩ ?_ ?_ ?_ ?_)
  · obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
    exact ⟨by simp [B_len], by rw [show m+2-1 = m+1 by omega, chg_B]; exact hk⟩
  all_goals obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  · intro e; simp [B, List.replicate_succ] at e
  · intro e
    have := congrArg chg e
    rw [show m+2-1 = m+1 by omega, chg_B, chg_const] at this; omega
  · intro e
    have := congrArg chg e
    rw [show m+2-1 = m+1 by omega, chg_B, chg_const] at this; omega

/-- Circuits for every length and bound allowed by the parity condition. -/
theorem circuits (n k : ℕ) (h1 : 1 ≤ k) (h : k < n) (o : n % 2 = 1 ∨ k % 2 = 1) :
    Ham (@Tope n k) Adj := by
  by_cases top : k = n - 1
  · subst top; exact Alternating.ham_cube n (by omega)
  by_cases k1 : k = 1
  · subst k1; exact ham_words' (by omega) le_rfl (mv1 (by omega)) (conn1 (by omega))
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · -- even length
    obtain ⟨m, rfl⟩ : ∃ m, n = 2*m+5+1 := ⟨(n-6)/2, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j, k = j+1 := ⟨k-1, by omega⟩
    obtain ⟨f, g, _, _, _, _, L, _⟩ := levels m
    have pair := L.pair j (by omega) (by omega) (by omega)
    have one : ∀ i, 2 ≤ i → i ≤ 2*m+5 → ∀ v, St (T (2*m+5) i) (f i) v → f i (fl v) ≠ v := by
      intro i h2 h3 v s e
      have t : T (2*m+5) i (fl v) := by rw [← s.2]; exact (L.mv i h2 h3).fS s.1
      have a := L.start_not_lo h2 h3 s
      have b := L.start_not_lo h2 h3 (x := fl v) ⟨t, by rw [e, fl_fl]⟩
      rw [lo_fl (by rw [s.1.1]; omega)] at b; exact b a
    have M : Meets (T (2*m+5) j) (f j) (St (T (2*m+5) j) (f j)) := by
      by_cases j2 : j = 2
      · subst j2
        intro p k low x s
        refine L.meets p k ?_ s
        intro r _ hr
        have q := (L.two.ends r).mpr hr
        have := k q.1
        rw [q.2, fl_fl] at this
        rw [this]; exact low _ q.1 q
      · obtain ⟨l, hl⟩ := L.ex j (by omega) (by omega) true
        exact (L.conn j (by omega) (by omega) (by omega)).meets hl.1 hl
    obtain ⟨F, G, mF, cF⟩ := sew (by omega) (L.mv (j+1) (by omega) (by omega))
      (L.mv j (by omega) (by omega)) (fun v => (pair v).symm)
      (fun v s => ⟨one _ (by omega) (by omega) v s,
        one _ (by omega) (by omega) v ((pair v).mpr s)⟩)
      (L.conn (j+1) (by omega) (by omega) (by omega)) M
    exact ham_words' (by omega) h1 mF cF
  · by_cases k2 : k = 2
    · subst k2; exact Alternating.ham_three n (by omega) e
    obtain ⟨m, rfl⟩ : ∃ m, n = 2*m+5 := ⟨(n-5)/2, by omega⟩
    obtain ⟨f, g, _, _, _, _, L, _⟩ := levels m
    exact ham_words' (by omega) h1 (L.mv k (by omega) (by omega))
      (L.conn k (by omega) (by omega) (by omega))

theorem words_iff (n k : ℕ) (h1 : 1 ≤ k) (h : k < n) :
    Ham (@Tope n k) Adj ↔ (n % 2 = 1 ∨ k % 2 = 1) :=
  ⟨fun c => (Alternating.total_zero_iff n k h (by omega)).mp (Alternating.balanced_of_ham c),
    circuits n k h1 h⟩
end Rows

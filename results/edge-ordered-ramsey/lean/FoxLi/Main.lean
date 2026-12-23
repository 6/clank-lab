import FoxLi.Core
import Mathlib.Combinatorics.SimpleGraph.Basic

/-! Fox and Li's Conjecture 8.2 (2019): edge-ordered Ramsey numbers of degenerate graphs. -/

namespace FoxLi
open Finset Classical

/-- `H` is `d`-degenerate: every nonempty set of vertices contains a vertex with at most `d`
neighbours in the set. -/
def Degenerate {n : ℕ} (H : SimpleGraph (Fin n)) (d : ℕ) : Prop :=
  ∀ S : Finset (Fin n), S.Nonempty → ∃ v ∈ S, #{w ∈ S | H.Adj v w} ≤ d

/-- The complete graph on `Fin N` with the edge order `rk` contains, in every colouring of its edges
with two colours, a copy of `H` in one colour in which the edge order `ρ` is preserved. -/
def Arrows {n N : ℕ} (rk : Sym2 (Fin N) → ℕ) (H : SimpleGraph (Fin n)) (ρ : Sym2 (Fin n) → ℕ) : Prop :=
  ∀ col : Sym2 (Fin N) → Bool, ∃ (c : Bool) (f : Fin n → Fin N), Function.Injective f ∧
    (∀ v w, H.Adj v w → col s(f v, f w) = c) ∧
    ∀ v w v' w', H.Adj v w → H.Adj v' w' → ρ s(v, w) < ρ s(v', w') →
      rk s(f v, f w) < rk s(f v', f w')

lemma exists_order {n d : ℕ} {H : SimpleGraph (Fin n)} (hH : Degenerate H d) (S : Finset (Fin n)) :
    ∃ g : Fin n → ℕ, (∀ v ∈ S, g v < S.card) ∧ Set.InjOn g S ∧
      ∀ v ∈ S, #{w ∈ S | H.Adj v w ∧ g w < g v} ≤ d := by
  induction hk : S.card generalizing S with
  | zero => rw [card_eq_zero] at hk; subst hk; exact ⟨fun _ => 0, by simp, by simp, by simp⟩
  | succ k ih =>
    obtain ⟨v, hv, hd⟩ := hH S (card_pos.mp (by omega))
    have ck : (S.erase v).card = k := by rw [card_erase_of_mem hv]; omega
    obtain ⟨g, g1, g2, g3⟩ := ih (S.erase v) ck
    have lt : ∀ w ∈ S, w ≠ v → g w < k := fun w hw hne => g1 w (mem_erase.mpr ⟨hne, hw⟩)
    refine ⟨Function.update g v k, fun w hw => ?_, fun w hw w' hw' h => ?_, fun w hw => ?_⟩
    · by_cases e : w = v
      · subst e; simp
      · rw [Function.update_of_ne e]; have := lt w hw e; omega
    · by_cases e : w = v <;> by_cases e' : w' = v
      · rw [e, e']
      · subst e; rw [Function.update_self, Function.update_of_ne e'] at h
        have := lt w' hw' e'; omega
      · subst e'; rw [Function.update_self, Function.update_of_ne e] at h
        have := lt w hw e; omega
      · rw [Function.update_of_ne e, Function.update_of_ne e'] at h
        exact g2 (mem_erase.mpr ⟨e, hw⟩) (mem_erase.mpr ⟨e', hw'⟩) h
    · by_cases e : w = v
      · subst e
        exact (card_le_card fun x hx => mem_filter.mpr
          ⟨(mem_filter.mp hx).1, (mem_filter.mp hx).2.1⟩).trans hd
      · refine (card_le_card fun x hx => ?_).trans (g3 w (mem_erase.mpr ⟨e, hw⟩))
        obtain ⟨h1, h2, h3⟩ := mem_filter.mp hx
        have hl := lt w hw e
        rw [Function.update_of_ne e] at h3
        have xv : x ≠ v := fun h => by
          rw [h, Function.update_self] at h3; omega
        rw [Function.update_of_ne xv] at h3
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨xv, h1⟩, h2, h3⟩

/-- The core result transferred to graphs on fewer vertices and of smaller degeneracy. -/
theorem Cx.graphs (X : Cx) {n d : ℕ} (hn0 : 0 < n) (hn : n ≤ X.n) (hd : d ≤ X.d) :
    ∃ rk : Sym2 (Fin X.NN) → ℕ, Function.Injective rk ∧
      ∀ col : Sym2 (Fin X.NN) → Bool, ∃ c : Bool, ∀ H : SimpleGraph (Fin n), Degenerate H d →
        ∀ ρ : Sym2 (Fin n) → ℕ, ∃ f : Fin n → Fin X.NN, Function.Injective f ∧
          (∀ v w, H.Adj v w → col s(f v, f w) = c) ∧
          ∀ v w v' w', H.Adj v w → H.Adj v' w' → ρ s(v, w) < ρ s(v', w') →
            rk s(f v, f w) < rk s(f v', f w') := by
  obtain ⟨rk, r1, r2⟩ := X.core
  refine ⟨rk, r1, fun col => ?_⟩
  obtain ⟨c, hc⟩ := r2 col
  refine ⟨c, fun H hH ρ => ?_⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, hn0⟩⟩
  obtain ⟨g, g1, g2, g3⟩ := exists_order hH univ
  have gb : ∀ v, g v < X.n := fun v => by
    have := g1 v (mem_univ v); rw [card_univ, Fintype.card_fin] at this; omega
  let G : Fin n → Fin X.n := fun v => ⟨g v, gb v⟩
  have Gi : Function.Injective G := fun v w h =>
    g2 (by simp) (by simp) (congrArg Fin.val h)
  let E : Fin X.n → Fin X.n → Prop := fun z y => ∃ v w, G v = z ∧ G w = y ∧ H.Adj v w ∧ g v < g w
  let I := Function.invFun G
  have IG : ∀ v, I (G v) = v := Function.leftInverse_invFun Gi
  obtain ⟨φ, φ1, φ2, φ3⟩ := hc E (fun z y => ρ s(I z, I y))
    (fun z y => by rintro ⟨v, w, rfl, rfl, -, h⟩; exact h)
    (fun y => by
      by_cases hy : ∃ w, G w = y
      · obtain ⟨w, rfl⟩ := hy
        have sub : {z | E z (G w)} ⊆ ((univ.filter fun v => H.Adj w v ∧ g v < g w).image G : Finset _) := by
          rintro z ⟨v, w', rfl, h1, h2, h3⟩
          have := Gi h1; subst this
          exact mem_coe.mpr (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, h2.symm, h3⟩))
        refine (Set.ncard_le_ncard sub (Finset.finite_toSet _)).trans ?_
        rw [Set.ncard_coe_finset]
        exact card_image_le.trans ((g3 w (mem_univ w)).trans hd)
      · have : {z | E z y} = ∅ := by
          ext z; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨v, w, -, h, -⟩; exact hy ⟨w, h⟩
        rw [this]; simp)
  -- every edge, oriented along the order
  have ori : ∀ v w, H.Adj v w → ∃ a b, s(a, b) = s(v, w) ∧ E (G a) (G b) ∧
      s(φ (G a), φ (G b)) = s(φ (G v), φ (G w)) := by
    intro v w h
    have ne : g v ≠ g w := fun e => h.ne (g2 (by simp) (by simp) e)
    rcases lt_or_gt_of_ne ne with l | l
    · exact ⟨v, w, rfl, ⟨v, w, rfl, rfl, h, l⟩, rfl⟩
    · exact ⟨w, v, Sym2.eq_swap, ⟨w, v, rfl, rfl, h.symm, l⟩, Sym2.eq_swap⟩
  refine ⟨fun v => φ (G v), φ1.comp Gi, fun v w h => ?_, fun v w v' w' h h' hl => ?_⟩
  · obtain ⟨a, b, -, h2, h3⟩ := ori v w h
    rw [← h3]; exact φ2 _ _ h2
  · obtain ⟨a, b, q1, q2, q3⟩ := ori v w h
    obtain ⟨a', b', q1', q2', q3'⟩ := ori v' w' h'
    rw [← q3, ← q3']
    refine φ3 _ _ _ _ q2 q2' ?_
    simp only [IG]; rw [q1, q1']; exact hl

/-- Parameters for given `n ≥ 2` and `d < n`. -/
lemma exists_cx {n d : ℕ} (hn : 2 ≤ n) (hd : d < n) :
    ∃ X : Cx, X.d = d + 2 * 10 ^ 7 ∧ X.n = n ^ 30000 := by
  have D8 : 10 ^ 8 ≤ 8 * (d + 2 * 10 ^ 7 + 1) := by omega
  obtain ⟨h, b, dep⟩ := exists_dep D8
  have key : 8 * (d + 2 * 10 ^ 7 + 1) ≤ n ^ 30 := by
    have h1 : (2:ℕ) ^ 29 ≤ n ^ 29 := Nat.pow_le_pow_left hn 29
    calc 8 * (d + 2 * 10 ^ 7 + 1) ≤ 2 ^ 29 * n := by norm_num; linarith
      _ ≤ n ^ 29 * n := Nat.mul_le_mul_right _ h1
      _ = n ^ 30 := by ring
  have big : (8 * (d + 2 * 10 ^ 7 + 1)) ^ 1000 ≤ n ^ 30000 :=
    (Nat.pow_le_pow_left key 1000).trans (pow_mul n 30 1000).ge
  exact ⟨⟨d + 2 * 10 ^ 7, n ^ 30000, h, b, _, rfl, dep, big, D8⟩, rfl, rfl⟩

/-- **Main theorem, with one host for all graphs.** For some constant `C` and all `d, n ≥ 1` there is
an edge-ordered complete graph on at most `n ^ (C d)` vertices such that, for every colouring of its
edges with two colours, there is one colour in which it contains every `d`-degenerate graph on `n`
vertices with every order of the edges. -/
theorem universal_host : ∃ C : ℕ, ∀ d n : ℕ, 1 ≤ d → 1 ≤ n → ∃ N ≤ n ^ (C * d),
    ∃ rk : Sym2 (Fin N) → ℕ, Function.Injective rk ∧
      ∀ col : Sym2 (Fin N) → Bool, ∃ c : Bool, ∀ H : SimpleGraph (Fin n), Degenerate H d →
        ∀ ρ : Sym2 (Fin n) → ℕ, ∃ f : Fin n → Fin N, Function.Injective f ∧
          (∀ v w, H.Adj v w → col s(f v, f w) = c) ∧
          ∀ v w v' w', H.Adj v w → H.Adj v' w' → ρ s(v, w) < ρ s(v', w') →
            rk s(f v, f w) < rk s(f v', f w') := by
  refine ⟨30000 * (71500000 * (2 * 10 ^ 7 + 2)), fun d n hd hn => ?_⟩
  rcases Nat.lt_or_ge n 2 with h1 | h2
  · -- one vertex
    have : n = 1 := by omega
    subst this
    have none : ∀ (H : SimpleGraph (Fin 1)) (v w : Fin 1), ¬ H.Adj v w := fun H v w h =>
      h.ne (Subsingleton.elim v w)
    obtain ⟨rk, hrk, -⟩ := exists_rank (E := Sym2 (Fin 1)) (fun _ => (0:ℕ))
    refine ⟨1, by simp, rk, hrk, fun col => ⟨true, fun H _ ρ => ⟨id, fun _ _ h => h, ?_, ?_⟩⟩⟩
    · exact fun v w h => absurd h (none H v w)
    · exact fun v w _ _ h => absurd h (none H v w)
  · obtain ⟨X, Xd, Xn⟩ := exists_cx (d := min d (n - 1)) h2 (by omega)
    obtain ⟨rk, r1, r2⟩ := X.graphs (n := n) (d := min d (n - 1)) (by omega)
      (by rw [Xn]; exact Nat.le_self_pow (by norm_num) n) (by rw [Xd]; exact Nat.le_add_right _ _)
    refine ⟨X.NN, ?_, rk, r1, fun col => ?_⟩
    · unfold Cx.NN
      rw [Xn, Xd, ← pow_mul]
      refine Nat.pow_le_pow_right (by omega) ?_
      have : min d (n - 1) ≤ d := min_le_left _ _
      omega
    · obtain ⟨c, hc⟩ := r2 col
      refine ⟨c, fun H hH ρ => hc H (fun S hS => ?_) ρ⟩
      obtain ⟨v, hv, h⟩ := hH S hS
      refine ⟨v, hv, le_min h ?_⟩
      have : (S.filter fun w => H.Adj v w) ⊆ univ.erase v := fun w hw =>
        mem_erase.mpr ⟨(mem_filter.mp hw).2.ne', mem_univ _⟩
      have := card_le_card this
      rwa [card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at this

/-- For large `d` the padding is not needed and the exponent is smaller. -/
theorem universal_host_large {d n : ℕ} (hdn : d < n) (hd : 10 ^ 8 ≤ 8 * (d + 1)) :
    ∃ N ≤ n ^ (85800000000 * (d + 1)),
      ∃ rk : Sym2 (Fin N) → ℕ, Function.Injective rk ∧
        ∀ col : Sym2 (Fin N) → Bool, ∃ c : Bool, ∀ H : SimpleGraph (Fin n), Degenerate H d →
          ∀ ρ : Sym2 (Fin n) → ℕ, ∃ f : Fin n → Fin N, Function.Injective f ∧
            (∀ v w, H.Adj v w → col s(f v, f w) = c) ∧
            ∀ v w v' w', H.Adj v w → H.Adj v' w' → ρ s(v, w) < ρ s(v', w') →
              rk s(f v, f w) < rk s(f v', f w') := by
  obtain ⟨h, b, dep⟩ := exists_dep hd
  have big : (8 * (d + 1)) ^ 1000 ≤ n ^ 1200 := by
    have h1 : 8 ^ 5 ≤ n := by norm_num; omega
    have h2 : 8 * (d + 1) ≤ 8 * n := by omega
    have h3 : (8 * n) ^ 5 ≤ n ^ 6 := by
      calc (8 * n) ^ 5 = 8 ^ 5 * n ^ 5 := mul_pow 8 n 5
        _ ≤ n * n ^ 5 := Nat.mul_le_mul_right _ h1
        _ = n ^ 6 := by ring
    calc (8 * (d + 1)) ^ 1000 ≤ (8 * n) ^ (5 * 200) := Nat.pow_le_pow_left h2 1000
      _ = ((8 * n) ^ 5) ^ 200 := pow_mul (8 * n) 5 200
      _ ≤ (n ^ 6) ^ 200 := Nat.pow_le_pow_left h3 200
      _ = n ^ (6 * 200) := (pow_mul n 6 200).symm
  obtain ⟨X, Xd, Xn⟩ : ∃ X : Cx, X.d = d ∧ X.n = n ^ 1200 :=
    ⟨⟨d, n ^ 1200, h, b, _, rfl, dep, big, hd⟩, rfl, rfl⟩
  obtain ⟨rk, r1, r2⟩ := X.graphs (n := n) (d := d) (by omega)
    (by rw [Xn]; exact Nat.le_self_pow (by norm_num) n) Xd.ge
  refine ⟨X.NN, ?_, rk, r1, r2⟩
  unfold Cx.NN
  rw [Xn, Xd, ← pow_mul, ← mul_assoc, show 1200 * 71500000 = 85800000000 by norm_num]

/-- **Fox and Li, Conjecture 8.2.** The edge-ordered Ramsey number of a `d`-degenerate edge-ordered
graph on `n` vertices is at most `n ^ (C d)`. -/
theorem fox_li : ∃ C : ℕ, ∀ d n : ℕ, 1 ≤ d → 1 ≤ n → ∀ H : SimpleGraph (Fin n), Degenerate H d →
    ∀ ρ : Sym2 (Fin n) → ℕ, ∃ N ≤ n ^ (C * d), ∃ rk : Sym2 (Fin N) → ℕ, Function.Injective rk ∧
      Arrows rk H ρ := by
  obtain ⟨C, hC⟩ := universal_host
  refine ⟨C, fun d n hd hn H hH ρ => ?_⟩
  obtain ⟨N, hN, rk, r1, r2⟩ := hC d n hd hn
  refine ⟨N, hN, rk, r1, fun col => ?_⟩
  obtain ⟨c, hc⟩ := r2 col
  obtain ⟨f, hf⟩ := hc H hH ρ
  exact ⟨c, f, hf⟩

end FoxLi

/-- info: 'FoxLi.universal_host' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FoxLi.universal_host

/-- info: 'FoxLi.fox_li' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms FoxLi.fox_li

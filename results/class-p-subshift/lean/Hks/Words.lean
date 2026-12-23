import Hks.Prolong
import Hks.Subshift

/-! Right-infinite words fixed by `s ∘ s` and by `h`, and their factors. -/

namespace HKS.Proof
open HKS

/-- The first `n` letters of a right-infinite word. -/
def pre {α : Type} (u : ℕ → α) (n : ℕ) : List α := (List.range n).map u

/-- `f(u) = u`. -/
def Fixes {α : Type} (f : α → List α) (u : ℕ → α) : Prop :=
  ∀ n, (pre u n).flatMap f = pre u ((pre u n).flatMap f).length

section
variable {α : Type} {f : α → List α} {a : α} {t : List α}

theorem it_split_g (b m : ℕ) (l : α) : it f (b + m) l = (it f b l).flatMap (it f m) := by
  induction m generalizing l with
  | zero => simp [it]
  | succ m ih =>
    rw [← Nat.add_assoc, iterSucc, ih, List.flatMap_assoc]
    congr 1; funext l; rw [iterSucc]

theorem it_ne_g (ne : ∀ l, f l ≠ []) (m : ℕ) (l : α) : it f m l ≠ [] := by
  induction m with
  | zero => simp [it]
  | succ m ih =>
    rw [iterSucc]
    intro h0
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ ih
    exact ne b (List.flatMap_eq_nil_iff.1 h0 b hb)

theorem prefix_pre (u : ℕ → α) {w : List α} {n : ℕ} (H : w <+: pre u n) :
    w = pre u w.length := by
  have hl := H.length_le
  rw [List.prefix_iff_eq_take] at H
  conv_lhs => rw [H]
  simp only [pre, ← List.map_take, List.take_range]
  simp only [pre, List.length_map, List.length_range] at hl
  rw [min_eq_left hl]

/-- A rule with `f(a) = a t`, `t` nonempty, fixes a word whose prefixes include all `f^n(a)`. -/
theorem ray (ne : ∀ l, f l ≠ []) (ha : f a = a :: t) (ht : t ≠ []) :
    ∃ u : ℕ → α, Fixes f u ∧ (∀ n, it f n a = pre u (it f n a).length) ∧
      ∀ n, n < (it f n a).length := by
  have step : ∀ n, it f (n + 1) a = it f n a ++ t.flatMap (it f n) := by
    intro n
    change (f a).flatMap (it f n) = _
    rw [ha]; rfl
  have len : ∀ n, n < (it f n a).length := by
    intro n
    induction n with
    | zero => simp [it]
    | succ n ih =>
      rw [step, List.length_append]
      have : t.flatMap (it f n) ≠ [] := by
        obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ ht
        intro h0
        exact it_ne_g ne n b (List.flatMap_eq_nil_iff.1 h0 b hb)
      have := List.length_pos_iff.2 this
      omega
  have mono : ∀ m n, m ≤ n → it f m a <+: it f n a := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => exact List.prefix_rfl
    | succ n _ ih => exact ih.trans ⟨_, (step n).symm⟩
  let u : ℕ → α := fun k => (it f k a)[k]'(len k)
  have val : ∀ n k (hk : k < (it f n a).length), (it f n a)[k] = u k := by
    intro n k hk
    rcases le_total n k with h | h
    · exact (mono n k h).getElem hk
    · exact ((mono k n h).getElem (len k)).symm
  have pw : ∀ n, it f n a = pre u (it f n a).length := by
    intro n
    apply List.ext_getElem (by simp [pre])
    intro k h1 h2
    rw [val n k h1]; simp [pre]
  refine ⟨u, fun n => ?_, pw, len⟩
  have h1 : pre u n <+: it f n a := by
    rw [pw n]
    simp only [pre]
    have : List.range n <+: List.range (it f n a).length := by
      rw [List.prefix_iff_eq_take, List.take_range, List.length_range, min_eq_left (len n).le]
    exact this.map u
  have h2 : (pre u n).flatMap f <+: it f (n + 1) a := by
    rw [iterSucc]
    obtain ⟨r, hr⟩ := h1
    exact ⟨r.flatMap f, by rw [← hr]; simp⟩
  rw [pw (n + 1)] at h2
  exact prefix_pre u h2
end

set_option maxRecDepth 20000 in
/-- `s ∘ s` fixes a word starting with `0` whose factors are the legal words of `s`. -/
theorem s_ray : ∃ u : ℕ → X, u 0 = .z ∧ Fixes (it s 2) u ∧
    ∀ w, legal s w ↔ ∃ n, w <:+: pre u n := by
  have ne : ∀ l, it s 2 l ≠ [] := by intro l; cases l <;> decide
  obtain ⟨t, ht, ht'⟩ : ∃ t, it s 2 .z = .z :: t ∧ t ≠ [] :=
    ⟨(it s 2 .z).tail, by decide, by decide⟩
  obtain ⟨u, h1, h2, h3⟩ := ray ne ht ht'
  refine ⟨u, ?_, h1, fun w => ⟨fun hw => ?_, ?_⟩⟩
  · have := h2 0
    change [X.z] = [u 0] at this
    exact (List.cons.inj this).1.symm
  · obtain ⟨n, l, r, q, e⟩ := (s2_language w).2 hw
    obtain ⟨N, -, H⟩ := claim_square.1
    obtain ⟨b, c, hbc⟩ := List.append_of_mem (H .z l)
    refine ⟨(it (it s 2) (N + n) .z).length, ?_⟩
    rw [← h2, it_split_g, hbc]
    refine ⟨b.flatMap (it (it s 2) n) ++ r, q ++ c.flatMap (it (it s 2) n), ?_⟩
    simp [e]
  · rintro ⟨n, r, q, e⟩
    have : pre u n <+: it (it s 2) n .z := by
      rw [h2 n]
      have : List.range n <+: List.range (it (it s 2) n .z).length := by
        rw [List.prefix_iff_eq_take, List.take_range, List.length_range, min_eq_left (h3 n).le]
      exact this.map u
    obtain ⟨q', hq⟩ := this
    exact (s2_language w).1 ⟨n, .z, r, q ++ q', by rw [← hq, ← e]; simp⟩

/-- Two maps with palindromic images: `h` fixes a word `v`, and the factors of `e(v)` are the
legal words of `s`. -/
theorem two_maps : (∀ l, (h l).reverse = h l) ∧ (∀ l, (e l).reverse = e l) ∧
    ∃ v : ℕ → Y, Fixes h v ∧ ∀ w, legal s w ↔ ∃ n, w <:+: (pre v n).flatMap e := by
  obtain ⟨t, ht, ht'⟩ : ∃ t, h .j = .j :: t ∧ t ≠ [] := ⟨(h .j).tail, by decide, by decide⟩
  obtain ⟨v, h1, h2, h3⟩ := ray h_ne ht ht'
  refine ⟨fun l => (basePal l).1, fun l => (basePal l).2, v, h1, fun w => ⟨fun hw => ?_, ?_⟩⟩
  · obtain ⟨n, l, r, q, e1⟩ := (A1_encode w).1 hw
    have mem : l ∈ it h 2 .j := by cases l <;> decide
    obtain ⟨b, c, hbc⟩ := List.append_of_mem mem
    refine ⟨(it h (2 + n) .j).length, ?_⟩
    rw [← h2, it_split_g, hbc]
    refine ⟨(b.flatMap (it h n)).flatMap e ++ r, q ++ (c.flatMap (it h n)).flatMap e, ?_⟩
    simp only [block] at e1
    simp only [List.flatMap_append, List.flatMap_cons, e1]; simp
  · rintro ⟨n, r, q, e1⟩
    have : pre v n <+: it h n .j := by
      rw [h2 n]
      have : List.range n <+: List.range (it h n .j).length := by
        rw [List.prefix_iff_eq_take, List.take_range, List.length_range, min_eq_left (h3 n).le]
      exact this.map v
    obtain ⟨q', hq⟩ := this
    refine (A1_encode w).2 ⟨n, .j, r, q ++ q'.flatMap e, ?_⟩
    simp only [block, ← hq, List.flatMap_append, ← e1]; simp

end HKS.Proof

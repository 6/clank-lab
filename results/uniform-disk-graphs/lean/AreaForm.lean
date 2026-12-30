import Mathlib

/-!
# The signed area sum along walks

For two integer functions `f`, `g` on the vertices of a graph, `area f g p` is the
trapezoid sum for `2 ∮ f dg` along the walk `p`.
-/

open SimpleGraph

namespace DiskGraphs

variable {V : Type*} {G : SimpleGraph V}

/-- Twice the trapezoid rule for `f dg` on one edge. -/
def form (f g : V → ℤ) (u v : V) : ℤ := (f u + f v) * (g v - g u)

/-- Twice the trapezoid sum for `f dg` along a walk. -/
def area (f g : V → ℤ) : {u v : V} → G.Walk u v → ℤ
  | _, _, .nil => 0
  | u, _, .cons (v := w) _ p => form f g u w + area f g p

/-- A function that changes by at most one along each edge. -/
def Lip (G : SimpleGraph V) (f : V → ℤ) : Prop := ∀ u v, G.Adj u v → |f u - f v| ≤ 1

theorem form_swap (f g : V → ℤ) (u v : V) : form f g v u = -form f g u v := by
  unfold form; ring

@[simp] theorem area_nil (f g : V → ℤ) (u : V) : area f g (Walk.nil : G.Walk u u) = 0 := rfl

@[simp] theorem area_cons (f g : V → ℤ) {u v w : V} (h : G.Adj u v) (p : G.Walk v w) :
    area f g (.cons h p) = form f g u v + area f g p := rfl

theorem area_append (f g : V → ℤ) {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    area f g (p.append q) = area f g p + area f g q := by
  induction p with
  | nil => simp
  | cons h p ih => simp [ih, add_assoc]

theorem Lip.walk {f : V → ℤ} (hf : Lip G f) {u v : V} (p : G.Walk u v) :
    |f u - f v| ≤ p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have := hf _ _ h
    rw [Walk.length_cons]; push_cast
    rw [abs_le] at *
    constructor <;> linarith [this.1, this.2, ih.1, ih.2]

theorem Lip.dist {f : V → ℤ} (hf : Lip G f) (hG : G.Connected) (u v : V) :
    |f u - f v| ≤ G.dist u v := by
  obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist u v
  simpa [hp] using hf.walk p

/-- On a walk that stays in a ball, the sum is close to the constant-coefficient one. -/
theorem area_ball {f g : V → ℤ} (hg : Lip G g) (c r : ℤ) {u v : V}
    (p : G.Walk u v) (h : ∀ w ∈ p.support, |f w - c| ≤ r) :
    |area f g p - 2 * c * (g v - g u)| ≤ 2 * r * p.length := by
  induction p with
  | nil => simp
  | @cons u w v e p ih =>
    have h1 := h u (by simp)
    have h2 := h w (by simp)
    have h3 := ih (fun z hz => h z (by simp [hz]))
    have h4 := hg _ _ e
    have key : |(f u + f w - 2 * c) * (g w - g u)| ≤ 2 * r := by
      rw [abs_mul]
      have a1 : |f u + f w - 2 * c| ≤ 2 * r := by
        rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have a2 : |g w - g u| ≤ 1 := by rw [abs_sub_comm]; exact h4
      calc _ ≤ |f u + f w - 2 * c| * 1 := mul_le_mul_of_nonneg_left a2 (abs_nonneg _)
        _ ≤ _ := by linarith
    have e1 : area f g (Walk.cons e p) - 2 * c * (g v - g u)
        = (f u + f w - 2 * c) * (g w - g u) + (area f g p - 2 * c * (g v - g w)) := by
      rw [area_cons, form]; ring
    rw [e1, Walk.length_cons]; push_cast
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ 2 * r + 2 * r * p.length := add_le_add key h3
      _ = _ := by ring

theorem area_short {f g : V → ℤ} (hf : Lip G f) (hg : Lip G g) {u v : V}
    (p : G.Walk u v) (c r : ℤ) (h : |f u - c| ≤ r) :
    |area f g p - 2 * c * (g v - g u)| ≤ 2 * (r + p.length) * p.length := by
  classical
  apply area_ball hg
  intro w hw
  have h1 := hf.walk (p.takeUntil w hw)
  have h2 : ((p.takeUntil w hw).length : ℤ) ≤ p.length := by
    exact_mod_cast p.length_takeUntil_le_length hw
  rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2, h.1, h.2]

theorem form_short {f g : V → ℤ} {u v : V} (c r r' s : ℤ) (h1 : |f u - c| ≤ r)
    (h2 : |f v - c| ≤ r') (h3 : |g u - g v| ≤ s) :
    |form f g u v - 2 * c * (g v - g u)| ≤ (r + r') * s := by
  have e : form f g u v - 2 * c * (g v - g u) = (f u + f v - 2 * c) * (g v - g u) := by
    rw [form]; ring
  have a1 : |f u + f v - 2 * c| ≤ r + r' := by
    rw [abs_le] at *; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  rw [e, abs_mul, abs_sub_comm (g v)]
  exact mul_le_mul a1 h3 (abs_nonneg _) (le_trans (abs_nonneg _) a1)

/-- The sum of `form` over consecutive entries of a sequence. -/
def seqArea (f g : V → ℤ) (s : ℕ → V) (i j : ℕ) : ℤ :=
  ∑ k ∈ Finset.Ico i j, form f g (s k) (s (k + 1))

theorem seqArea_self (f g : V → ℤ) (s : ℕ → V) (i : ℕ) : seqArea f g s i i = 0 := by
  simp [seqArea]

theorem seqArea_succ (f g : V → ℤ) (s : ℕ → V) {i j : ℕ} (h : i ≤ j) :
    seqArea f g s i (j + 1) = seqArea f g s i j + form f g (s j) (s (j + 1)) := by
  simp [seqArea, Finset.sum_Ico_succ_top h]

theorem seqArea_add (f g : V → ℤ) (s : ℕ → V) {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) :
    seqArea f g s i k = seqArea f g s i j + seqArea f g s j k := by
  simp [seqArea, Finset.sum_Ico_consecutive _ h h']

/-- Segments of a sequence with adjacent consecutive entries are walks. -/
theorem exists_segment (f g : V → ℤ) (s : ℕ → V) (n : ℕ)
    (hs : ∀ i < n, G.Adj (s i) (s (i + 1))) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    ∃ w : G.Walk (s i) (s j), w.length = j - i ∧ area f g w = seqArea f g s i j ∧
      ∀ z ∈ w.support, ∃ k, i ≤ k ∧ k ≤ j ∧ z = s k := by
  induction j, hij using Nat.le_induction with
  | base => exact ⟨.nil, by simp, by simp [seqArea], fun z hz => ⟨i, le_rfl, le_rfl, by simpa using hz⟩⟩
  | succ j hij ih =>
    obtain ⟨w, h1, h2, h3⟩ := ih (by omega)
    refine ⟨w.append (.cons (hs j (by omega)) .nil), ?_, ?_, ?_⟩
    · rw [Walk.length_append, h1]; simp; omega
    · rw [area_append, h2, seqArea_succ _ _ _ hij]; simp
    · intro z hz
      rw [Walk.mem_support_append_iff] at hz
      rcases hz with hz | hz
      · obtain ⟨k, a, b, c⟩ := h3 z hz
        exact ⟨k, a, by omega, c⟩
      · simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hz
        rcases hz with rfl | rfl
        · exact ⟨j, hij, by omega, rfl⟩
        · exact ⟨j + 1, by omega, le_rfl, rfl⟩

end DiskGraphs

import Edge

/-! Nonadjacent triangles in the precise alternating layout of Section 3.
The end pieces need only the respective one-sided bounds in nonneighbors. -/
namespace TrianglePacking.Slit

/-- Number the pieces A_i, B_i by 2i and 2i+1, respectively. -/
def Block (K n j r : ℤ) : Prop :=
  0 ≤ r ∧ r < K ∧ ∃ i : ℤ,
    (n = 2*i ∧ i*(K+1) ≤ j ∧ j+r ≤ i*(K+1)+K-1) ∨
    (n = 2*i+1 ∧ i*(K+1)+K ≤ j+r ∧ j ≤ i*(K+1)+K)

theorem Block.span {K n j r : ℤ} (h : Block K n j r) :
    (n : ℝ)*(K+1)/2 ≤ j+(r : ℝ)/2 ∧ j+(r : ℝ)/2 ≤ (n : ℝ)*(K+1)/2+K-1 := by
  have hl : n*(K+1) ≤ 2*j+r ∧ 2*j+r ≤ n*(K+1)+2*K-2 := by
    obtain ⟨hr,hr',i,h⟩ := h
    rcases h with ⟨rfl,h1,h2⟩ | ⟨rfl,h1,h2⟩ <;> constructor <;> linarith
  have ha : (n : ℝ)*(K+1) ≤ 2*j+r := by exact_mod_cast hl.1
  have hb : 2*(j : ℝ)+r ≤ n*((K : ℝ)+1)+2*K-2 := by exact_mod_cast hl.2
  constructor <;> linarith

theorem nonneighbors {K n : ℤ} {l : ℕ} {x y : ℝ} (hK : 1 ≤ K) (hl : 2 ≤ l)
    (hx : x ≤ (n : ℝ)*(K+1)/2+K-1) (hy : ((n : ℝ)+l)*(K+1)/2 ≤ y)
    (s : ℤ → ℝ) (hs : ∀ i, s i - s (i+1) < 1/4) :
    (l : ℝ) ≤ y-x ∧ 3/4*(l : ℝ) ≤ y+s (n+l)-(x+s n) ∧ 1 < 3/4*(l : ℝ) := by
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have ht : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hxy : (l : ℝ) ≤ y-x := by nlinarith
  have step (k : ℕ) : s n - s (n+k) ≤ (k : ℝ)/4 := by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [← add_assoc]
      linarith [hs (n+k)]
  exact ⟨hxy,by linarith [step l],by linarith⟩

theorem Block.separated {K n j r j' r' : ℤ} {l : ℕ}
    (h : Block K n j r) (h' : Block K (n+l) j' r') (hl : 2 ≤ l)
    (s : ℤ → ℝ) (hs : ∀ i, s i - s (i+1) < 1/4) (e : ℝ) :
    unitSep ((j'+(r' : ℝ)/2)+s (n+l)-((j+(r : ℝ)/2)+s n)) e := by
  have hk : 1 ≤ K := by have := h.1; have := h.2.1; omega
  have hy := h'.span.1
  push_cast at hy
  obtain ⟨-,ha,hb⟩ := nonneighbors hk hl h.span.2 hy s hs
  exact horizontal (hb.le.trans ha)

end TrianglePacking.Slit

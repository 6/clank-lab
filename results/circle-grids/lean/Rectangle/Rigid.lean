import Rectangle.Spreads

namespace Rectangle
variable {m k n : ℕ} {a b w h : ℝ} {p : Box n a b}

theorem worst [NeZero n] (c : Fin n → Fin m) (x : Fin n → ℝ) :
    ∃ u : ℝ, 0 ≤ u ∧ Across c x u ∧ ∀ v, Across c x v → u ≤ v := by
  let s := Finset.univ.filter (fun z : Fin n × Fin n => c z.1 = c z.2)
  have mem (i j : Fin n) : (i,j) ∈ s ↔ c i = c j := by simp [s]
  obtain ⟨⟨i,j⟩,hij,hmax⟩ := Finset.exists_max_image s
    (fun z => |x z.1 - x z.2|) ⟨(0,0), (mem 0 0).mpr rfl⟩
  exact ⟨_,abs_nonneg _,fun r s e => hmax (r,s) ((mem r s).mpr e),
    fun _ hv => hv i j ((mem i j).mp hij)⟩

theorem weak_gap {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1/8) :
    u^2 + (1-u/8)^2 ≤ 1 := by
  nlinarith

theorem rigid_area {M K X Y : ℝ}
    (hm : 0 ≤ M) (hm' : M ≤ 2) (hk : 0 ≤ K) (hk' : K ≤ 4)
    (hx : 0 ≤ X) (hx' : X ≤ 1/8) (hy : 0 ≤ Y) (hy' : Y ≤ 1/8)
    (ha : X ≤ a - M*(1-Y/8)) (hb : Y ≤ b - K*(1-X/8)) :
    (M+1)*(K+1) ≤ (1+a)*(1+b) := by
  have hu : 0 ≤ 1+X/3-Y/8 := by linarith
  have hv : 0 ≤ 1+Y/5-X/8 := by linarith
  have hu' : (M+1)*(1+X/3-Y/8) ≤ 1+a := by nlinarith
  have hv' : (K+1)*(1+Y/5-X/8) ≤ 1+b := by nlinarith
  have hp : 1 ≤ (1+X/3-Y/8)*(1+Y/5-X/8) := by nlinarith
  calc
    _ = (M+1)*(K+1)*1 := by ring
    _ ≤ (M+1)*(K+1)*((1+X/3-Y/8)*(1+Y/5-X/8)) :=
      mul_le_mul_of_nonneg_left hp (by positivity)
    _ = (M+1)*(1+X/3-Y/8)*((K+1)*(1+Y/5-X/8)) := by ring
    _ ≤ _ := mul_le_mul hu' hv' (by positivity) (le_trans (by positivity) hu')

/-- Local rigidity around a rectangular grid, including matched changes in
both sides of the bounding rectangle. -/
theorem Cells.rigid [NeZero n] (g : Cells (m+1) (k+1) p w h)
    (hn : (m+1)*(k+1) = n) (hm : m ≤ 2) (hk : k ≤ 4)
    (sx : Across g.c p.x (1/8)) (sy : Across g.r p.y (1/8)) :
    (n : ℝ) ≤ (1+a)*(1+b) := by
  obtain ⟨X,hx,hsx,hminx⟩ := worst g.c p.x
  obtain ⟨Y,hy,hsy,hminy⟩ := worst g.r p.y
  have hx' := hminx _ sx
  have hy' := hminy _ sy
  have e : (n : ℝ) = ((m : ℝ)+1)*(k+1) := by exact_mod_cast hn.symm
  rw [e]
  exact rigid_area (by positivity) (by exact_mod_cast hm) (by positivity)
    (by exact_mod_cast hk) hx hx' hy hy'
    (hminx _ (g.xStep hn hsy (weak_gap hy hy')))
    (hminy _ (g.yStep hn hsx (weak_gap hx hx')))

end Rectangle

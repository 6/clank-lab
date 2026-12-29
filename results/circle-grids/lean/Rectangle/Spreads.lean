import Rectangle.Cells

namespace Rectangle
variable {n m k : ℕ} {a b w h : ℝ} {p : Box n a b} {α : Type}

/-- An ordered sequence of r+1 points with increments at least d
has total span at least rd. -/
theorem staircase {r : ℕ} (u : Fin (r+1) → ℝ) (d : ℝ)
    (s : ∀ i : Fin r, d ≤ u i.succ - u i.castSucc) (i : Fin (r+1)) :
    u 0 + i.val*d ≤ u i := by
  induction i using Fin.induction with
  | zero => simp
  | succ i ih =>
    simp only [Fin.val_succ, Nat.cast_succ, Fin.val_castSucc] at *
    linarith only [ih,s i]

theorem steps {r : ℕ} (u : Fin (r+1) → ℝ) (d a : ℝ)
    (s : ∀ i : Fin r, d ≤ u i.succ - u i.castSucc)
    (h : ∀ i, 0 ≤ u i ∧ u i ≤ a) (i : Fin (r+1)) :
    i.val*d ≤ u i ∧ u i ≤ a - (r - i.val : ℝ)*d := by
  have l := staircase u d s i
  have t := staircase (fun j => -u j.rev) d (fun j => by
    simp only [Fin.rev_succ, Fin.rev_castSucc]
    linarith only [s j.rev]) i.rev
  simp only [Fin.rev_rev, Fin.val_rev, Nat.succ_sub_succ_eq_sub] at t
  rw [Nat.cast_sub (show i.val ≤ r by omega)] at t
  constructor
  · linarith only [l,(h 0).1]
  · linarith only [t,(h (Fin.rev 0)).2]

def Across (c : α → Fin m) (x : α → ℝ) (u : ℝ) : Prop :=
  ∀ i j, c i = c j → |x i-x j| ≤ u

theorem Across.mono {c : α → Fin m} {x : α → ℝ} {u v : ℝ}
    (s : Across c x u) (h : u ≤ v) : Across c x v :=
  fun i j e => (s i j e).trans h

theorem Across.nonneg [Nonempty α] {c : α → Fin m} {x : α → ℝ} {u : ℝ}
    (s : Across c x u) : 0 ≤ u := by
  obtain ⟨i⟩ := ‹Nonempty α›
  simpa using s i i rfl

/-- A bound on variation across rows implies a bound on variation down
columns if all cells are full. The same argument works after exchanging axes. -/
theorem tighten {r : ℕ} {x y : α → ℝ} {c : α → Fin (r+1)} {f : α → Fin k}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ a)
    (hs : ∀ i j, i ≠ j → 1 ≤ (x i-x j)^2 + (y i-y j)^2)
    (ord : ∀ i j, c i < c j → x i ≤ x j)
    (inj : Function.Injective (fun i => (c i,f i)))
    (fill : ∀ col row, ∃ i, c i = col ∧ f i = row)
    {v d : ℝ} (var : Across f y v) (hd : v^2 + d^2 ≤ 1) :
    Across c x (a - r*d) := by
  have bound (i) : (c i).val*d ≤ x i ∧ x i ≤ a - (r - (c i).val : ℝ)*d := by
    choose u hu using fun col => fill col (f i)
    have step (j : Fin r) :
        d ≤ x (u j.succ) - x (u j.castSucc) := by
      have hc : c (u j.castSucc) < c (u j.succ) := by
        rw [(hu _).1,(hu _).1]; exact Fin.castSucc_lt_succ
      have hn : u j.succ ≠ u j.castSucc :=
        fun e => hc.ne' (congrArg _ e)
      have ds := hs _ _ hn
      rw [add_comm] at ds
      have z := gap ds (var _ _ ((hu _).2.trans (hu _).2.symm)) hd
      rwa [abs_of_nonneg (sub_nonneg.mpr (ord _ _ hc))] at z
    have t := steps (fun j => x (u j)) d a step (fun j => hx _) (c i)
    have e : u (c i) = i := inj (Prod.ext (hu _).1 (hu _).2)
    rwa [e] at t
  intro i j e
  have z := bound i
  rw [e] at z
  rw [abs_le]
  constructor <;> linarith only [z,bound j]

theorem Cells.x0 (g : Cells m k p w h) : Across g.c p.x w := by
  intro i j e
  apply cell_close (g.xc i)
  rw [e]; exact g.xc j

theorem Cells.y0 (g : Cells m k p w h) : Across g.r p.y h := by
  intro i j e
  apply cell_close (g.yr i)
  rw [e]; exact g.yr j

theorem Cells.xord (g : Cells m k p w h) (i j) (e : g.c i < g.c j) : p.x i ≤ p.x j :=
  cell_order g.hw (g.xc i) (g.xc j) e

theorem Cells.yord (g : Cells m k p w h) (i j) (e : g.r i < g.r j) : p.y i ≤ p.y j :=
  cell_order g.hh (g.yr i) (g.yr j) e

theorem Cells.xStep (g : Cells (m+1) k p w h) (hn : (m+1)*k = n)
    {v d : ℝ} (s : Across g.r p.y v) (hd : v^2 + d^2 ≤ 1) :
    Across g.c p.x (a - m*d) :=
  tighten p.hx p.sep g.xord g.inj (g.full hn) s hd

theorem Cells.yStep (g : Cells m (k+1) p w h) (hn : m*(k+1) = n)
    {u d : ℝ} (s : Across g.c p.x u) (hd : u^2 + d^2 ≤ 1) :
    Across g.r p.y (b - k*d) := by
  apply tighten p.hy _ g.yord _ _ s hd
  · intro i j e
    rw [add_comm]; exact p.sep i j e
  · intro i j e
    exact g.inj (Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj e).1)
  · intro row col
    obtain ⟨i,hi⟩ := g.full hn col row
    exact ⟨i,hi.symm⟩

end Rectangle

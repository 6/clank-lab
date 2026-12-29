import Rectangle

namespace Rectangle
namespace Stability

/-- Measured from the lower left corner of the centre rectangle.
All lengths normalized by the diameter. -/
def Close {n : ℕ} {a b : ℝ} (p : Box n a b) (m k : ℕ) (e : ℝ) : Prop :=
  |a-(m : ℝ)| ≤ e ∧ |b-(k : ℝ)| ≤ e ∧
    ∃ f : Fin n ≃ Fin (m+1) × Fin (k+1),
      ∀ i, |p.x i-((f i).1.val : ℝ)| ≤ e ∧ |p.y i-((f i).2.val : ℝ)| ≤ e

variable {a b M K X Y : ℝ}

variable {c : ℝ}

/-- Linear support bound for the loss of projected distance. -/
theorem localGap (hc : 0 ≤ c) (hc' : c ≤ 1/2) (hx : 0 ≤ X) (hx' : X ≤ 3*c/2) :
    X^2+(1-c*X)^2 ≤ 1 := by
  have r : 0 ≤ 2*c-(1+c^2)*X := by
    linarith only [mul_le_mul_of_nonneg_right (show c^2 ≤ 1/4 by nlinarith) hx, hx', hc]
  linarith only [mul_nonneg hx r]

theorem charge {A : ℝ} (hk : 0 ≤ K) (hc : 0 ≤ c) (hc' : c ≤ 1/2)
    (hm : (M+2)*c ≤ 1) (hx : 0 ≤ X) (hx' : X ≤ 3*c/2) (ha : X ≤ A) :
    K*(M+1)*c*X + A*K*c*X ≤ K*A := by
  have h : (M+1)*c*X + A*c*X ≤ A := by
    linarith only [mul_le_mul_of_nonneg_right hm hx,
      mul_le_mul_of_nonneg_left (show X ≤ 1 by linarith) (mul_nonneg (hx.trans ha) hc),
      mul_le_mul_of_nonneg_left ha (show 0 ≤ 1-c by linarith)]
  linarith only [mul_le_mul_of_nonneg_left h hk]

theorem budget (hm : 0 ≤ M) (hk : 0 ≤ K) (hc : 0 ≤ c) (hc' : c ≤ 1/2)
    (hm' : (M+2)*c ≤ 1) (hk' : (K+2)*c ≤ 1)
    (hx : 0 ≤ X) (hx' : X ≤ 3*c/2) (hy : 0 ≤ Y) (hy' : Y ≤ 3*c/2)
    (ha : X ≤ a-M*(1-c*Y)) (hb : Y ≤ b-K*(1-c*X)) :
    (a-M*(1-c*Y)) + (b-K*(1-c*X)) ≤ (1+a)*(1+b)-(M+1)*(K+1) := by
  linarith only [charge hk hc hc' hm' hx hx' ha, charge hm hc hc' hk' hy hy' hb,
    mul_nonneg (hx.trans ha) (hy.trans hb),
    mul_nonneg (mul_nonneg hm hk) (mul_nonneg (sq_nonneg c) (mul_nonneg hx hy))]

theorem track {j x t e : ℝ} (hj : 0 ≤ j) (hj' : j ≤ M) (ht : 0 ≤ t)
    (hl : j*(1-t) ≤ x) (hr : x ≤ a-(M-j)*(1-t))
    (ha : a-M*(1-t) ≤ e) (hm : M*t ≤ e) :
    |x-j| ≤ e := by
  rw [abs_le]
  constructor
  · linarith only [hl,hm,mul_le_mul_of_nonneg_right hj' ht]
  · linarith only [hr,ha,mul_nonneg hj ht]

variable {n m k : ℕ} {w h : ℝ} {p : Box n a b}

theorem position {r s : ℕ} {x y : Fin n → ℝ}
    {c : Fin n → Fin (r+1)} {f : Fin n → Fin (s+1)} {t e : ℝ}
    (hx : ∀ i, 0 ≤ x i ∧ x i ≤ a)
    (hs : ∀ i j, i ≠ j → 1 ≤ (x i-x j)^2 + (y i-y j)^2)
    (ord : ∀ i j, c i < c j → x i ≤ x j)
    (inj : Function.Injective (fun i => (c i,f i)))
    (fill : ∀ col row, ∃ i, c i = col ∧ f i = row)
    (ht : 0 ≤ t) (hgap : Y^2+(1-t)^2 ≤ 1)
    (var : Across f y Y)
    (ha : a-r*(1-t) ≤ e) (hm : r*t ≤ e) (i : Fin n) :
    |x i-((c i).val : ℝ)| ≤ e := by
  choose u hu using fun col => fill col (f i)
  have step (j : Fin r) :
      1-t ≤ x (u j.succ) - x (u j.castSucc) := by
    have hc : c (u j.castSucc) < c (u j.succ) := by
      rw [(hu _).1,(hu _).1]; exact Fin.castSucc_lt_succ
    have hn : u j.succ ≠ u j.castSucc :=
      fun e => hc.ne' (congrArg _ e)
    have ds := hs _ _ hn
    rw [add_comm] at ds
    have z := gap ds (var _ _ ((hu _).2.trans (hu _).2.symm)) hgap
    rwa [abs_of_nonneg (sub_nonneg.mpr (ord _ _ hc))] at z
  have z := steps (fun j => x (u j)) (1-t) a step (fun j => hx _) (c i)
  have id : u (c i) = i := inj (Prod.ext (hu _).1 (hu _).2)
  rw [id] at z
  exact track (by positivity) (by exact_mod_cast (show (c i).val ≤ r by omega) :
    ((c i).val : ℝ) ≤ r) ht z.1 z.2 ha hm

/-- Variable sides and any full grid. One can take c = 1/(max m k + 2). -/
theorem rigidity [NeZero n] (g : Cells (m+1) (k+1) p w h)
    (hn : (m+1)*(k+1) = n) (hc : 0 ≤ c)
    (hm : ((m : ℝ)+2)*c ≤ 1) (hk : ((k : ℝ)+2)*c ≤ 1)
    (sx : Across g.c p.x (3*c/2)) (sy : Across g.r p.y (3*c/2)) :
    Close p m k ((1+a)*(1+b)-n) := by
  obtain ⟨X,hx,hsx,hminx⟩ := worst g.c p.x
  obtain ⟨Y,hy,hsy,hminy⟩ := worst g.r p.y
  have hx' := hminx _ sx
  have hy' := hminy _ sy
  have hc' : c ≤ 1/2 := by linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hc]
  have dg := localGap hc hc' hx hx'
  have eg := localGap hc hc' hy hy'
  have ha := hminx _ (g.xStep hn hsy eg)
  have hb := hminy _ (g.yStep hn hsx dg)
  have hrs := budget (by positivity) (by positivity) hc hc' hm hk hx hx' hy hy' ha hb
  rw [show (↑n : ℝ) = ((m : ℝ)+1)*((k : ℝ)+1) by exact_mod_cast hn.symm]
  let e : ℝ := (1+a)*(1+b)-((m : ℝ)+1)*((k : ℝ)+1)
  have ax : a-m*(1-c*Y) ≤ e := by unfold e; linarith only [hb,hy,hrs]
  have ay : b-k*(1-c*X) ≤ e := by unfold e; linarith only [ha,hx,hrs]
  have mx : m*(c*Y) ≤ e := by
    linarith only [mul_le_mul_of_nonneg_right hm hy,mul_nonneg hc hy,hb,ay]
  have my : k*(c*X) ≤ e := by
    linarith only [mul_le_mul_of_nonneg_right hk hx,mul_nonneg hc hx,ha,ax]
  let F := fun i => (g.c i, g.r i)
  have bij : Function.Bijective F :=
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨g.inj, by simp only [Fintype.card_prod, Fintype.card_fin, hn]⟩
  change Close p m k e
  refine ⟨abs_le.mpr ⟨?_,?_⟩, abs_le.mpr ⟨?_,?_⟩, Equiv.ofBijective F bij, ?_⟩
  · linarith only [mx,hx,ha]
  · linarith only [ax,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (mul_nonneg hc hy)]
  · linarith only [my,hy,hb]
  · linarith only [ay,mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) (mul_nonneg hc hx)]
  intro i
  constructor
  · exact position p.hx p.sep g.xord g.inj (g.full hn) (by positivity)
      eg hsy ax mx i
  · apply position p.hy _ g.yord (f:=g.c) _ _ (by positivity) dg hsx ay my i
    · intro i j e
      rw [add_comm]; exact p.sep i j e
    · intro i j e
      exact g.inj (Prod.ext (Prod.mk.inj e).2 (Prod.mk.inj e).1)
    · intro row col
      obtain ⟨i,hi⟩ := g.full hn col row
      exact ⟨i,hi.symm⟩

#print axioms rigidity

theorem closeGrid [NeZero n] (g : Cells (m+1) (k+1) p w h)
    (hn : (m+1)*(k+1) = n) (hm : m ≤ 10) (hk : k ≤ 10)
    (sx : Across g.c p.x (1/8)) (sy : Across g.r p.y (1/8)) :
    Close p m k ((1+a)*(1+b)-n) := by
  apply rigidity g hn (c:=1/12) (by norm_num)
  · linarith [show (m : ℝ) ≤ 10 by exact_mod_cast hm]
  · linarith [show (k : ℝ) ≤ 10 by exact_mod_cast hk]
  · exact sx.mono (by norm_num)
  · exact sy.mono (by norm_num)

end Stability
end Rectangle

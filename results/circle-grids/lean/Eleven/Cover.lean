import Eleven.Sound
import Eleven.Certificates

namespace Eleven
open Rectangle

theorem select {l : ℕ} {rs : List Row} (hc : chain l rs = true) (x : ℝ)
    (hl : (l : ℝ) ≤ x) (hu : x ≤ 23060) :
    (∃ r ∈ rs, r.ok = true ∧ (r.l : ℝ) ≤ x ∧ x ≤ r.a) ∨ x = 23060 := by
  induction rs generalizing l with
  | nil =>
    simp [chain] at hc
    subst l
    norm_num at hl
    exact .inr (le_antisymm hu hl)
  | cons r rs ih =>
    simp only [chain,Bool.and_eq_true,beq_iff_eq] at hc
    obtain ⟨⟨rfl,ok⟩,rest⟩ := hc
    rcases le_total x (r.a : ℝ) with t|t
    · exact .inl ⟨r,by simp,ok,hl,t⟩
    rcases ih rest t with ⟨s,hm,hs⟩|e
    · exact .inl ⟨s,List.mem_cons_of_mem _ hm,hs⟩
    exact .inr e

theorem assign (r : Row) (_hw : 2*r.w ≤ r.a) {x y : ℝ}
    (hx : 0 ≤ x ∧ x ≤ r.a) (hy : 0 ≤ y ∧ y ≤ (↑(r.k*r.v) : ℝ)) :
    ∃ i, (r.cell i).has x y := by
  have hk : r.k = 6 ∨ r.k = 4 := by unfold Row.k; split <;> simp
  rw [Nat.cast_mul] at hy
  obtain ⟨j,hj⟩ := slot (show 0 < r.k by omega) (Nat.cast_nonneg (α := ℝ) r.v) hy.1 hy.2
  let u := r.a - r.w
  let col (c : ℕ) : Interval :=
    if c = 0 then ⟨0,r.w⟩ else if c = 1 ∧ r.k = 4 then ⟨r.w,u⟩ else ⟨u,r.a⟩
  have hcol : ∃ c : ℕ, (c < 2 ∨ (r.k = 4 ∧ c = 2)) ∧ (col c).has x := by
    rcases le_total x (r.w : ℝ) with t|t
    · exact ⟨0,.inl (by decide),by simpa [col,Interval.has] using And.intro hx.1 t⟩
    by_cases e : 2*r.w = r.a
    · have ue : u = r.w := by unfold u; omega
      have k6 : r.k = 6 := ite_eq_left e
      exact ⟨1,.inl (by decide),by simpa [col,Interval.has,k6,ue] using And.intro t hx.2⟩
    have k4 : r.k = 4 := ite_eq_right e
    rcases le_total x (u : ℝ) with v|v
    · exact ⟨1,.inl (by decide),by simpa [col,Interval.has,k4] using And.intro t v⟩
    exact ⟨2,.inr ⟨k4,rfl⟩,by simpa [col,Interval.has] using And.intro v hx.2⟩
  obtain ⟨c,hc,f⟩ := hcol
  have hi : c*r.k+j.val < 12 := by rcases hk with k|k <;> simp only [k] <;> omega
  let i : Fin 12 := ⟨c*r.k+j.val,hi⟩
  have ec : i.val / r.k = c := by
    change (c*r.k+j.val) / r.k = c
    rcases hk with k|k <;> simp only [k] <;> omega
  have ej : i.val % r.k = j.val := by
    change (c*r.k+j.val) % r.k = j.val
    rcases hk with k|k <;> simp only [k] <;> omega
  refine ⟨i,?_⟩
  unfold Row.cell
  rw [ec,ej]
  refine ⟨f,?_⟩
  change (↑(j.val*r.v) : ℝ) ≤ y ∧ y ≤ (↑((j.val+1)*r.v) : ℝ)
  push_cast
  exact hj

variable {a b : ℝ} (p : Box 11 a b)

theorem place (r : Row) (ok : r.ok = true) (ha : 10000*a ≤ r.a)
    (hb : 10000*b ≤ (↑(r.k*r.v) : ℝ)) : ∃ h e, Fits p e (start r h) := by
  obtain ⟨hw,_,small⟩ := of_decide_eq_true ok
  choose f hf using fun i => assign r hw (x:=10000*p.x i) (y:=10000*p.y i)
    ⟨by linarith [(p.hx i).1],by linarith [(p.hx i).2]⟩
    ⟨by linarith [(p.hy i).1],by linarith [(p.hy i).2]⟩
  have inj : Function.Injective f := by
    intro i j h
    by_contra ne
    have hj := hf j
    rw [← h] at hj
    let c := r.cell (f i)
    have sm : (span c.x c.x : ℝ)^2 + (span c.y c.y : ℝ)^2 < 100000000 := by
      exact_mod_cast small (f i)
    exact (apart p ne).not_gt ((add_le_add (span_sq (hf i).1 hj.1)
      (span_sq (hf i).2 hj.2)).trans_lt sm)
  obtain ⟨h,_,unique⟩ := Fintype.existsUnique_notMem_image_of_injective_of_card_eq_add_one
    f inj (by simp)
  have occ (i : I) : ∃ j, f j = h.succAbove i := by
    by_contra bad
    apply h.succAbove_ne i
    apply unique
    intro mem
    obtain ⟨j,_,eq⟩ := Finset.mem_image.mp mem
    exact bad ⟨j,eq⟩
  choose g hg using occ
  have u : Function.Injective g := by
    intro i j t
    apply Fin.succAbove_right_injective (p:=h)
    rw [← hg, ← hg,t]
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨u,rfl⟩)
  refine ⟨h,e,fun i => ?_⟩
  unfold start
  rw [← hg]
  exact hf (g i)

theorem small_upper (sm : Small a b) : (1+a)*(1+b) < 10.928204 := by
  have t := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  unfold Small at sm
  nlinarith only [t,sm,sq_nonneg (√3-1.732051)]

theorem localize (sm : Small a b) (ha : 7/8 ≤ a) (hab : a ≤ b) : ∃ e, Near p e := by
  have lt := small_upper sm
  have hi : 10000*a < 23060 := by
    by_contra! bad
    nlinarith only [bad,hab,lt,mul_nonneg (show 0 ≤ a-2.306 by linarith)
      (show 0 ≤ b-2.306 by linarith)]
  obtain ⟨r,mem,ok,lo,up⟩ := (select coverage (10000*a) (by norm_num; linarith) hi.le).resolve_right hi.ne
  have top : 10000*b ≤ (↑(r.k*r.v) : ℝ) := by
    have h : (1092820400 : ℝ) ≤ (10000+(r.l : ℝ))*(10000+(↑(r.k*r.v) : ℝ)) := by
      exact_mod_cast (of_decide_eq_true ok).2.1
    by_contra! bad
    have h' := mul_le_mul (add_le_add_right lo (10000 : ℝ))
      (add_le_add_right bad.le (10000 : ℝ)) (by positivity) (by linarith)
    linarith only [h,h',lt]
  obtain ⟨h,e,f⟩ := place p r ok up top
  exact ⟨e,(survives p e (solved r mem) f lo up top).2⟩

end Eleven

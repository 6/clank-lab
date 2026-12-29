import Rectangle.Interpolate

namespace Rectangle

variable {n : ℕ} {a b q d t : ℝ}

/-- Count the cost of at least one large gap next to a distinguished
point. Compress across an empty interval of length d before applying
the ordinary one-dimensional pigeonhole bound. -/
theorem isolated {y : Fin 9 → ℝ} (hy : ∀ i, 0 ≤ y i ∧ y i ≤ b)
    (sep : ∀ i j, i ≠ j → q ≤ |y i-y j|)
    (j : Fin 9) (far : ∀ i, i ≠ j → d ≤ |y i-y j|)
    (_hq : 0 ≤ q) (hd : q ≤ d) (hd' : d < 7*q) : 7*q+d ≤ b := by
  by_contra! e
  let B := max b (2*d)
  have hb : b ≤ B := le_max_left _ _
  have hB : 2*d ≤ B := le_max_right _ _
  have he : B < 7*q+d := max_lt e (by linarith)
  obtain ⟨u,hu,hu',cut⟩ : ∃ u : ℝ, 0 ≤ u ∧ u ≤ B-d+q ∧
      ∀ i, y i ≤ u ∨ u+d ≤ y i := by
    rcases le_total (y j) d with h|h
    · refine ⟨y j, (hy j).1, by linarith, ?_⟩
      intro i
      rcases le_or_gt (y i) (y j) with h'|h'
      · exact .inl h'
      · have z := far i (fun eq => h'.ne' (congrArg _ eq))
        rw [abs_of_nonneg (sub_nonneg.mpr h'.le)] at z
        exact .inr (by linarith)
    · refine ⟨y j-d, by linarith, by linarith [(hy j).2], ?_⟩
      intro i
      rcases le_or_gt (y j) (y i) with h'|h'
      · exact .inr (by linarith)
      · have z := far i (fun eq => h'.ne (congrArg _ eq))
        rw [abs_of_nonpos (sub_nonpos.mpr h'.le)] at z
        exact .inl (by linarith)
  let f := fun i => if y i ≤ u then y i else y i - d + q
  have hf (i) : 0 ≤ f i ∧ f i ≤ (8 : ℕ)*((B-d+q)/8) := by
    unfold f
    norm_num
    split
    · constructor <;> linarith [(hy i).1]
    · have hz := (cut i).resolve_left (by assumption)
      constructor <;> linarith [(hy i).2]
  obtain ⟨r,s,hrs,hclose⟩ := collision (m:=8) (by decide) (by linarith : 0 ≤ (B-d+q)/8)
    (by decide) f hf
  have ht : |f r-f s| < q := hclose.trans_lt (by linarith)
  have hv := sep r s hrs
  unfold f at ht
  split_ifs at ht with h₁ h₂ h₂
  · exact ht.not_ge hv
  · have hz := (cut s).resolve_left h₂
    rw [abs_lt] at ht
    linarith
  · have hz := (cut r).resolve_left h₁
    rw [abs_lt] at ht
    linarith
  · rw [show y r-d+q-(y s-d+q) = y r-y s by ring] at ht
    exact ht.not_ge hv

theorem edge (p : Box 9 a b) (hb : 0 ≤ b) (_ht : 0 ≤ t)
    (hcut : t^2+(b/4)^2 < 1) (hq : 0 ≤ q) (hd : q ≤ d) (hd' : d < 7*q)
    (h1 : a^2 + q^2 ≤ 1) (h2 : (a-t)^2+d^2 ≤ 1) : 7*q+d ≤ b := by
  by_cases wall : ∀ i, p.x i ≤ t ∨ a-t ≤ p.x i
  · choose r hr using fun i => slot (m:=4) (by decide) (by positivity : 0 ≤ b/4)
      (p.hy i).1 (by norm_num; linarith [(p.hy i).2])
    let f := fun i => (decide (p.x i ≤ t), r i)
    obtain ⟨i,j,hne,hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f
      (by simp [Fintype.card_prod])
    obtain ⟨ec,er⟩ := Prod.mk.inj hf
    have dy : |p.y i - p.y j| ≤ b/4 := by
      apply cell_close (hr i); rw [er]; exact hr j
    have dx : |p.x i-p.x j| ≤ t := by
      have iff : p.x i ≤ t ↔ p.x j ≤ t := by simpa using ec
      rw [abs_le]
      rcases em (p.x i ≤ t) with hw|hw
      · constructor <;> linarith only [hw,iff.mp hw,(p.hx i).1,(p.hx j).1]
      · have hi := (wall i).resolve_left hw
        have hj := (wall j).resolve_left (mt iff.mpr hw)
        constructor <;> linarith only [hi,hj,(p.hx i).2,(p.hx j).2]
    linarith only [p.sep i j hne,small_sq dx,small_sq dy,hcut]
  push Not at wall
  obtain ⟨j,hj,hj'⟩ := wall
  apply isolated p.hy _ j _ hq hd hd'
  · intro i k hne
    apply gap (p.sep i k hne) _ h1
    rw [abs_le]; constructor <;> linarith only [p.hx i,p.hx k]
  · intro i hne
    apply gap (p.sep i j hne) _ h2
    rw [abs_le]; constructor <;> linarith only [p.hx i,hj,hj']

theorem transition : Region 9 0.88 0.91 := by
  intro a b ha ha' hab p
  by_contra! e
  norm_num at e
  obtain ⟨s,ea,eb⟩ := envelope (v:=3.788) (z:=3.713) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) ha ha' (by linarith) e
  have hs := s.lo
  have hs' := s.hi
  unfold mix at ea eb
  have z := edge p (t:=mix s 0.31 0.36) (q:=mix s 0.474 0.414) (d:=mix s 0.821 0.835)
    (by linarith) (by unfold mix; linarith)
    (by have q := mix_open (x:=0.31) (x':=0.36) (y:=0.947) (y':=0.92825) s
          (by norm_num) (by norm_num)
        have hy : b/4 ≤ mix s 0.947 0.92825 := by unfold mix; linarith
        linarith only [q,pow_le_pow_left₀ (by linarith : 0 ≤ b/4) hy 2])
    (by unfold mix; linarith) (by unfold mix; linarith) (by unfold mix; linarith)
    (by rw [show a = mix s 0.88 0.91 from ea]; exact mix_disk s (by norm_num) (by norm_num))
    (by rw [show a-mix s 0.31 0.36 = mix s 0.57 0.55 by unfold mix; linarith]
        exact mix_disk s (by norm_num) (by norm_num))
  unfold mix at z
  linarith

theorem stack {m : ℕ} (p : Box (m+1) a b) (hm : 0 < m) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hf : (m-a : ℝ)^2 ≤ (m : ℝ)^2*(1+a)^2*(1-a^2)) :
    (↑(m+1 : ℕ) : ℝ) ≤ (1+a)*(1+b) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨i,j,hn,hy⟩ := collision hm (show 0 ≤ b/m by positivity) (by omega : m < m+1)
    p.y (fun i => ⟨(p.hy i).1, by rw [mul_div_cancel₀ _ hm'.ne']; exact (p.hy i).2⟩)
  have hx : |p.x i-p.x j| ≤ a := by
    rw [abs_le]; constructor <;> linarith only [p.hx i,p.hx j]
  have e : 1 ≤ a^2+(b/m)^2 := by linarith only [small_sq hx, small_sq hy,p.sep i j hn]
  have e' : (m : ℝ)^2*(1-a^2) ≤ b^2 := by
    rw [div_pow] at e
    rw [mul_comm, ← le_div_iff₀ (by positivity)]
    linarith only [e]
  rw [Nat.cast_succ]
  by_contra! h
  have z : b*(1+a) < (m : ℝ)-a := by linarith only [h]
  have z' := pow_lt_pow_left₀ z (by positivity) (by decide : 2 ≠ 0)
  linarith only [mul_le_mul_of_nonneg_right e' (sq_nonneg (1+a)),z',hf]

theorem thin : Region 9 0 0.88 := by
  intro a b ha ha' hab p
  apply stack (m:=8) p (by decide) ha (ha.trans hab)
  have h₁ := pow_le_pow_left₀ ha ha' 2
  have h₂ := pow_le_pow_left₀ ha ha' 3
  have hf : 0 ≤ 9/4-a/64-2*a^2-a^3 := by linarith
  norm_num
  linarith only [mul_nonneg ha hf]

end Rectangle

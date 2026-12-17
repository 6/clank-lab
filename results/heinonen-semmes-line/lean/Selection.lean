import Assembly
/- Choose finitely many coordinates uniformly across samples. -/
open Finset MeasureTheory Metric
open scoped Classical
namespace LineCase
noncomputable section
universe u
variable {X : Type u} [MetricSpace X] [MeasurableSpace X]
variable {μ : Measure X} {F : Finset X} {P : ℕ} {K δ B : ℝ} {f : X → ℝ}
variable {D : Frame X f F P K}

def thin (E : Label D μ δ B) (l : ℕ) (r : Fin (2*l+1)) : Label D μ δ B :=
  fun i c => if i % (2*l+1) = r.val then E i c else Event.zero _ _ _ _ _ _ _ _

variable {E : Label D μ δ B} {l k : ℕ} {r : Fin (2*l+1)}
variable (a : Signed (thin E l r)) (p : Defaults D μ B)
variable {x y : X}
theorem quiet (hr : k % (2*l+1) = r.val)
    (i : ℕ) (hi : i < k) (hl : k < i+l) :
    (a.tree p).mainTerm i x y = (a.tree p).mainTerm i y x := by
  have hn : i % (2*l+1) ≠ r.val := by
    intro h
    have := Nat.le_of_dvd (by omega : 0 < k-i)
      (Nat.ModEq.dvd' (show i ≡ k [MOD 2*l+1] from h.trans hr.symm))
    omega
  simp [Tree.mainTerm, Signed.tree, thin, hn, Event.zero]

theorem small (hr : k % (2*l+1) = r.val)
    (i : ℕ) (hi : k < i) : (a.tree p).Sized i (D.s (k+2*l)) := by
  have hn (j : ℕ) (hj : i ≤ j) (h : j < k+2*l) : j % (2*l+1) ≠ r.val := by
    intro h'
    have := Nat.le_of_dvd (by omega : 0 < j-k)
      (Nat.ModEq.dvd' (show k ≡ j [MOD 2*l+1] from hr.trans h'.symm))
    omega
  intro c hc x
  have hp := D.pos (k+2*l)
  constructor
  · by_cases h : i < k+2*l
    · simp [Signed.tree, thin, hn i le_rfl h, Event.zero, hp.le]
    · exact ((a.sized p i c hc x).1).trans (D.anti (le_of_not_gt h))
  · change |a.w i c * p.p i c x| ≤ _
    rw [abs_mul]
    apply (mul_le_of_le_one_right (abs_nonneg _) (p.bounded i c x)).trans
    apply a.bound i c hc _ hp.le
    intro j hj y _
    by_cases h : j < k+2*l
    · simp [thin, hn j hj h, Event.zero, hp.le]
    rw [abs_mul, abs_of_pos (D.pos j)]
    exact (mul_le_of_le_one_right (D.pos j).le ((thin E l r) j y).jump).trans
      (D.anti (le_of_not_gt h))

theorem win (hr : k % (2*l+1) = r.val) {c : X} (hc : c ∈ D.S k)
    (hx : D.U k c x) (hy : D.U k c y) (hone : |(E k c).p x - (E k c).p y| = 1)
    (rest : ∀ z ∈ D.S k, z ≠ c → D.U k z x → D.U k z y →
      (E k z).p x = (E k z).p y) :
    |(a.tree p).mainTerm k x y - (a.tree p).mainTerm k y x| = D.s k := by
  have hc1 : c ∈ (a.tree p).live k x y := mem_filter.mpr ⟨hc,hx,hy⟩
  rw [Tree.mainTerm,Tree.mainTerm,(a.tree p).live_symm k y x, ← sum_sub_distrib,
    sum_eq_single_of_mem c hc1]
  · simp only [Signed.tree, thin, hr, ite_true]
    rw [← mul_sub, ← mul_sub, abs_mul, a.sign, one_mul, abs_mul, abs_of_pos (D.pos k),
      hone,mul_one]
  · intro z hz hn
    obtain ⟨hm,u,v⟩ := mem_filter.mp hz
    simp [Signed.tree, thin, hr, rest z hm hn u v]


variable [BorelSpace X]

theorem profiles_from_frames {n : ℕ} {τ W : ℝ}
    (hk : 4 ≤ K) (hd : δ ≤ 1) (hd' : 0 < δ) (hb : 0 ≤ B)
    (lip : ∀ x y, dist (f x) (f y) ≤ dist x y) (hw : 0 < W)
    (mass : ∀ x y, μ (f ⁻¹' Set.uIcc (f x) (f y)) ≤ ENNReal.ofReal (W * dist (f x) (f y)))
    (ht : 0 < τ)
    (build : ∀ F : Finset X, 1 < F.card → ∃ D : Frame X f F P K,
      Nonempty (Defaults D μ B) ∧ ∃ E : Fin n → Label D μ δ B, Separates D μ δ B τ E) :
    Profiles f := by
  obtain ⟨J,hJ⟩ := pow_unbounded_of_one_lt ((3*K+4)/δ) (by norm_num : (1:ℝ) < 2)
  have hj := (div_lt_iff₀' hd').mp hJ
  obtain ⟨l,hl⟩ := pow_unbounded_of_one_lt (max (2/δ) (104*(P:ℝ))) (by norm_num : (1:ℝ) < 2)
  have he := (div_lt_iff₀' hd').mp (max_lt_iff.mp hl).1
  have ht' := (max_lt_iff.mp hl).2.le
  let G : ℝ := P * (J+1:ℝ) * B * W
  have hg : 0 ≤ G := by unfold G; positivity
  let η := min (τ/2) (1/(8*(G+1)))
  have hη : 0 < η := by unfold η; positivity
  refine ⟨n*(2*l+1), η, 1/4, 1+G+(4*P/δ+26*P), hη, by norm_num, by positivity, ?_⟩
  intro S
  by_cases h : 1 < S.card
  case neg =>
    refine ⟨fun _ _ => 0, fun x hx y hy => ?_⟩
    have hxy := card_le_one.mp (le_of_not_gt h) x hx y hy
    subst y
    simp
  obtain ⟨D,⟨p⟩,E,sep⟩ := build S h
  let A (u : Fin n × Fin (2*l+1)) := signLabel (thin (E u.1) l u.2)
  refine ⟨fun z i => ((A (finProdFinEquiv.symm i)).tree p).value z, ?_⟩
  intro x hx y hy
  by_cases eq : x = y
  · subst y; simp
  obtain ⟨k,hk',hlo,hhi⟩ := D.cut x hx y hy eq
  constructor
  · intro i
    let a := A (finProdFinEquiv.symm i)
    rw [Real.dist_eq]
    have hh := (a.tree p).upper D.scale D.pos D.anti (a.packed p hk hx) (a.packed p hk hy)
      (a.sized p) (a.coherent p lip) hd'
      (a.paid p hk hd hd' hb lip hw mass hj hx k hhi) hk' hlo hhi
    apply hh.trans
    change G * dist (f x) (f y) + _ ≤ _
    linarith [mul_le_mul_of_nonneg_left (lip x y) hg, dist_nonneg (x := x) (y := y)]
  · intro hclose
    have hlt : dist (f x) (f y) < τ*D.s k := by
      have hh := hclose.trans_le (mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg)
      linarith [mul_lt_mul_of_pos_left hhi ht]
    obtain ⟨u,c,hc,hx',hy',hone,rest⟩ := sep x hx y hy k hk' hlo hhi hlt
    let r : Fin (2*l+1) := ⟨k%(2*l+1),Nat.mod_lt _ (by omega)⟩
    let a := signLabel (thin (E u) l r)
    refine ⟨finProdFinEquiv (u,r),?_⟩
    simp only [Real.dist_eq]
    rw [finProdFinEquiv.symm_apply_apply (u,r)]
    apply (a.tree p).lower D.scale D.pos D.anti (a.packed p hk hx) (a.packed p hk hy)
      (a.sized p) (a.coherent p lip) hd _ hk' hlo hhi he ht'
      (quiet a p rfl) (small a p rfl) (win a p rfl hc hx' hy' hone rest)
    have pay := a.paid p hk hd hd' hb lip hw mass hj hx k hhi
    unfold Tree.Paid at *
    apply pay.trans
    change G * dist (f x) (f y) ≤ _
    have hh := hclose.trans_le (mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg)
    rw [div_mul_eq_mul_div,one_mul] at hh
    linarith [(lt_div_iff₀ (by positivity : 0 < 8*(G+1))).mp hh,
      dist_nonneg (x := f x) (y := f y)]

end
end LineCase

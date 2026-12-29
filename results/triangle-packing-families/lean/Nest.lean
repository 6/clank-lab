import Insert

/-! Lemma 5. The connectors use extra constant pieces between their cuts.
This allows every pair to be checked locally or by horizontal distance. -/
namespace TrianglePacking.Slit
noncomputable section

theorem cone_clear {τ P : ℝ} (h : |τ| < √3*P) : v τ < P :=
  (v_le τ).trans_lt ((div_lt_iff₀ (by positivity : 0 < √3)).mpr (by linarith))

theorem cone_turn {d : Point} (hx : 0 < d.1) :
    ∃ b, |(turn b d).1| < √3*(turn b d).2 ∧ H*d.1 ≤ (turn b d).2 := by
  have he : √3 = 2*H := by unfold H; ring
  have hy : H^2*d.1 = 3/4*d.1 := by rw [height_sq]
  rcases le_total 0 d.2 with h | h
  · refine ⟨true,?_,?_⟩ <;> simp only [turn,cosTurn,↓reduceIte,he,abs_lt]
    · constructor <;> nlinarith [height_lb]
    · linarith
  · refine ⟨false,?_,?_⟩ <;> simp only [turn,cosTurn,Bool.false_eq_true,↓reduceIte,he,abs_lt]
    · constructor <;> nlinarith [height_lb]
    · linarith

theorem widen {τ P : ℝ} (hp : 0 < P) (ht : |τ| < √3*P) (hw : P < 0.27)
    (ih : ∀ x y : ℝ, 1.4*P ≤ y → |x| < √3*y → Solvable x y) : Solvable τ P := by
  let a := 0.95*((τ-√3*P)/2)
  let b := 0.95*((τ+√3*P)/2)
  let high := fun u => P-v (u-τ)
  have ht' := abs_lt.mp ht
  have ha : a ≤ 0 := by unfold a; linarith
  have hb : 0 ≤ b := by unfold b; linarith
  have hh : √3*P ≤ 2*P := by
    have : √3 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    exact mul_le_mul_of_nonneg_right this hp.le
  have ha' : -1 ≤ a := by unfold a; linarith
  have hb' : b ≤ 1 := by unfold b; linarith
  have hg (x : ℝ) (hx : x ∈ Set.Icc a b) : 0 < gap τ P x := by
    have hl := hx.1
    have hr := hx.2
    unfold a at hl
    unfold b at hr
    have h : |x|+|x-τ| < √3*P := by
      rw [abs_eq_max_neg,abs_eq_max_neg]
      cases max_choice x (-x) <;> cases max_choice (x-τ) (-(x-τ)) <;> linarith
    have hy : |x|/√3 + |x-τ|/√3 < P := by
      rw [← add_div,div_lt_iff₀ (by positivity : 0 < √3)]
      linarith
    unfold gap
    linarith [v_le x, v_le (x-τ)]
  obtain ⟨γ,hγ,hm⟩ := gap_min (ha.trans hb) hg
  have hd (x : ℝ) (hx : x ∈ Set.Icc a b) : γ ≤ high x-v x := by
    unfold high
    have h := hm x hx
    unfold gap at h
    linarith
  let s : Point := (a,v a)
  let t : Point := (b,high b)
  have hs : zone v high s :=
    ⟨abs_le.mpr ⟨ha',by dsimp [s]; linarith⟩,le_rfl,
      by change v a ≤ high a; linarith [hd a ⟨le_rfl,ha.trans hb⟩]⟩
  have hz : zone v high t :=
    ⟨abs_le.mpr ⟨by dsimp [t]; linarith,hb'⟩,
      by change v b ≤ high b; linarith [hd b ⟨ha.trans hb,le_rfl⟩],le_rfl⟩
  have left : Bridge v high 0 s := by
    simpa only [v_zero,show ((0,0) : Point) = 0 from rfl] using
      Bridge.connect (hi := high) ha ha' (by norm_num) hγ
        (fun x h => hd x ⟨h.1,h.2.trans hb⟩) v_lip_one
  have right : Bridge v high t 0 := by
    have hz' : zone v high (b,v b) := ⟨hz.1,le_rfl,hz.2.1⟩
    apply (Bridge.vertical hz hz' rfl).trans
    simpa only [v_zero,show ((0,0) : Point) = 0 from rfl] using
      Bridge.connect (hi := high) hb (by norm_num) hb' hγ
        (fun x h => hd x ⟨ha.trans h.1,h.2⟩) v_lip_one
  have dx : (t-s).1 = 0.95*√3*P := by simp only [s,t,Prod.fst_sub,a,b]; ring
  obtain ⟨r,hr,hi⟩ := cone_turn (d := t-s) (by rw [dx]; positivity)
  have hw' : 1.4*P ≤ (turn r (t-s)).2 := by
    apply le_trans _ hi
    rw [dx]
    unfold H
    nlinarith [congrArg (fun x => x*P) (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3))]
  exact insert_seam hp (cone_clear ht).le left right hs hz (cone_clear hr).le (ih _ _ hw' hr)

theorem nest {τ P : ℝ} (hp : 0 < P) (ht : |τ| < √3*P) : Solvable τ P := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (0.27/P) (by norm_num : (1 : ℝ) < 1.4)
  rw [div_lt_iff₀ hp] at hn
  induction n generalizing τ P with
  | zero =>
    rw [pow_zero] at hn
    exact wide (by linarith [height_lb])
  | succ n ih =>
    by_cases hw : P < 0.27
    · apply widen hp ht hw
      intro x y hy hx
      apply ih (by linarith) hx
      rw [pow_succ] at hn
      nlinarith [mul_le_mul_of_nonneg_left hy (by positivity : (0 : ℝ) ≤ 1.4^n)]
    · exact wide (by linarith [height_lb])

end
end TrianglePacking.Slit

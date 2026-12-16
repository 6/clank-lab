import Draw

/- Each adjacent exchange lies in every chart
   that orders the two crossing strands in the required direction. -/
namespace Marin.Paths.Diagram
open Complex hiding I
open scoped unitInterval
noncomputable section
set_option maxHeartbeats 1600000

def entries (v : ℂ × V) : Fin 4 → ℂ := ![v.1,v.2.1,v.2.2.1,v.2.2.2]

private lemma makeDraw (w g : Perm) (p : Path fourBase fourBase)
    (v : I → ℂ × V) (cont : Continuous v)
    (eq : ∀ t, ∃ z : Conf, unorderedMap z = p t ∧ z.val = v t)
    (start : ∀ i, entries (v 0) i = spots i)
    (finish : ∀ i, entries (v 1) i = spots (g i))
    (safe : ∀ t i j, w i < w j → (entries (v t) i).re = (entries (v t) j).re →
      (entries (v t) i).im ≤ (entries (v t) j).im) :
    Draw w 1 g (fourCls p) := by
  choose z h e using eq
  have c : Continuous z := continuous_induced_rng.mpr (by
    change Continuous (fun t => (z t).val)
    simp_rw [e]; exact cont)
  have val (t i) : point (z t) i = entries (v t) i := by rw [← e]; rfl
  let r : Path (home 1) (home g) :=
    ⟨⟨z,c⟩,point_ext fun i => (val 0 i).trans ((start i).trans (home_at 1 i).symm),
      point_ext fun i => (val 1 i).trans ((finish i).trans (home_at g i).symm)⟩
  refine ⟨r,?_,congrArg fourCls (Path.ext (funext h))⟩
  intro t i j hij
  by_cases d : (point (z t) i).re = (point (z t) j).re
  · right
    apply lt_of_le_of_ne
    · change (point (z t) i).im ≤ (point (z t) j).im
      rw [val,val] at d ⊢
      exact safe _ _ _ hij d
    · exact fun k => hij.ne (congrArg w (point_inj (z t) (Complex.ext d k)))
  · exact Or.inl d

private lemma semicircle (t : I) :
    -1 ≤ (halfExp t).re ∧ (halfExp t).re ≤ 1 ∧ 0 ≤ (halfExp t).im := by
  have a := abs_re_le_norm (halfExp t)
  rw [halfExp_norm,abs_le] at a
  refine ⟨a.1,a.2,?_⟩
  rw [halfExp,exp_ofReal_mul_I_im]
  exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg t.property.1 Real.pi_pos.le)
    (by simpa using mul_le_mul_of_nonneg_right t.property.2 Real.pi_pos.le)

abbrev s₁ : Perm := Equiv.swap 0 1
abbrev s₂ : Perm := Equiv.swap 1 2
abbrev s₃ : Perm := Equiv.swap 2 3

theorem one_draw {w : Perm} (a : w 0 < w 1) : Draw w 1 s₁ xiOne := by
  apply makeDraw w s₁ xiOnePath (fun t => ((1-halfExp t)/2,(1+halfExp t)/2,64,216))
    (by unfold halfExp; fun_prop) xiOne_formula
  · intro i; fin_cases i <;> norm_num [entries,halfExp,spots]
  · intro i; fin_cases i <;> norm_num [entries,halfExp,exp_pi_mul_I,spots,s₁,Equiv.swap_apply_def]
  intro t i j h e
  obtain ⟨l,r,u⟩ := semicircle t
  fin_cases i <;> fin_cases j <;> norm_num [entries,div_re,div_im] at e h ⊢ <;> first | exact (lt_asymm a h).elim | linarith

theorem two_draw {w : Perm} (a : w 1 < w 2) : Draw w 1 s₂ xiTwo := by
  apply makeDraw w s₂ xiTwoPath (fun t => (0,(65-63*halfExp t)/2,(65+63*halfExp t)/2,216))
    (by unfold halfExp; fun_prop) xiTwo_formula
  · intro i; fin_cases i <;> norm_num [entries,halfExp,spots]
  · intro i; fin_cases i <;> norm_num [entries,halfExp,exp_pi_mul_I,spots,s₂,Equiv.swap_apply_def] <;> rfl
  intro t i j h e
  obtain ⟨l,r,u⟩ := semicircle t
  fin_cases i <;> fin_cases j <;> norm_num [entries,div_re,div_im] at e h ⊢ <;> first | exact (lt_asymm a h).elim | linarith

theorem three_draw {w : Perm} (a : w 2 < w 3) : Draw w 1 s₃ xiThree := by
  apply makeDraw w s₃ artinPath (fun t => (0,1,140-76*halfExp t,140+76*halfExp t))
    (by unfold halfExp; fun_prop) artin_formula
  · intro i; fin_cases i <;> norm_num [entries,halfExp,spots]
  · intro i; fin_cases i <;> norm_num [entries,halfExp,exp_pi_mul_I,spots,s₃,Equiv.swap_apply_def] <;> rfl
  intro t i j h e
  obtain ⟨l,r,u⟩ := semicircle t
  fin_cases i <;> fin_cases j <;> norm_num [entries,div_re,div_im] at e h ⊢ <;> first | exact (lt_asymm a h).elim | linarith

lemma step {w : Perm} (f : Perm) {i j : Fin 4} {x : Four}
    (a : ∀ {v : Perm}, v i < v j → Draw v 1 (Equiv.swap i j) x)
    (h : w (f⁻¹ i) < w (f⁻¹ j)) : Draw w f (Equiv.swap i j*f) x := by
  simpa using (a (v := w*f⁻¹) h).reorderWith f

lemma first_braid : xiOne*xiTwo*xiOne = xiTwo*xiOne*xiTwo := by
  have h : Draw 1 1 (s₁*(s₂*s₁)) (xiOne*xiTwo*xiOne) :=
    ((step (w := 1) (s₂*s₁) one_draw (by decide)).mul
      (step s₁ two_draw (by decide))).mul (one_draw (by decide))
  have k : Draw 1 1 (s₂*(s₁*s₂)) (xiTwo*xiOne*xiTwo) :=
    ((step (w := 1) (s₁*s₂) two_draw (by decide)).mul
      (step s₂ one_draw (by decide))).mul (two_draw (by decide))
  rw [show s₁*(s₂*s₁) = s₂*(s₁*s₂) by ext i; fin_cases i <;> rfl] at h
  exact h.unique k

lemma last_braid : xiThree*xiTwo*xiThree = xiTwo*xiThree*xiTwo := by
  have h : Draw 1 1 (s₃*(s₂*s₃)) (xiThree*xiTwo*xiThree) :=
    ((step (w := 1) (s₂*s₃) three_draw (by decide)).mul
      (step s₃ two_draw (by decide))).mul (three_draw (by decide))
  have k : Draw 1 1 (s₂*(s₃*s₂)) (xiTwo*xiThree*xiTwo) :=
    ((step (w := 1) (s₃*s₂) two_draw (by decide)).mul
      (step s₂ three_draw (by decide))).mul (two_draw (by decide))
  rw [show s₃*(s₂*s₃) = s₂*(s₃*s₂) by ext i; fin_cases i <;> rfl] at h
  exact h.unique k

lemma far : xiOne*xiThree = xiThree*xiOne := by
  have h : Draw 1 1 (s₁*s₃) (xiOne*xiThree) :=
    (step (w := 1) s₃ one_draw (by decide)).mul (three_draw (by decide))
  have k : Draw 1 1 (s₃*s₁) (xiThree*xiOne) :=
    (step (w := 1) s₁ three_draw (by decide)).mul (one_draw (by decide))
  rw [show s₁*s₃ = s₃*s₁ by ext i; fin_cases i <;> rfl] at h
  exact h.unique k

#print axioms first_braid
#print axioms last_braid
#print axioms far
end
end Marin.Paths.Diagram

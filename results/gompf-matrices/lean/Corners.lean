import Transfer
namespace Gompf.Gram

variable {p u : M} {w : V} {a b c d f Y Z : Int}

theorem irreducible_vec (j : UnitDet p) (nw : w ≠ ⟨0,0,0⟩) :
    mv p w ≠ ⟨0,0,0⟩ := by
  intro eq
  have h := congrArg (mv (inverse p)) eq
  rw [←mvMul,invMul j,eyeV] at h
  exact nw (by simpa [mv,dot] using h)

theorem tp_product (p u : M) : tp (mul p u) = mul (tp u) (tp p) := by
  ext <;> simp only [tp,mul,mv,dot] <;> grind only

theorem sim_dual (s : Sim p u) (du : Dual p) : Dual u := by
  have tn : N p = N u := by unfold N; rw [simTrace s]
  obtain ⟨z,d,e⟩ := simRev s
  have h : UnitDet (tp z) := by unfold UnitDet; rw [det_tp]; exact d
  have k := congrArg tp e.symm
  rw [tp_product,tp_product] at k
  intro v nv
  have j := du _ (irreducible_vec h nv)
  rw [tn,valMul h k] at j
  exact j

theorem val_first (hd : 0 ≤ d) : value (S a b c d 0 f) e₁ = d := by
  simp [value,e₁,S,mv,dot,cross,mag]; omega

theorem s_moments (Y Z : Int) :
    dot e₁ (mv (tp (S a b c d 0 f)) ⟨0,Y,Z⟩) = Z ∧
    dot e₁ (mv (q (tp (S a b c d 0 f))) ⟨0,Y,Z⟩) = d*Y-c*Z := by
  simp [S,e₁,mv,dot,tp,q,adj,cross]
  grind only

theorem s_val (h : CS (S a b c d 0 f)) (hd : 0 ≤ d) (Y Z : Int) :
    mag (F (c+f) (d*Y-c*Z) (-Z)) = d*value (tp (S a b c d 0 f)) ⟨0,Y,Z⟩ := by
  obtain ⟨i,j⟩ := normS.mp h
  unfold value
  rw [←mag_convert _ _ hd]
  congr 1
  simp only [F,S,tp,mv,dot,cross]
  have e := congrArg (fun l : Int => l*Z*Z*Z) i
  have r := congrArg (fun l : Int => l*Y*Z*Z*d) j
  have t := congrArg (fun l : Int => l*c*Z*Z*Z) j
  grind only

theorem divisible_corner (h : CS (S a b c d 0 f)) (Y Z : Int)
    (e : d*Y-c*Z = 0 ∨ -Z = 0 ∨ d*Y-c*Z = -Z) : d ∣ Z := by
  obtain ⟨i,j⟩ := normS.mp h
  have g := congrArg (fun l : Int => l*Z) i
  rcases e with e|e|e
  · refine ⟨a*Z-b*Y,?_⟩
    have t := congrArg (fun l : Int => l*b) e
    grind only
  · exact ⟨0,by grind only⟩
  · refine ⟨a*Z-c*(f-1)*Y,?_⟩
    have t := congrArg (fun l : Int => l*c*(f-1)) e
    have r := congrArg (fun l : Int => l*c*Z) j
    grind only

theorem cube_lower {k : Int} (h : 135 ≤ d) (i : d ∣ k) (p : k ≠ 0) :
    11999*d < mag (k*k*k) := by
  have l : d ≤ mag k := by
    apply Int.le_of_dvd (show 0 < mag k by have := mag_ne p; omega)
    by_cases m : 0 ≤ k
    · rw [mag_pos m]; exact i
    rw [show mag k = -k by unfold mag; omega]; exact Int.dvd_neg.mpr i
  rw [mag_mul,mag_mul]
  have b := triple_le (by omega) (by decide) (by decide) l (Int.le_trans h l) (Int.le_trans h l)
  grind only

theorem corners (hs : CS (S a b c d 0 f)) (hd : 135 ≤ d)
    (nz : (⟨0,Y,Z⟩ : V) ≠ ⟨0,0,0⟩)
    (e : mag (F (c+f) (d*Y-c*Z) (-Z)) ≤ 11999*d) :
    d*Y-c*Z ≠ 0 ∧ -Z ≠ 0 ∧ d*Y-c*Z ≠ -Z := by
  by_cases z : Z = 0
  · subst Z
    have p : Y ≠ 0 := by rintro rfl; contradiction
    have k := Int.mul_ne_zero (show d ≠ 0 by omega) p
    have x := cube_lower hd (Int.dvd_mul_right d Y) k
    simp [F] at e
    omega
  have s : -Z ≠ 0 := by omega
  have g (p : d*Y-c*Z = 0 ∨ d*Y-c*Z = -Z) : False := by
    have i := divisible_corner hs Y Z (by omega)
    have k := cube_lower hd (Int.dvd_neg.mpr i) s
    have j : F (c+f) (d*Y-c*Z) (-Z) = -((-Z)*(-Z)*(-Z)) := by
      unfold F
      rcases p with p|p <;> rw [p] <;> grind only
    rw [j] at e
    unfold mag at *; omega
  exact ⟨fun l => g (.inl l),s,fun l => g (.inr l)⟩

theorem balanced_small (h : CS (S a b c d 0 f)) (hd : 0 ≤ d) (dn : d ≤ 2*(c+f))
    (hn : 30000 < c+f) (nw : w ≠ ⟨0,0,0⟩) (small : value (tp (S a b c d 0 f)) w ≤ 11999) :
    ∃ Y Z, (⟨0,Y,Z⟩ : V) ≠ ⟨0,0,0⟩ ∧
      mag (F (c+f) (d*Y-c*Z) (-Z)) ≤ 11999*d ∧
      25*biggest (d*Y-c*Z) (-Z) (d*Y-c*Z - -Z) ≤ 2*(c+f) := by
  have ht : tr (tp (S a b c d 0 f)) = c+f := by simp [tr,tp,S]
  have u := cs_tp h
  have i : 30000 ≤ tr (tp (S a b c d 0 f)) := by omega
  obtain ⟨g,hg,B⟩ := exists_balanced e₁ w u i
  rw [←valMul hg.1 hg.2 w] at small
  have k := irreducible_vec hg.1 nw
  have D := gram_value e₁ (mv g w) u i
  rw [trans,val_first hd,ht] at D
  unfold Balanced at B
  rw [ht] at B
  have r := triple_le (by omega) (by omega) hd (show c+f-1 ≤ c+f by omega)
    (show c+f-1 ≤ c+f by omega) dn
  have m := Int.mul_le_mul r small (mag_ge _)
    (Int.mul_nonneg (sq_nn (c+f)) (show 0 ≤ 2*(c+f) by omega))
  obtain ⟨zero,cap⟩ := B.moments (by rw [D]; grind only)
  have sum := B.sum
  generalize mv g w = v at zero cap k small sum
  obtain ⟨x,Y,Z⟩ := v
  simp [e₁,dot] at zero
  subst x
  obtain ⟨p,q₁⟩ := s_moments (a:=a) (b:=b) (c:=c) (d:=d) (f:=f) Y Z
  rw [p,q₁,show dot e₁ ⟨0,Y,Z⟩ = 0 by simp [e₁,dot],Int.mul_zero] at sum
  rw [p,q₁] at cap
  refine ⟨Y,Z,k,?_,?_⟩
  · rw [s_val h hd]
    have e := Int.mul_le_mul_of_nonneg_left small hd
    grind only
  · unfold biggest mag at *
    omega
end Gompf.Gram

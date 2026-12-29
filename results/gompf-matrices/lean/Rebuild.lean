import Pick
namespace Gompf.Gram
variable {a b t y P Q R k : Int} {f : Flag}

theorem at_second (a b c d t : Int) : Eig (S a b c d 0 t) e₂ d c := by
  intro w
  exact ⟨w.z,by simp [e₂,dot,mv,S]; grind only⟩

theorem complete_r (h : CS (S a b f.r f.d 0 t))
    (hr : f.d ∣ (1-f.r)*R-y) (x z : Int) :
    ∃ l, dot e₂ (mv (r (S a b f.r f.d 0 t)) ⟨x,y,z⟩) = R + f.d*l := by
  obtain ⟨i,hi⟩ := hr
  obtain ⟨j,hj⟩ := eig_r h (at_second a b f.r f.d t) ⟨x,y,z⟩
  rw [show dot e₂ ⟨x,y,z⟩ = y by simp [dot,e₂]] at hj
  obtain ⟨ha,hb⟩ := normS.mp h
  let m := dot e₂ (mv (r (S a b f.r f.d 0 t)) ⟨x,y,z⟩)
  have u : a*f.d + f.r*(t-1)*(1-f.r) = 1 := by grind only
  refine ⟨a*(m-R)+f.r*(t-1)*(j-i),?_⟩
  have e := congrArg (fun q => q*(m-R)) u
  have g := congrArg (fun q => f.r*(t-1)*q) hj
  have g₂ := congrArg (fun q => f.r*(t-1)*q) hi
  dsimp [m] at *
  grind only

theorem rebuild (h : CS (S a b f.r f.d 0 t)) (mk : Mark f) :
    ∃ v k, Minor (S a b f.r f.d 0 t) e₂ v (k*f.d) ∧
      1 ≤ mag (dot e₂ v*k) ∧ mag (dot e₂ v*k) ≤ 4 := by
  obtain ⟨y,P,Q,R,k,⟨⟨z,hz⟩,⟨j,hj⟩,hr,dis⟩,lo,hi⟩ := mk
  obtain ⟨ha,_⟩ := normS.mp h
  let x := a*Q-b*j
  have hx : f.d*x-b*y = Q := by
    have e := congrArg (· * Q) ha
    have g := congrArg (b * ·) hj
    dsimp [x] at *
    grind only
  obtain ⟨l,hl⟩ := complete_r h hr x z
  simp [dot,mv,r,scale,sc,adj,tp,cross,minusId,S,e₂] at hl
  have hp : f.r*y+f.d*z = P := by omega
  have hq : f.d*x + -b*y = Q := by grind only
  have hr₁ : -f.d*x + -(-(t-1)-b)*y + -f.d*(z+l) = R := by grind only
  have hr₂ : -f.d*(x+l) + -(-(t-1)-b)*y + -f.d*z = R := by grind only
  rcases dis with dis|dis|dis
  · refine ⟨⟨x,y,z+l⟩,k,?_,by simpa [dot,e₂] using And.intro lo hi⟩
    simp [Minor,dot,mv,q,r,scale,sc,adj,tp,cross,minusId,S,e₂]
    left; simp only [hq,hr₁]; exact dis
  · refine ⟨⟨x+l,y,z⟩,k,?_,by simpa [dot,e₂] using And.intro lo hi⟩
    simp [Minor,dot,mv,q,r,scale,sc,adj,tp,cross,minusId,S,e₂]
    right; left; simp only [hp,hr₂]; exact dis
  · refine ⟨⟨x,y,z⟩,k,?_,by simpa [dot,e₂] using And.intro lo hi⟩
    simp [Minor,dot,mv,q,r,scale,sc,adj,tp,cross,minusId,S,e₂]
    right; right; simp only [hp,hq]; exact dis


def threshold (n : Int) : Int := if n ≤ 30000 then 41*(n+165) else 1200000

def cutoff (n : Int) : Int :=
  if n < 200 then 900 else if n < 1000 then 500 else
  if n < 10000 then 300 else if n ≤ 30000 then 230 else 218

def MarkBound :=
  ∀ {n d e y P Q R i j k l : Int}, 70 ≤ n → 2*n-5 ≤ d →
  Divided n d e y P Q R i j k → Norms n d (threshold n) y P Q R →
  (l = i ∨ l = j ∨ l = k) → 1 ≤ mag (y*l) → mag (y*l) ≤ 4 →
  100*mag e ≤ cutoff n*n

variable {p : M} {v L : V}

theorem bounded (bound : MarkBound) (h : CS p) (hn : 70 ≤ tr p)
    (du : Dual p) (hd : 2*tr p-5 ≤ f.d)
    (vl : vol (tp p) L = f.d*f.d) (eg : Eig p L f.d f.r)
    (m : Minor p L v (k*f.d))
    (lo : 1 ≤ mag (dot L v*k)) (hi : mag (dot L v*k) ≤ 4) :
    100*value p v ≤ Limit p*N p := by
  have pos : 0 < f.d := by omega
  have nonzero : dot L v ≠ 0 := by intro eq; simp [eq,mag] at lo
  have eq : N p = tr p := by unfold N; omega
  have fl : Floor p (threshold (tr p)) := by
    intro w hw
    have g := du w hw
    rw [eq] at g
    unfold threshold; split <;> split at g <;> omega
  have sv : value (tp p) L = f.d*f.d := by
    change mag (vol (tp p) L) = _
    rw [vl]; unfold mag; have := Int.mul_nonneg (Int.le_of_lt pos) (Int.le_of_lt pos); omega
  have ns := norms h eg pos sv fl v nonzero
  obtain ⟨⟨i,hi'⟩,⟨j,hj⟩,⟨l,hl⟩⟩ := minors (f := f) ⟨eg v,eig_q h eg v,eig_r h eg v⟩
  rw [Int.mul_comm] at hi' hj hl
  change 100*mag (vol p v) ≤ cutoff (N p)*N p
  rw [eq]
  refine bound hn hd ⟨pos,sum L v p,hi'.symm,hj.symm,hl.symm,?_⟩ ns ?_ lo hi
  · have s := signed_moments h hn L v
    dsimp only at s
    rw [vl,hi',hj,hl] at s
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt (Int.mul_pos pos pos))
    grind only
  · unfold Minor at m
    dsimp only at m
    rw [hi',hj,hl] at m
    rcases m with h|h|h
    · exact .inl (Int.eq_of_mul_eq_mul_right (Int.ne_of_gt pos) h.symm)
    · exact .inr (.inl (Int.eq_of_mul_eq_mul_right (Int.ne_of_gt pos) h.symm))
    · exact .inr (.inr (Int.eq_of_mul_eq_mul_right (Int.ne_of_gt pos) h.symm))


theorem standard_witness (bound : MarkBound) (h : CS (S a b f.r f.d 0 t))
    (hn : 70 ≤ tr (S a b f.r f.d 0 t)) (du : Dual (S a b f.r f.d 0 t))
    (hd : 2*tr (S a b f.r f.d 0 t)-5 ≤ f.d) (mk : Mark f) :
    Witness (S a b f.r f.d 0 t) := by
  let p := S a b f.r f.d 0 t
  obtain ⟨v,k,m,lo,hi⟩ := rebuild h mk
  have vl : vol (tp p) e₂ = f.d*f.d := by simp [vol,normal,p,S,dot,cross,tp,mv,e₂]
  have sz := bounded bound h hn du hd vl (at_second _ _ _ _ _) m lo hi
  have pu : normal p e₁ = sc (-1) e₂ := by simp [normal,p,S,cross,mv,dot,sc,e₁,e₂]
  have pl : normal (tp p) e₂ = sc f.d e₁ := by simp [normal,p,S,tp,cross,mv,dot,sc,e₁,e₂]
  obtain ⟨B,c,eq⟩ := pick_start h pl (by omega) m
  exact reversal h hn du pu c (by rw [eq]; exact lo) (by rw [eq]; exact hi) sz

theorem Witness.sim {u : M} (s : Sim p u) (w : Witness p) : Witness u := by
  have trp := simTrace s
  have aux {g : Int} {f : Flag} (sm : Small p f g) : Small u f g := by
    refine ⟨simIndex s sm.1,sm.2.1,?_⟩
    have e : N u = N p := by unfold N; rw [trp]
    change _ ≤ cutoff (N u)*N u
    rw [e]; exact sm.2.2
  obtain ⟨f,⟨a,m⟩|⟨a,m⟩⟩ := w
  · exact ⟨f,.inl ⟨aux a,m⟩⟩
  · exact ⟨f,.inr ⟨aux a,by unfold ReverseThree at *; rw [← trp]; exact m⟩⟩

theorem reflect_twice (h : CS p) : reflect (reflect p) = p := by
  have eq : mul (minusId (reflect p)) p = reflect p := by
    have j : minusId (reflect p) = scale (-1) (r p) := by
      ext <;> simp [reflect,diff,minusId,scale,sc] <;> omega
    rw [j,scaleMul,← (cr h).2]
    have i : mul (minusId p) (r p) = scale (-1) eye := by
      rw [r,mulScale,mulAdj,h.2]; ext <;> simp [scale,sc]
    rw [mSub] at i
    generalize mul p (r p) = z at *
    cases z with | mk x y w =>
      cases x; cases y; cases w
      ext <;> simp only [reflect,diff,sub,minusId,scale,sc,eye,M.mk.injEq,V.mk.injEq] at * <;> omega
  have u : UnitDet (minusId (reflect p)) := .inl (refl_cs h).2
  have e := congrArg (mul (inverse (minusId (reflect p)))) ((refl_mul (refl_cs h)).trans eq.symm)
  rwa [← mulAssoc,invMul u,eyeMul,← mulAssoc,invMul u,eyeMul] at e


theorem Witness.mirror (h : CS p) (w : Witness p) : Witness (reflect p) := by
  obtain ⟨f,⟨a,m⟩|⟨a,m⟩⟩ := w
  · obtain ⟨s,u⟩ := partner h a.1
    exact ⟨s,.inl ⟨u.small h a,u.mark m⟩⟩
  · obtain ⟨s,u⟩ := partner h a.1
    exact ⟨s,.inr ⟨u.small h a,u.reverse h m⟩⟩

theorem high_witness (bound : MarkBound) (ha : Has p f) (hn : 70 ≤ tr p)
    (du : Dual p) (hd : h p ≤ f.d) (mk : Mark f) : Witness p := by
  have s := canonicalForm ha
  have e := simTrace s
  dsimp [canonical] at e
  apply Witness.sim (simRev s)
  apply standard_witness bound (simCS s ha.1) _ (sim_dual s du) _ mk
  · rw [← e]; exact hn
  · rw [← e]; unfold h N at hd; omega

theorem largeMark_of_bound (bound : MarkBound) (ha : Has p f) (hn : 70 ≤ N p)
    (du : Dual p) (hd : h p ≤ f.d) (mk : Mark f) : Witness p := by
  by_cases pos : 70 ≤ tr p
  · exact high_witness bound ha pos du hd mk
  · obtain ⟨s,m⟩ := partner ha.1 ha.2
    have hs : Has (reflect p) s := ⟨refl_cs ha.1,m.index ha.1 ha.2⟩
    have ht : 70 ≤ tr (reflect p) := by rw [refl_tr ha.1]; unfold N at hn; omega
    have he : h (reflect p) ≤ s.d := by rw [m.eq,h,refl_N ha.1]; exact hd
    have t := high_witness bound hs ht (refl_dual ha.1 du) he (m.mark mk)
    have w := t.mirror hs.1
    rwa [reflect_twice ha.1] at w

end Gompf.Gram

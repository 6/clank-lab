import Zero
namespace Gompf.Gram

variable {p : M}

theorem pairing (u v a b : V) :
    dot (cross u v) (cross a b) = dot a u*dot b v-dot a v*dot b u := by
  simp only [dot,cross]; grind only

theorem cross_push (h : CS p) (a b : V) :
    mv p (cross a b) = cross (mv (tp (q p)) a) (mv (tp (q p)) b) := by
  apply dotExt
  intro w
  have e := crossDot (tp (q p)) a b (mv (tp p) w)
  rw [det_tp,detq h,Int.one_mul,←mvMul (tp (q p)),←q_tp,qp (cs_tp h),eyeV] at e
  rw [←q_tp,e,dotSymm,dotSymm (cross a b),dotFlip]

theorem push (h : CS p) (L : V) :
    mv p (cross L (mv (tp p) L)) = cross (mv (tp (q p)) L) L := by
  rw [cross_push h,←mvMul,←q_tp,qp (cs_tp h),eyeV]

theorem K_push (h : CS p) (L w : V) :
    K (dot L w) (dot L (mv p w)) (dot L (mv (q p) w)) =
      dot (cross w (mv p w)) (mv p (cross L (mv (tp p) L))) := by
  rw [push h,pairing,dotFlip,dotFlip,←mvMul,qp h,eyeV]
  unfold K; grind only

theorem I_push (h : CS p) (L w : V) :
    I (dot L w) (dot L (mv (q p) w)) (dot L (mv (r p) w)) =
      dot (cross w (mv p w)) (mv p (mv p (cross L (mv (tp p) L)))) -
      dot (cross w (mv p w)) (mv p (cross L (mv (tp p) L))) := by
  rw [←K_push h,push h,cross_push h,pairing,dotFlip,dotFlip,dotFlip,dotFlip,dotFlip,dotFlip,
    ←mvMul (q p) p,qp h,eyeV,qq L w h]
  have e := sum L w p
  unfold K I u; grind only

theorem J_push (h : CS p) (L w : V) :
    J (dot L w) (dot L (mv p w)) (dot L (mv (r p) w)) =
      dot (cross w (mv p w)) (cross L (mv (tp p) L)) -
      dot (cross w (mv p w)) (mv p (cross L (mv (tp p) L))) := by
  rw [←K_push h,pairing,dotFlip,dotFlip,pp L w h]
  have e := sum L w p
  unfold K J t; grind only


theorem sc_mv (p : M) (x : Int) (u : V) : mv p (sc x u) = sc x (mv p u) := by
  ext <;> simp only [mv,sc,dot] <;> grind only

theorem dot_sc (a b : V) (x : Int) : dot a (sc x b) = x*dot a b := by
  rw [dotSymm,dotScale,dotSymm]

theorem incidence (h : CS p) (u w : V) (vu : 0 < value p u)
    (d : Degenerate p (cross u (mv p u)) w) :
    dot (cross u (mv p u)) w = 0 ∨ ∃ a, Commutes p a ∧ dot (cross w (mv p w)) (mv a u) = 0 := by
  have nz : -dot (cross u (mv p u)) (mv p (mv p u)) ≠ 0 := by
    unfold value mag at vu
    omega
  unfold Degenerate at d
  dsimp only at d
  rw [I_push h,J_push h,K_push h,reverse_cross] at d
  simp only [sc_mv,dot_sc] at d
  rcases d with y|i|j|k
  · exact .inl y
  · refine .inr ⟨mul (diff p) p,compose (dp h) (self h),?_⟩
    rw [mvMul,diff_apply]
    apply Int.eq_of_mul_eq_mul_left nz
    grind only
  · refine .inr ⟨diff p,dp h,?_⟩
    rw [diff_apply]
    apply Int.eq_of_mul_eq_mul_left nz
    grind only
  · refine .inr ⟨p,self h,?_⟩
    apply Int.eq_of_mul_eq_mul_left nz
    grind only


theorem span (p : M) {u w F : V} {g : Int} (pf : primitive F)
    (e : cross u (mv p u) = sc g F) (plane : dot (cross u (mv p u)) w = 0) :
    ∃ a b, sc g w = mv (lin a b p) u := by
  obtain ⟨z,hz⟩ := pf
  have g₀ : dot (cross u (mv p u)) z = g := by rw [e,dotScale,hz,Int.mul_one]
  refine ⟨dot (cross w (mv p u)) z,-dot (cross u w) z,?_⟩
  rw [lin_action,←g₀]
  generalize mv p u = v at *
  ext <;> simp only [dot,cross,sc] at *
  · have := congrArg (fun a => a*z.x) plane
    grind only
  · have := congrArg (fun a => a*z.y) plane
    grind only
  · have := congrArg (fun a => a*z.z) plane
    grind only

def SmallNorm (p : M) := ∀ a b, 2*mag (det (lin a b p)) < tr p →
  ∃ t U, Commutes p U ∧ lin a b p = scale t U

theorem signed_unit {v w : V} {g t : Int} (pv : primitive v) (pw : primitive w)
    (hg : 0 < g) (e : sc g w = sc t v) : w = v ∨ w = sc (-1) v := by
  obtain ⟨x,hx⟩ := pv
  have h := congrArg (fun s => dot s x) e
  rw [dotScale,dotScale,hx,Int.mul_one] at h
  have d : dot w x ∣ 1 := by
    obtain ⟨y,hy⟩ := pw
    have h₁ := congrArg (fun s => dot s y) e
    rw [dotScale,dotScale,hy,Int.mul_one,←h] at h₁
    refine ⟨dot v y,?_⟩
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hg)
    grind only
  rcases divOne d with m|m
  · left; apply dotExt; intro z
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hg)
    rw [←dotScale,e,dotScale,←h,m,Int.mul_one]
  · right; apply dotExt; intro z
    apply Int.eq_of_mul_eq_mul_left (Int.ne_of_gt hg)
    rw [←dotScale,e,dotScale,←h,m,dotScale,Int.mul_assoc]

theorem minus_comm {U : M} (h : Commutes p U) : Commutes p (scale (-1) U) := by
  refine ⟨?_,by rw [mulScale,scaleMul,h.2]⟩
  have e : det (scale (-1) U) = -det U := by simp only [det,dot,cross,sc,scale]; grind only
  unfold UnitDet
  rw [e]
  have t := h.1
  unfold UnitDet at t
  omega

theorem proportional (norm : SmallNorm p) {u w F : V} {g : Int}
    (pu : primitive u) (pw : primitive w) (pf : primitive F)
    (hg : 0 < g) (e : cross u (mv p u) = sc g F)
    (plane : dot (cross u (mv p u)) w = 0)
    (lo : 0 < value p u) (bound : 2*g*g*g*value p w < tr p*value p u) :
    ∃ U, Commutes p U ∧ w = mv U u := by
  obtain ⟨a,b,eq⟩ := span p pf e plane
  have t := congrArg (value p) eq
  rw [valueSc _ _ hg,valueMap _ (linComm (show mul p p = mul p p from rfl) a b)] at t
  have lt : 2*mag (det (lin a b p)) < tr p := by
    apply Int.lt_of_mul_lt_mul_right _ (Int.le_of_lt lo)
    grind only
  obtain ⟨z,U,hU,f⟩ := norm a b lt
  have mv_sc (i : Int) : mv (scale i U) u = sc i (mv U u) := by
    ext <;> simp only [mv,sc,scale,dot] <;> grind only
  rw [f,mv_sc] at eq
  rcases signed_unit (primitiveMul hU.1 pu) pw hg eq with m|m
  · exact ⟨U,hU,m⟩
  · exact ⟨_,minus_comm hU,by rw [mv_sc]; exact m⟩


theorem inv_comm {U : M} (h : Commutes p U) : Commutes p (inverse U) := by
  refine ⟨unitInv h.1,?_⟩
  have b := congrArg (fun D => mul (inverse U) (mul D (inverse U))) h.2
  change mul _ (mul (mul p _) _) = mul _ (mul (mul _ p) _) at b
  rw [mulAssoc,mulInv h.1,mulEye,←mulAssoc,←mulAssoc,invMul h.1,eyeMul] at b
  exact b.symm

theorem pull {U : M} {u v : V} (h : Commutes p U) (e : v = mv U u) :
    u = mv (inverse U) v := by rw [e,←mvMul,invMul h.1,eyeV]

theorem normal_pull {U : M} (h : Commutes p U) (u w : V) :
    dot (cross (mv U u) (mv p (mv U u))) (mv U w) =
      det U * dot (cross u (mv p u)) w := by
  rw [intertwine h.2,crossDot]

theorem unique_flag {U : M} {u F : V} {f s : Flag} {g : Int}
    (h : Commutes p U) (hg : 0 < g)
    (pu : primitive (cross u (mv p u))) (vu : value p u = f.d)
    (ef : Eig p (cross u (mv p u)) f.d f.r)
    (e : cross (mv U u) (mv p (mv U u)) = sc g F)
    (vw : value p (mv U u) = g*g*s.d)
    (es : Eig p F s.d s.r)
    (hf : 1 ≤ f.r ∧ f.r ≤ f.d) (hs : 1 ≤ s.r ∧ s.r ≤ s.d) :
    g = 1 ∧ s = f := by
  obtain ⟨x,hx⟩ := pu
  have t := normal_pull h u x
  rw [e,dotScale,hx,Int.mul_one] at t
  have one : g = 1 := by
    apply Int.eq_one_of_dvd_one (Int.le_of_lt hg)
    rcases h.1 with m|m
    · exact ⟨dot F (mv U x), t.trans m |>.symm⟩
    · exact ⟨-dot F (mv U x),by grind only⟩
  subst g
  rw [valMul h.1 h.2,vu,Int.one_mul,Int.one_mul] at vw
  have rs := es (mv U x)
  have v := normal_pull h u (mv p x)
  rw [intertwine h.2] at rs
  rw [e,dotScale,Int.one_mul] at v
  rw [Int.one_mul] at t
  rw [v,t,←vw] at rs
  have rf := ef x
  rw [hx,Int.mul_one] at rf
  obtain ⟨a,ha⟩ := rf
  obtain ⟨b,hb⟩ := rs
  have dv : f.d ∣ f.r-s.r := by
    rcases h.1 with m|m
    · exact ⟨b-a,by grind only⟩
    · exact ⟨-b-a,by grind only⟩
  have eq : f.r = s.r := by
    rcases Int.lt_trichotomy f.r s.r with a|a|a
    · have t := Int.le_of_dvd (by omega : 0 < -(f.r-s.r)) (Int.dvd_neg.mpr dv)
      omega
    · exact a
    · have t := Int.le_of_dvd (by omega : 0 < f.r-s.r) dv
      omega
  exact ⟨rfl,by cases f; cases s; simp_all⟩


theorem lower (dual : Dual p) (hn : 30000 < tr p) {w F : V} {g : Int}
    (pf : primitive F) (hg : g = 1 ∨ g = 3) (e : cross w (mv p w) = sc g F) :
    110 ≤ value p w := by
  have f : F ≠ ⟨0,0,0⟩ := by
    obtain ⟨x,hx⟩ := pf
    rintro rfl
    simp [dot] at hx
  have low := dual F f
  rw [ite_eq_right (by unfold N; omega)] at low
  have hi := reverse_value p w
  rw [e,valueSc _ _ (by omega : 0 < g)] at hi
  have b : 12000 ≤ value p w*value p w := by
    rcases hg with rfl|rfl <;> omega
  have a : 0 ≤ value p w := mag_ge _
  by_cases t : value p w < 110
  · have y := Int.mul_le_mul_of_nonneg_right (by omega : value p w ≤ 109) a
    omega
  omega

theorem pair_high (norm : SmallNorm p) {f s : Flag} {g : Int} (h : Has p f)
    (hn : 30000 < tr p) (dual : Dual p) (cap : f.d ≤ Gompf.h p)
    (no : ¬Mark f) (small : Small p s g) : g = 1 ∧ s = f := by
  obtain ⟨⟨sr,sd,w,F,pw,pF,ew,vw,es⟩,hg,he⟩ := small
  change cross w (mv p w) = sc g F at ew
  have height : N p = tr p := by unfold N; omega
  have limit : Limit p = 218 := by unfold Limit; rw [height]; repeat' first | split | omega
  rw [limit,height,←vw] at he
  obtain ⟨u,a,pu,pl,vu,ef,ha,deg⟩ := high_zero h hn cap no dual w he
  have ul := lower dual hn pl (.inl rfl) (show cross u (mv p u) =
     sc 1 (cross u (mv p u)) by ext <;> simp [sc])
  have wl := lower dual hn pF hg ew
  have au := valMul ha.1 ha.2 w
  have uw : ∃ U, Commutes p U ∧ w = mv U u := by
    rcases incidence h.1 u (mv a w) (by omega) deg with plane|⟨b,hb,plane⟩
    · have q := Int.mul_le_mul_of_nonneg_left ul (show 0 ≤ tr p by omega)
      obtain ⟨c,hc,eq⟩ := proportional norm pu (primitiveMul ha.1 pw) pl
        (by decide : 0 < (1 : Int)) (by ext <;> simp [sc]) plane (by omega) (by omega)
      exact ⟨_,compose (inv_comm ha) hc,by rw [mvMul,←eq,←mvMul,invMul ha.1,eyeV]⟩
    · let z := sc (det a) (mv (tp (inverse a)) F)
      have nz (x : V) : dot z (mv a x) = det a * dot F x := by
        unfold z
        rw [dotScale,dotFlip,←mvMul,invMul ha.1,eyeV]
      have pz : primitive z := by
        obtain ⟨x,hx⟩ := pF
        exact ⟨sc (det a) (mv a x),by
          rw [dot_sc,nz,hx]; rcases ha.1 with e|e <;> rw [e] <;> decide⟩
      have ez : cross (mv a w) (mv p (mv a w)) = sc g z := by
        apply dotExt; intro x
        obtain ⟨t,rfl⟩ : ∃ t, x = mv a t :=
          ⟨mv (inverse a) x,by rw [←mvMul,mulInv ha.1,eyeV]⟩
        rw [normal_pull ha,ew,dotScale,dotScale,nz]
        grind only
      have q := Int.mul_le_mul_of_nonneg_left wl (show 0 ≤ tr p by omega)
      unfold Gompf.h at cap
      rw [height] at cap
      have bound : 2*g*g*g*value p (mv b u) < tr p*value p (mv a w) := by
        rw [valMul hb.1 hb.2,au]
        rcases hg with rfl|rfl <;> omega
      obtain ⟨c,hc,eq⟩ := proportional norm (primitiveMul ha.1 pw) (primitiveMul hb.1 pu)
        pz (by omega) ez plane (by omega) bound
      refine ⟨_,compose (inv_comm ha) (compose (inv_comm hc) hb),?_⟩
      rw [mvMul,mvMul,eq,←mvMul (inverse c),invMul hc.1,eyeV,←mvMul,invMul ha.1,eyeV]
  obtain ⟨U,hU,rfl⟩ := uw
  exact unique_flag hU (by omega) pl vu ef ew vw es ⟨h.2.1,h.2.2.1⟩ ⟨sr,sd⟩

#print axioms pair_high

end Gompf.Gram

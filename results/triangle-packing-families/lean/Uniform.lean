import Walls

/-! The construction has a uniform linear threshold. All constants chosen
before c and m depend only on the allowed excess ε. -/
namespace TrianglePacking.Slit
noncomputable section

theorem floor_gap {ε : ℝ} (he : 0 < ε) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ x ∈ Set.Icc (-0.95*ε) (1.95*ε), γ ≤ ceiling ε x := by
  refine ⟨0.01*ε,by positivity,?_⟩
  intro x hx
  have h : |x-ε/2| ≤ 1.45*ε := abs_le.mpr ⟨by linarith [hx.1],by linarith [hx.2]⟩
  have hs : v (x-ε/2) ≤ ε*H-0.01*ε := by
    apply (v_le _).trans
    rw [div_le_iff₀ (by positivity : 0 < √3),show √3 = 2*H by unfold H; ring]
    have hh : H ≤ 1 := by nlinarith [height_sq]
    nlinarith [congrArg (fun t => t*ε) height_sq]
  unfold ceiling
  linarith

theorem layout {ε : ℝ} (he : 0 < ε) (he' : ε < 0.1) :
    ∃ L R : ℤ, 1 ≤ L ∧ 1 ≤ R ∧ ∀ c : ℕ, 1 ≤ c →
      ∃ (f : Site → Point) (p : Patch (slab f (-1) (ε/2) (ε*H) (10*(R*c))) c),
      Span (fun _ => 0) (ceiling ε) 0 (ε,0) (10*(R*c)) (L*(10*(R*c))) f ∧
      p.Box (R*c) := by
  let a := -0.95*ε
  let b := 1.95*ε
  let s : Point := (a,0)
  let t : Point := (b,0)
  obtain ⟨γ,hγ,hg⟩ := floor_gap he
  have hab : a ≤ 0 := by unfold a; linarith
  have hb : ε ≤ b := by unfold b; linarith
  have ha' : -1 ≤ a := by unfold a; linarith
  have hb' : b ≤ 1 := by unfold b; linarith
  have hgap (x : ℝ) (hx : x ∈ Set.Icc a b) : γ ≤ ceiling ε x-0 := by
    rw [sub_zero]
    exact hg _ hx
  have lip (x y : ℝ) : |(0 : ℝ)-0| ≤ |x-y| := by simp
  have left : Bridge (fun _ => 0) (ceiling ε) 0 s :=
    Bridge.connect hab ha' (by norm_num) hγ
      (fun x h => hgap x ⟨h.1,by linarith [h.2]⟩) lip
  have right : Bridge (fun _ => 0) (ceiling ε) t (ε,0) :=
    Bridge.connect hb (by linarith) hb' hγ
      (fun x h => hgap x ⟨by linarith [h.1],h.2⟩) lip
  have hs : zone (fun _ => 0) (ceiling ε) s :=
    ⟨abs_le.mpr ⟨ha',by change a ≤ 1; linarith⟩,le_rfl,
      hγ.le.trans (hg a ⟨le_rfl,by change a ≤ b; linarith⟩)⟩
  have ht : zone (fun _ => 0) (ceiling ε) t :=
    ⟨abs_le.mpr ⟨by change -1 ≤ b; linarith,hb'⟩,le_rfl,
      hγ.le.trans (hg b ⟨by change a ≤ b; linarith,le_rfl⟩)⟩
  let d := turn true (t-s)
  have hd : d = (2.9*ε/2,H*(2.9*ε)) := by
    ext <;> simp only [d,t,s,a,b,turn,cosTurn,↓reduceIte,Prod.fst_sub,Prod.snd_sub] <;> ring
  have hp : 0 < d.2 := by
    rw [hd]
    dsimp
    have : 0 < H := by linarith [height_lb]
    positivity
  have hx : |d.1| < √3*d.2 := by
    rw [hd,show √3 = 2*H by unfold H; ring]
    dsimp
    rw [abs_of_pos (by positivity)]
    nlinarith [congrArg (fun x => x*ε) height_sq]
  obtain ⟨p⟩ := seam_patch (s := s) (t := t) (b := true) (nest hp hx)
  obtain ⟨R,hr,hh⟩ := p.bounded
  obtain ⟨L,hl,hf⟩ := frame left right (seam_span (b := true) hs ht (cone_clear hx).le)
  refine ⟨L,8*R,hl,by omega,fun c hc => ?_⟩
  have hR : 1 ≤ 8*R*(c : ℤ) := by
    have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
    nlinarith
  obtain ⟨q,hq,_,_⟩ := copies p hr hh c
  obtain ⟨f,hf,heq⟩ := hf (10*(8*R*c)) (by omega)
  have hH : 0 < H := by linarith [height_lb]
  exact ⟨f,⟨q.A,q.B,q.card,q.apart,place q hR hq le_rfl (by norm_num)
    (mul_nonneg he.le hH.le) (fun a => (hf.ok a).1) heq⟩,hf,hq⟩

theorem uniform : UniformPacking := by
  intro ε he he'
  obtain ⟨L,R,hL,hR,h⟩ := layout he he'
  refine ⟨((2*L+12)*(10*R)).toNat,fun m c hc hm => ?_⟩
  obtain ⟨f,p,hf,hp⟩ := h c hc
  let K : ℤ := 10*(R*c)
  let W := L*K
  let J := W+5*K
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have hr : 1 ≤ R*(c : ℤ) := by nlinarith
  have hk : 1 ≤ K := by unfold K; omega
  have hw : 0 ≤ W := by unfold W; positivity
  have hm' : (2*L+12)*(10*R)*(c : ℤ) ≤ m := by
    have : 0 ≤ (2*L+12)*(10*R) := by positivity
    have hcast : (((2*L+12)*(10*R)).toNat : ℤ)*c ≤ (m : ℤ) := by exact_mod_cast hm
    rwa [Int.toNat_of_nonneg this] at hcast
  have hj : J+W+5*K ≤ m-1 := by
    have ha : 2*W+12*K ≤ m := by unfold W K; linarith
    unfold J
    omega
  have hH : 0 < H := by linarith [height_lb]
  have hs := hf.slab_sep (z := -1) (τ := ε/2) (P := ε*H) hk
    (fun x => by linarith [(v_bounds x).2.1]) (fun _ => le_rfl)
    (by linarith [(v_bounds (ε/2)).2.1, mul_pos he hH])
  refine p.fits (m := m) (J := J) (K := K) ?_ hs ?_ (slab_walls he he' hk le_rfl hj hf)
  · intro a ha
    obtain ⟨h1,h2⟩ := hp.1 _ ha
    rw [abs_le] at h1 h2
    rw [mem_region]
    have : 5*K ≤ J := by unfold J; omega
    have : K = 10*(R*c) := rfl
    omega
  · intro x hx
    exact box_walls he le_rfl hr (by unfold J; omega) (by omega) x (hp.2 _ hx)

end
end TrianglePacking.Slit

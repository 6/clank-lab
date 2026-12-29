import OlerFaces

/-! General position is dense, since each forbidden equality is the
vanishing of a nonzero polynomial on the space of configurations. -/
namespace TrianglePacking.Oler
noncomputable section
open scoped Classical
open Set Filter Topology

variable {I : Type} [Fintype I]

@[local fun_prop] private theorem first (i : I) (x : I → Pt) :
    AnalyticAt ℝ (fun p : I → Pt => (p i).1) x :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
    (ContinuousLinearMap.proj (φ := fun _ : I => Pt) (R := ℝ) i)).analyticAt x

@[local fun_prop] private theorem second (i : I) (x : I → Pt) :
    AnalyticAt ℝ (fun p : I → Pt => (p i).2) x :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (ContinuousLinearMap.proj (φ := fun _ : I => Pt) (R := ℝ) i)).analyticAt x

def Typical (P : (I → Pt) → Prop) := IsOpen {p | P p} ∧ Dense {p | P p}

theorem Typical.all {J : Type} [Finite J] {P : (I → Pt) → J → Prop}
    (hp : ∀ j, Typical (fun p => P p j)) : Typical (fun p => ∀ j, P p j) := by
  unfold Typical
  rw [Set.ofPred_forall]
  exact ⟨isOpen_iInter_of_finite (fun i => (hp i).1),
    dense_iInter_of_isOpen (fun i => (hp i).1) (fun i => (hp i).2)⟩

omit [Fintype I] in
theorem Typical.and {P Q : (I → Pt) → Prop} (h : Typical P) (k : Typical Q) :
    Typical (fun p => P p ∧ Q p) :=
  ⟨h.1.inter k.1,h.2.inter_of_isOpen_left k.2 h.1⟩

omit [Fintype I] in
theorem Typical.imp {P : (I → Pt) → Prop} {h : Prop} (k : h → Typical P) :
    Typical (fun p => h → P p) := by
  by_cases hh : h
  · simpa [hh] using k hh
  · simp [Typical,hh]

theorem typical_ne {f : (I → Pt) → ℝ} (ha : AnalyticOnNhd ℝ f Set.univ)
    (q : I → Pt) (hq : f q ≠ 0) : Typical (fun p => f p ≠ 0) := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (ha x trivial).continuousAt
  refine ⟨isOpen_ne_fun hc continuous_const, dense_iff_inter_open.mpr ?_⟩
  rintro U hu ⟨x,hx⟩
  by_contra hn
  have he : f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [hu.mem_nhds hx] with y hy
    by_contra hh
    exact hn ⟨y,hy,hh⟩
  have hz := ha.eq_of_eventuallyEq (g := fun _ => 0) (by intro z _; fun_prop) he
  exact hq (congrFun hz q)

theorem generic_dense : Dense {p : I → Pt | Generic p} := by
  have h1 : Typical (fun p : I → Pt => ∀ i j, i ≠ j → (p i).1 ≠ (p j).1) := by
    apply Typical.all
    intro i
    apply Typical.all
    intro j
    apply Typical.imp
    intro hn
    suffices Typical (fun p : I → Pt => (p i).1 - (p j).1 ≠ 0) by simpa only [sub_ne_zero] using this
    apply typical_ne (q := fun a => if a = i then (1,0) else (0,0))
    · intro x _
      fun_prop
    · norm_num [hn.symm]
  have h2 : Typical (fun p : I → Pt => ∀ a b c, a ≠ b → a ≠ c → b ≠ c →
      area (p a) (p b) (p c) ≠ 0) := by
    apply Typical.all
    intro a
    apply Typical.all
    intro b
    apply Typical.all
    intro c
    apply Typical.imp
    intro hab
    apply Typical.imp
    intro hac
    apply Typical.imp
    intro hbc
    apply typical_ne (q := fun i => if i = b then (1,0) else if i = c then (0,1) else (0,0))
    · intro x _
      unfold area
      fun_prop
    · norm_num [hab,hac,hbc.symm,area]
  have h3 : Typical (fun p : I → Pt => ∀ a b c d, a ≠ b → a ≠ c → a ≠ d → b ≠ c →
      b ≠ d → c ≠ d → inc (p a) (p b) (p c) (p d) ≠ 0) := by
    apply Typical.all
    intro a
    apply Typical.all
    intro b
    apply Typical.all
    intro c
    apply Typical.all
    intro d
    apply Typical.imp
    intro hab
    apply Typical.imp
    intro hac
    apply Typical.imp
    intro had
    apply Typical.imp
    intro hbc
    apply Typical.imp
    intro hbd
    apply Typical.imp
    intro hcd
    apply typical_ne (q := fun i => if i = b then (1,0) else if i = c then (0,1)
      else if i = d then (1,1) else (0,0))
    · intro x _
      unfold inc dot sq area
      fun_prop
    · norm_num [hab,hac,had,hbc.symm,hbd.symm,hcd.symm,inc,dot,sq,area]
  exact (h1.and (h2.and h3)).2.mono (fun _ h => ⟨h.1,h.2.1,h.2.2⟩)

end
end TrianglePacking.Oler

import Lifts

namespace FieldGap

variable {F R D X K E I J : Type} [Fintype D] [Fintype X] [Fintype K] [Fintype E]
  [Fintype I] [Fintype J] [Field F] [LinearOrder F] [IsStrictOrderedRing F]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Validity on a normalized slice, with an attained zero, yields homogeneous
nonnegative multipliers for its bounding rows and the normalization row. -/
private theorem slice_certificate {T : Type} [Fintype T] (a : T → D → F)
    (d b : D → F) (y₀ : D → F) (base : dot d y₀ = 1)
    (feas : ∀ t, 0 ≤ dot (a t) y₀) (tight : dot b y₀ = 0)
    (valid : ∀ y, dot d y = 1 → (∀ t, 0 ≤ dot (a t) y) → 0 ≤ dot b y) :
    ∃ u : Option T → F, (∀ t, 0 ≤ u t) ∧
      ∀ y : D → F, dot b y = u none * dot d y + ∑ t, u (some t) * dot (a t) y := by
  let rows : Option T → D → F := fun t => t.elim d a
  have dual : ∀ y, (∀ t, 0 ≤ dot (rows t) y) → 0 ≤ dot b y := by
    intro y hy
    have dn : 0 ≤ dot d y := hy none
    have an (t) : 0 ≤ dot (a t) y := hy (some t)
    rcases dn.eq_or_lt with dz | dp
    · have hv := valid (fun h => y h + y₀ h) (by rw [dot_add,←dz,base,zero_add])
        (fun t => by rw [dot_add]; exact add_nonneg (an t) (feas t))
      simpa [dot_add,tight] using hv
    · have hv := valid (fun h => (dot d y)⁻¹ * y h)
        (by rw [dot_scale,inv_mul_cancel₀ dp.ne'])
        (fun t => by rw [dot_scale]; exact mul_nonneg (inv_nonneg.mpr dp.le) (an t))
      rw [dot_scale] at hv
      exact nonneg_of_mul_nonneg_right hv (inv_pos.mpr dp)
  obtain ⟨u,hu,coef⟩ := cone_dual rows b dual
  refine ⟨u,hu,fun y => ?_⟩
  have ev := evaluate_combination (RingHom.id F) rows u y
  rw [← funext coef] at ev
  simpa [Fintype.sum_option, rows, eval_identity] using ev

/-- Any extension with coefficients in F, K inequalities and free equations
which projects onto the polytope supplies an F-factorization of its slack.
Points of the extension and its projection are taken over R. b are the pulled
back target facet forms. Homogeneous coordinates make the projection linear. -/
theorem extension_gives_factor (φ : F →+* R) (mono : StrictMono φ)
    (d : D → F) (g : K → D → F) (e : E → D → F) (b : I → D → F) (S : I → J → F)
    (lifts : ∀ j, ∃ x : D → R, evalOver φ d x = 1 ∧ (∀ k, 0 ≤ evalOver φ (g k) x) ∧
      (∀ a, evalOver φ (e a) x = 0) ∧ ∀ i, evalOver φ (b i) x = φ (S i j))
    (valid : ∀ (x : D → R), evalOver φ d x = 1 → (∀ k, 0 ≤ evalOver φ (g k) x) →
      (∀ a, evalOver φ (e a) x = 0) → ∀ i, 0 ≤ evalOver φ (b i) x)
    (tight : ∀ i, ∃ j, S i j = 0) : HasSize S (Fintype.card K) := by
  classical
  have base_lifts (j : J) : ∃ y : D → F, dot d y = 1 ∧ (∀ k, 0 ≤ dot (g k) y) ∧
      (∀ a, dot (e a) y = 0) ∧ ∀ i, dot (b i) y = S i j := by
    obtain ⟨x,n,gx,ex,bx⟩ := lifts j
    exact lift_values φ mono d g e b (fun i => S i j) x n gx ex bx
  choose y yn yg ye yb using base_lifts
  let rows := SystemRows g e
  have base_feas (j) : ∀ t, 0 ≤ dot (rows t) (y j) :=
    (system_iff (RingHom.id F) g e _).mpr ⟨yg j,ye j⟩
  have validF (i) (t : D → F) (nt : dot d t = 1) (ft : ∀ k, 0 ≤ dot (rows k) t) :
      0 ≤ dot (b i) t := by
    obtain ⟨gg,ee⟩ := (system_iff (RingHom.id F) g e t).mp ft
    have v := valid (fun h => φ (t h)) (by rw [eval_mapped,nt,map_one])
      (fun k => by rw [eval_mapped]; simpa using mono.monotone (gg k))
      (fun a => by rw [eval_mapped, show dot (e a) t = 0 from ee a, map_zero]) i
    rw [eval_mapped, ← map_zero φ] at v
    exact mono.le_iff_le.mp v
  have cert (i : I) : ∃ u : Option (K ⊕ E × Bool) → F, (∀ t, 0 ≤ u t) ∧
      ∀ y : D → F, dot (b i) y = u none * dot d y + ∑ t, u (some t) * dot (rows t) y := by
    obtain ⟨j,hj⟩ := tight i
    exact slice_certificate rows d (b i) (y j) (yn j) (base_feas j) ((yb j i).trans hj) (validF i)
  choose u un eq using cert
  have eval (i : I) (j : J) :
      S i j = u i none + ∑ k, u i (some (.inl k)) * dot (g k) (y j) := by
    have hz (p : E × Bool) : dot (rows (.inr p)) (y j) = 0 := by
      rcases p with ⟨a,_|_⟩
      · have hh := eval_neg (RingHom.id F) (e a) (y j)
        simpa [rows,SystemRows,eval_identity,ye] using hh
      · exact ye j a
    have he := eq i (y j)
    rw [yb,yn,mul_one,Fintype.sum_sum_type] at he
    simp only [hz,mul_zero,Finset.sum_const_zero,add_zero] at he
    exact he
  have constant_zero (i : I) : u i none = 0 := by
    obtain ⟨j,hj⟩ := tight i
    have nn := Finset.sum_nonneg (s := (Finset.univ : Finset K))
      (fun k _ => mul_nonneg (un i (some (.inl k))) (yg j k))
    have h := eval i j
    rw [hj] at h
    linarith [un i none]
  refine ⟨K,.univ,rfl,⟨⟨fun i k => u i (some (.inl k)), fun k j => dot (g k) (y j),
    fun i k => un i _,fun k j => yg j k,?_⟩⟩⟩
  intro i j
  simpa [constant_zero] using eval i j

/-- The actual lifted system has one nonnegativity inequality per generator.
Its equations are target slack = U z, within the target's affine hull.
The H/V presentation supplies convex coefficients over the solution field. -/
theorem factor_gives_extension {s : Finset K} (φ : F →+* R) (mono : StrictMono φ)
    (a : I → X → F) (v : J → X → F)
    (f : Factor (fun i j => dot (a i) (v j)) s) (x : X → R)
    (conv : (∀ i, 0 ≤ evalOver φ (a i) x) →
      ∃ weights : J → R, (∀ j, 0 ≤ weights j) ∧ (∑ j, weights j) = 1 ∧
        ∀ h, x h = ∑ j, weights j * φ (v j h)) :
    (∀ i, 0 ≤ evalOver φ (a i) x) ↔
      ∃ z : K → R, (∀ k ∈ s, 0 ≤ z k) ∧
        ∀ i, evalOver φ (a i) x = ∑ k ∈ s, φ (f.left i k) * z k := by
  constructor
  · intro hx
    obtain ⟨c,hc,_,repr⟩ := conv hx
    refine ⟨fun k => ∑ j, c j * φ (f.right k j),
      fun k _ => Finset.sum_nonneg (fun j _ => mul_nonneg (hc j)
        (by simpa using mono.monotone (f.right_nn k j))),fun i => ?_⟩
    calc
      evalOver φ (a i) x = ∑ j, c j * φ (dot (a i) (v j)) := by
        simp only [evalOver,dot]
        simp_rw [repr,Finset.mul_sum,map_sum,map_mul,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        apply Finset.sum_congr rfl; intro h _
        ac_rfl
      _ = ∑ k ∈ s, φ (f.left i k) * ∑ j, c j * φ (f.right k j) := by
        simp_rw [f.eval i,map_sum,map_mul,Finset.mul_sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro k _
        apply Finset.sum_congr rfl; intro j _
        ac_rfl
  · rintro ⟨z,hz,eq⟩ i
    rw [eq]
    exact Finset.sum_nonneg (fun k hk => mul_nonneg
      (by simpa using mono.monotone (f.left_nn i k)) (hz k hk))

end FieldGap

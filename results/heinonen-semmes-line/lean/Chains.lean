import Reduction

open MeasureTheory Metric
open scoped BigOperators

namespace LineCase
universe u

variable {X : Type u} [MetricSpace X]

private inductive Linked (h : ℝ) (x : X) : X → Prop
  | refl : Linked h x x
  | step {y z : X} : Linked h x y → dist y z ≤ h → Linked h x z

private theorem linked_mono {h k : ℝ} (hk : h ≤ k) {x y : X}
    (l : Linked h x y) : Linked k x y := by
  induction l with
  | refl => exact .refl
  | step _ hy ih => exact ih.step (hy.trans hk)

private theorem linked_trans {h : ℝ} {x y z : X}
    (l : Linked h x y) (m : Linked h y z) : Linked h x z := by
  induction m with
  | refl => exact l
  | step _ hy ih => exact ih.step hy

private theorem linked_symm {h : ℝ} {x y : X} (l : Linked h x y) : Linked h y x := by
  induction l with
  | refl => exact .refl
  | step _ hy ih =>
    exact linked_trans (Linked.refl.step (by rwa [dist_comm])) ih

/-- A chain reaching a positive radius visits its first shell of width one step. -/
private theorem passage {h t : ℝ} {x y : X} (l : Linked h x y)
    (ht : 0 < t) (hy : t ≤ dist y x) :
    ∃ z, t ≤ dist z x ∧ dist z x < t + h := by
  induction l with
  | refl => simp at hy; linarith
  | @step a b lab hab ih =>
    by_cases ha : t ≤ dist a x
    · exact ih ha
    · refine ⟨b, hy, ?_⟩
      have hd := dist_triangle b a x
      rw [dist_comm b a] at hd
      linarith

private theorem packing_constant {A q : ℝ} (hA : 0 < A) (hq : q < 1) :
    ∃ N : ℕ, 0 < N ∧ A * A * (6 : ℝ)^q < (N : ℝ)^(1-q) := by
  let W := A * A * (6 : ℝ)^q
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hr : 0 < 1 - q := sub_pos.mpr hq
  obtain ⟨N, hN⟩ := exists_nat_gt (W ^ (1-q)⁻¹)
  have hn : 0 < (N : ℝ) := (Real.rpow_nonneg hW _).trans_lt hN
  refine ⟨N, by exact_mod_cast hn, ?_⟩
  have h := Real.rpow_lt_rpow (Real.rpow_nonneg hW _) hN hr
  rwa [Real.rpow_inv_rpow hW hr.ne'] at h

/-- Growth of exponent less than one uniformly bounds the diameter of chains. -/
private theorem chain_diameter [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {q : ℝ} (hq : q < 1) (hg : Growth μ q) :
    ∃ K : ℝ, 0 < K ∧ ∀ ⦃h : ℝ⦄, 0 < h →
      ∀ ⦃x y : X⦄, Linked h x y → dist x y ≤ K * h := by
  classical
  obtain ⟨A, hA, growth⟩ := hg
  have ha : 0 < A := by linarith
  obtain ⟨N, hN, hconst⟩ := packing_constant ha hq
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  refine ⟨3 * (N : ℝ), by positivity, ?_⟩
  intro h hh x y l
  by_contra! hfar
  -- The endpoints witness that the enclosing ball is below the ambient diameter.
  have diam : ∃ a b : X, (3 * (N : ℝ)) * h < dist a b := ⟨x, y, hfar⟩
  have shell (i : Fin N) :
      ∃ z, (2 * (i.val : ℝ) + 1) * h ≤ dist z x ∧
        dist z x < (2 * (i.val : ℝ) + 1) * h + h := by
    have hi : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
    apply passage l (by positivity)
    rw [dist_comm y x]
    nlinarith
  choose z hlo hhi using shell
  have sep (i j : Fin N) (hij : i < j) : h ≤ dist (z i) (z j) := by
    have hij' : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
    have ht := dist_triangle (z j) (z i) x
    rw [dist_comm (z j) (z i)] at ht
    nlinarith [hlo j, hhi i]
  let B := fun i : Fin N => ball (z i) (h/2)
  have dis : Pairwise (fun i j => Disjoint (B i) (B j)) := by
    intro i j hij
    have hd : h ≤ dist (z i) (z j) := by
      rcases lt_or_gt_of_ne hij with lt | gt
      · exact sep i j lt
      · rw [dist_comm]
        exact sep j i gt
    refine Set.disjoint_left.mpr ?_
    intro w hi hj
    have hwi : dist w (z i) < h/2 := hi
    have hwj : dist w (z j) < h/2 := hj
    have ht := dist_triangle (z i) w (z j)
    rw [dist_comm (z i) w] at ht
    linarith
  have inside : (⋃ i, B i) ⊆ ball x ((3 * (N : ℝ)) * h) := by
    intro w hw
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hw
    have hwi : dist w (z i) < h/2 := hi
    have hiN : (i.val : ℝ) + 1 ≤ N := by exact_mod_cast i.isLt
    have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact mem_ball.mpr (by nlinarith [dist_triangle w (z i) x, hhi i])
  have hd' : ∃ a b : X, h/2 < dist a b := by
    refine ⟨x, y, ?_⟩
    have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    nlinarith
  have mass : ENNReal.ofReal ((N : ℝ) * ((h/2)^q / A)) ≤
      ENNReal.ofReal (A * ((3 * (N : ℝ)) * h)^q) := by
    have low (i : Fin N) := (growth (z i) (h/2) (by positivity) hd').1
    have sup := (growth x _ (by positivity) diam).2
    calc
      _ = ∑ i : Fin N, ENNReal.ofReal ((h/2)^q / A) := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
        simp [nsmul_eq_mul]
      _ ≤ ∑ i : Fin N, μ (B i) := Finset.sum_le_sum fun i _ => low i
      _ = μ (⋃ i, B i) := by
        rw [measure_iUnion dis (fun _ => isOpen_ball.measurableSet), tsum_fintype]
      _ ≤ μ (ball x ((3 * (N : ℝ)) * h)) := measure_mono inside
      _ ≤ _ := sup
  have mass' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp mass
  have hrw : (3 * (N : ℝ)) * h = (6 * (N : ℝ)) * (h/2) := by ring
  rw [hrw, Real.mul_rpow (by positivity : 0 ≤ 6 * (N : ℝ)) (by positivity),
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 6) hn.le] at mass'
  have hp : 0 < (h/2)^q := by positivity
  have hmass : (N : ℝ) ≤ A * A * (6 : ℝ)^q * (N : ℝ)^q := by
    apply (mul_le_mul_iff_right₀ hp).mp
    have hm := mul_le_mul_of_nonneg_left mass' ha.le
    calc
      _ = A * ((N : ℝ) * ((h/2)^q / A)) := by field_simp
      _ ≤ _ := hm
      _ = _ := by ring
  have heq : (N : ℝ) = (N : ℝ)^(1-q) * (N : ℝ)^q := by
    rw [← Real.rpow_add hn, sub_add_cancel, Real.rpow_one]
  exact ((mul_lt_mul_of_pos_right hconst (by positivity : 0 < (N : ℝ)^q)).not_ge)
    (hmass.trans_eq' heq)

/-- A regular map supplies a uniform packing bound at every scale. -/
private theorem regular_packing {f : X → ℝ} (hf : Regular f) (R : ℝ) :
    ∃ P : ℕ, ∀ (x : X) (h : ℝ), 0 < h → ∀ U : Finset X,
      (∀ y ∈ U, dist y x ≤ R * h) →
      (∀ y ∈ U, ∀ z ∈ U, y ≠ z → h ≤ dist y z) → U.card ≤ P := by
  classical
  obtain ⟨C, M, hC, lip, cover⟩ := hf
  have hc : 0 < C := by linarith
  let ε : ℝ := 1 / (3 * C)
  have he : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨E, hE⟩ := (isCompact_closedBall (0 : ℝ) (C * R)).elim_finite_subcover
    (fun e : ℝ => ball e ε) (fun _ => isOpen_ball) (by
      intro t _
      exact Set.mem_iUnion.mpr ⟨t, mem_ball_self he⟩)
  refine ⟨E.card * M, ?_⟩
  intro x h hh U close sep
  choose S hS hcover using fun e : ℝ => cover (f x + e*h) (ε*h) (mul_pos he hh)
  let V := E.biUnion S
  have hit (y : X) (hy : y ∈ U) : ∃ z ∈ V, dist y z < h / 3 := by
    let t := (f y - f x) / h
    have ht : t ∈ closedBall (0 : ℝ) (C * R) := by
      change dist t 0 ≤ C * R
      rw [Real.dist_eq, sub_zero, show t = (f y - f x) / h from rfl, abs_div, abs_of_pos hh,
        div_le_iff₀ hh, ← Real.dist_eq]
      exact (lip y x).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (close y hy) hc.le)
    obtain ⟨e, ht⟩ := Set.mem_iUnion.mp (hE ht)
    obtain ⟨heE, hte⟩ := Set.mem_iUnion.mp ht
    have hte' : dist t e < ε := hte
    rw [Real.dist_eq, abs_lt] at hte'
    have hlow := (lt_div_iff₀ hh).mp (show e - ε < t by linarith [hte'.1])
    have hhigh := (div_lt_iff₀ hh).mp (show t < e + ε by linarith [hte'.2])
    have hd : dist (f y) (f x + e*h) < ε*h := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> nlinarith
    obtain ⟨z, hz, hyz⟩ := hcover e y hd
    have hr : C * (ε * h) = h / 3 := by
      dsimp [ε]
      field_simp
    rw [hr] at hyz
    exact ⟨z, Finset.mem_biUnion.mpr ⟨e, heE, hz⟩, hyz⟩
  let pick := fun y => if hy : y ∈ U then (hit y hy).choose else y
  have pick_spec (y : X) (hy : y ∈ U) : pick y ∈ V ∧ dist y (pick y) < h / 3 := by
    simpa [pick, hy] using (hit y hy).choose_spec
  calc
    U.card ≤ V.card := by
      apply Finset.card_le_card_of_injOn pick (fun y hy => (pick_spec y hy).1)
      intro y hy z hz heq
      by_contra hne
      have hd := sep y hy z hz hne
      have dy := (pick_spec y hy).2
      have dz := (pick_spec z hz).2
      rw [← heq] at dz
      have ht := dist_triangle y (pick y) z
      rw [dist_comm (pick y) z] at ht
      linarith
    _ ≤ ∑ e ∈ E, (S e).card := Finset.card_biUnion_le
    _ ≤ ∑ _e ∈ E, M := Finset.sum_le_sum fun e _ => hS e
    _ = E.card * M := by simp


/-- Choose one representative in the sample for each ambient chain component. -/
private theorem representatives (S : Finset X) (h : ℝ) :
    ∃ r : X → X,
      (∀ x ∈ S, r x ∈ S ∧ Linked h x (r x)) ∧
      (∀ x ∈ S, ∀ y ∈ S, Linked h x y → r x = r y) := by
  classical
  let s : Setoid {x // x ∈ S} :=
    ⟨fun x y => Linked h x.val y.val,
      ⟨fun _ => .refl, linked_symm, linked_trans⟩⟩
  let r : X → X := fun x =>
    if hx : x ∈ S then (Quotient.mk s ⟨x, hx⟩).out.val else x
  refine ⟨r, ?_, ?_⟩
  · intro x hx
    rw [show r x = (Quotient.mk s ⟨x,hx⟩).out.val by simp [r, hx]]
    refine ⟨(Quotient.mk s ⟨x,hx⟩).out.property, ?_⟩
    exact linked_symm (Quotient.exact (Quotient.out_eq (Quotient.mk s ⟨x,hx⟩)))
  · intro x hx y hy l
    have heq : Quotient.mk s ⟨x, hx⟩ = Quotient.mk s ⟨y, hy⟩ := Quotient.sound l
    simpa [r, hx, hy] using congrArg (fun q : Quotient s => q.out.val) heq

/-- Each parent component has at most the packing bound many child components. -/
private theorem component_labels {K : ℝ} {P : ℕ}
    (diam : ∀ ⦃h : ℝ⦄, 0 < h → ∀ ⦃x y : X⦄, Linked h x y → dist x y ≤ K * h)
    (pack : ∀ (x : X) (h : ℝ), 0 < h → ∀ U : Finset X,
      (∀ y ∈ U, dist y x ≤ (4*K) * h) →
      (∀ y ∈ U, ∀ z ∈ U, y ≠ z → h ≤ dist y z) → U.card ≤ P)
    (S : Finset X) (h : ℝ) (hh : 0 < h) :
    ∃ c : X → Fin (P+1),
      (∀ x ∈ S, ∀ y ∈ S, Linked h x y → c x = c y) ∧
      (∀ x ∈ S, ∀ y ∈ S, Linked (4*h) x y → ¬ Linked h x y → c x ≠ c y) := by
  classical
  obtain ⟨child, hchild, sameChild⟩ := representatives S h
  obtain ⟨parent, hparent, sameParent⟩ := representatives S (4*h)
  let T := fun p => (S.filter (fun x => parent x = p)).image child
  have memT (p z : X) : z ∈ T p ↔ ∃ x ∈ S, parent x = p ∧ child x = z := by
    simp only [T, Finset.mem_image, Finset.mem_filter, and_assoc]
  have nT (p : X) : (T p).card ≤ P := by
    apply pack p h hh
    · intro z hz
      obtain ⟨x, hx, hp, rfl⟩ := (memT p z).mp hz
      have hr : Linked (4*h) (child x) p :=
        linked_trans (linked_mono (by linarith) (linked_symm (hchild x hx).2))
          (hp ▸ (hparent x hx).2)
      have hd := diam (by positivity : 0 < 4*h) hr
      linarith
    · intro z hz w hw hne
      obtain ⟨x, hx, _, rfl⟩ := (memT p z).mp hz
      obtain ⟨y, hy, _, rfl⟩ := (memT p w).mp hw
      by_contra! hd
      apply hne
      exact sameChild x hx y hy (linked_trans ((hchild x hx).2.step hd.le)
        (linked_symm (hchild y hy).2))
  let e (p : X) : {z // z ∈ T p} ↪ Fin (P+1) :=
    (Fintype.equivFin {z // z ∈ T p}).toEmbedding.trans
      (Fin.castLEEmb (by simpa using (nT p).trans (Nat.le_succ P)))
  let label (p z : X) : Fin (P+1) := if hz : z ∈ T p then e p ⟨z, hz⟩ else 0
  have label_inj (p : X) {z w : X} (hz : z ∈ T p) (hw : w ∈ T p)
      (eq : label p z = label p w) : z = w := by
    simp only [label, dite_eq_left hz, dite_eq_left hw] at eq
    exact congrArg Subtype.val ((e p).injective eq)
  have inT (x : X) (hx : x ∈ S) : child x ∈ T (parent x) :=
    (memT _ _).mpr ⟨x, hx, rfl, rfl⟩
  refine ⟨fun x => label (parent x) (child x), ?_, ?_⟩
  · intro x hx y hy l
    change label (parent x) (child x) = label (parent y) (child y)
    rw [sameChild x hx y hy l,
      sameParent x hx y hy (linked_mono (by linarith) l)]
  · intro x hx y hy l nl eq
    change label (parent x) (child x) = label (parent y) (child y) at eq
    have hp := sameParent x hx y hy l
    have hz := inT x hx
    rw [hp] at eq hz
    have hc := label_inj (parent y) hz (inT y hy) eq
    apply nl
    exact linked_trans (hc ▸ (hchild x hx).2) (linked_symm (hchild y hy).2)


private noncomputable def code {n : ℕ} (r : ℕ → ℝ) (c : ℕ → X → Fin n) :
    ℕ → X → Fin n → ℝ
  | 0, _, _ => 0
  | k+1, x, i => code r c k x i + if c k x = i then r k else 0

omit [MetricSpace X] in
private theorem code_range {n : ℕ} {r : ℕ → ℝ} (c : ℕ → X → Fin n)
    (hr : ∀ k, 0 < r k) (step : ∀ k, r (k+1) = 4 * r k)
    (k : ℕ) (x : X) (i : Fin n) :
    0 ≤ code r c k x i ∧ code r c k x i ≤ r k / 3 := by
  induction k with
  | zero => exact ⟨le_rfl, by dsimp [code]; linarith [hr 0]⟩
  | succ k ih =>
    rw [code, step]
    split <;> constructor <;> linarith [ih.1, ih.2, hr k]

/-- The digit at the first split dominates all the digits at smaller scales. -/
private theorem code_bounds {n : ℕ} {r : ℕ → ℝ} {K : ℝ} (hK : 0 < K)
    (hr : ∀ k, 0 < r k) (step : ∀ k, r (k+1) = 4 * r k)
    (diam : ∀ ⦃h : ℝ⦄, 0 < h → ∀ ⦃x y : X⦄, Linked h x y → dist x y ≤ K * h)
    {c : ℕ → X → Fin n} {x y : X} (base : Linked (r 0) x y → x = y)
    (same : ∀ k, Linked (r k) x y → c k x = c k y)
    (different : ∀ k, Linked (r (k+1)) x y → ¬ Linked (r k) x y → c k x ≠ c k y)
    (k : ℕ) (l : Linked (r k) x y) : Bounds (1 / (8*K)) 2 (code r c k) x y := by
  induction k with
  | zero =>
    rw [base l]
    simp [Bounds]
  | succ k ih =>
    by_cases hl : Linked (r k) x y
    · have hd : dist (code r c (k+1) x) (code r c (k+1) y) =
          dist (code r c k x) (code r c k y) := by
        simp only [dist_eq_norm]
        congr 1
        funext i
        change (code r c k x i + (if c k x = i then r k else 0)) -
          (code r c k y i + (if c k y = i then r k else 0)) =
          code r c k x i - code r c k y i
        rw [same k hl]
        ring
      rw [Bounds, hd]
      exact ih hl
    · have hsep : r k < dist x y := lt_of_not_ge (fun hp => hl (Linked.refl.step hp))
      have hclose := diam (hr (k+1)) l
      rw [step] at hclose
      have hc := different k l hl
      refine ⟨?_, ?_⟩
      · let i := c k x
        have hdigit : r k / 2 ≤ dist (code r c (k+1) x i) (code r c (k+1) y i) := by
          rw [Real.dist_eq, code, code, ite_eq_left (show c k x = i from rfl),
            ite_eq_right (show c k y ≠ i from hc.symm)]
          apply le_trans ?_ (le_abs_self _)
          linarith [(code_range c hr step k x i).1, (code_range c hr step k y i).2, hr k]
        calc
          _ ≤ r k / 2 := by
            rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
            convert hclose using 1; ring
          _ ≤ _ := hdigit.trans (dist_le_pi_dist _ _ i)
      · apply (dist_pi_le_iff (by positivity)).mpr
        intro i
        rw [Real.dist_eq, abs_le]
        have hx := code_range c hr step (k+1) x i
        have hy := code_range c hr step (k+1) y i
        rw [step] at hx hy
        constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- Choose a positive bottom scale and a finite top scale for a sample. -/
private theorem sample_scales {K : ℝ} (hK : 0 < K) (S : Finset X) :
    ∃ (r : ℕ → ℝ) (top : ℕ),
      (∀ k, 0 < r k) ∧ (∀ k, r (k+1) = 4 * r k) ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → K * r 0 < dist x y) ∧
      (∀ x ∈ S, ∀ y ∈ S, dist x y ≤ r top) := by
  classical
  let D := insert (1 : ℝ) (((S.product S).filter fun p => p.1 ≠ p.2).image
    fun p => dist p.1 p.2)
  have hn : D.Nonempty := ⟨1, Finset.mem_insert_self ..⟩
  have pos (d : ℝ) (hd : d ∈ D) : 0 < d := by
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact zero_lt_one
    · obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hd
      exact dist_pos.mpr (Finset.mem_filter.mp hxy).2
  have mem (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S) (hn : x ≠ y) :
      dist x y ∈ D :=
    Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(x, y),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hn⟩, rfl⟩)
  let δ := D.min' hn
  have hd : 0 < δ := pos _ (D.min'_mem hn)
  let r0 := δ / (2*K)
  have h0 : 0 < r0 := by dsimp [r0]; positivity
  obtain ⟨top, htop⟩ := pow_unbounded_of_one_lt (D.max' hn / r0) (by norm_num : (1 : ℝ) < 4)
  refine ⟨fun k => r0 * (4 : ℝ)^k, top, fun k => by positivity,
    fun k => by dsimp; rw [pow_succ]; ring, ?_, ?_⟩
  · intro x hx y hy hxy
    have hm : δ ≤ dist x y := D.min'_le _ (mem x hx y hy hxy)
    have hr0 : K * r0 = δ / 2 := by dsimp [r0]; field_simp
    dsimp only
    rw [pow_zero, mul_one, hr0]
    linarith
  · intro x hx y hy
    by_cases hxy : x = y
    · rw [hxy, dist_self]
      positivity
    · have hm := D.le_max' _ (mem x hx y hy hxy)
      apply hm.trans
      change D.max' hn ≤ r0 * (4 : ℝ)^top
      rw [mul_comm]
      exact ((div_lt_iff₀ h0).mp htop).le

theorem chains (X : Type u) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (q : ℝ) (f : X → ℝ) (_hq : 0 < q) (hq' : q < 1)
    (hg : Growth μ q) (hf : Regular f) : Samples X := by
  classical
  obtain ⟨K, hK, diam⟩ := chain_diameter hq' hg
  obtain ⟨P, pack⟩ := regular_packing hf (4*K)
  refine ⟨P+1, 1 / (8*K), 2, by positivity, by norm_num, ?_⟩
  intro S
  obtain ⟨r, top, hr, step, bottom, bound⟩ := sample_scales hK S
  choose c same different using fun k => component_labels diam pack S (r k) (hr k)
  refine ⟨code r c top, ?_⟩
  intro x hx y hy
  apply code_bounds hK hr step diam
  · intro l
    by_contra hn
    exact (bottom x hx y hy hn).not_ge (diam (hr 0) l)
  · exact fun k => same k x hx y hy
  · intro k
    rw [step]
    exact different k x hx y hy
  · exact Linked.refl.step (bound x hx y hy)

end LineCase

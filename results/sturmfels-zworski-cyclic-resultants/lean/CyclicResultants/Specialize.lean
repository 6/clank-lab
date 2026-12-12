import CyclicResultants.Base
import CyclicResultants.Place
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Finite

noncomputable section

open Filter MvPolynomial

namespace SZ

private theorem specialize_dense_parameters {K : Type} [Field K] [CharZero K] {g : ℕ}
    (Bad : (Fin g → K) → Prop)
    (dense : ∀ D : MvPolynomial (Fin g) K, D ≠ 0 → ∃ w, Bad w ∧ eval w D ≠ 0)
    (D : MvPolynomial (Option (Fin g)) K) (hD : D ≠ 0) :
    ∃ y : Option (Fin g) → K,
      Bad (fun i => y none * (1 + y (some i))) ∧ eval y D ≠ 0 := by
  classical
  by_contra hn
  have vanishes (y : Option (Fin g) → K)
      (hy : Bad (fun i => y none * (1 + y (some i)))) : eval y D = 0 := by
    by_contra he
    exact hn ⟨y, hy, he⟩
  -- For each nonzero t, pull the relation back along the inverse change of coordinates.
  have fixed (t : K) (ht : t ≠ 0) (w : Fin g → K) :
      eval (fun o => o.elim t (fun i => t⁻¹ * w i - 1)) D = 0 := by
    let sub : MvPolynomial (Option (Fin g)) K →+* MvPolynomial (Fin g) K :=
      eval₂Hom C (fun o => o.elim (C t) (fun i => C t⁻¹ * X i - 1))
    have comp (u : Fin g → K) :
        (eval u).comp sub = eval (fun o => o.elim t (fun i => t⁻¹ * u i - 1)) := by
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [sub]
      · intro o
        cases o <;> simp [sub]
    have hsub : sub D = 0 := by
      by_contra h
      obtain ⟨u, hu, hne⟩ := dense _ h
      apply hne
      rw [show eval u (sub D) = eval (fun o => o.elim t (fun i => t⁻¹ * u i - 1)) D
        from RingHom.congr_fun (comp u) D]
      apply vanishes
      convert hu using 1
      funext i
      change t * (1 + (t⁻¹ * u i - 1)) = u i
      rw [← add_sub_assoc, add_comm (1 : K), add_sub_cancel_right, ← mul_assoc,
        mul_inv_cancel₀ ht, one_mul]
    rw [← RingHom.congr_fun (comp w) D, RingHom.comp_apply, hsub, map_zero]
  apply hD
  -- The extra factor makes the relation vanish also when the first coordinate is zero.
  have hprod : X none * D = 0 := by
    apply MvPolynomial.funext
    intro y
    simp only [map_mul, eval_X, map_zero]
    by_cases ht : y none = 0
    · rw [ht, zero_mul]
    · suffices eval y D = 0 by rw [this, mul_zero]
      let w : Fin g → K := fun i => y none * (1 + y (some i))
      have harg : (fun o : Option (Fin g) =>
          o.elim (y none) (fun i => (y none)⁻¹ * w i - 1)) = y := by
        funext o
        cases o with
        | none => rfl
        | some i =>
          change (y none)⁻¹ * (y none * (1 + y (some i))) - 1 = y (some i)
          rw [← mul_assoc, inv_mul_cancel₀ ht, one_mul, add_comm (1 : K), add_sub_cancel_right]
      simpa only [harg] using fixed (y none) ht w
  exact (mul_eq_zero.mp hprod).resolve_left (MvPolynomial.X_ne_zero none)

private theorem specialize_germ_sum {B I K : Type} [Field K] (F : Filter B)
    (s : Finset I) (f : I → B → K) :
    Germ.coeRingHom F (fun b => ∑ i ∈ s, f i b) = ∑ i ∈ s, Germ.coeRingHom F (f i) := by
  rw [show (fun b => ∑ i ∈ s, f i b) = ∑ i ∈ s, f i by
    funext b
    exact (map_sum (Pi.evalRingHom (fun _ : B => K) b) f s).symm]
  exact map_sum _ _ _

private theorem specialize_germ_prod {B I K : Type} [Field K] (F : Filter B)
    (s : Finset I) (f : I → B → K) :
    Germ.coeRingHom F (fun b => ∏ i ∈ s, f i b) = ∏ i ∈ s, Germ.coeRingHom F (f i) := by
  rw [show (fun b => ∏ i ∈ s, f i b) = ∏ i ∈ s, f i by
    funext b
    exact (map_prod (Pi.evalRingHom (fun _ : B => K) b) f s).symm]
  exact map_prod _ _ _

private theorem specialize_germ_V {B K : Type} [Field K] {g : ℕ} (U : Ultrafilter B)
    (a : Fin g → K) (w : B → Fin g → K) (x : K) :
    let q := Germ.coeRingHom (U : Filter B) (R := K)
    let j := q.comp (Pi.constRingHom B K)
    q (fun b => V a (w b) x) = V (j ∘ a) (fun i => q (fun b => w b i)) (j x) := by
  let q := Germ.coeRingHom (U : Filter B) (R := K)
  let j := q.comp (Pi.constRingHom B K)
  change q (fun b => V a (w b) x) = V (j ∘ a) (fun i => q (fun b => w b i)) (j x)
  have hH : j (H a x) = H (j ∘ a) (j x) := by
    simp [H, map_prod]
  have hL (i : Fin g) : j (L a i x) = L (j ∘ a) i (j x) := by
    simp only [L, map_prod, map_div₀, map_sub, map_ofNat, Function.comp_apply]
  unfold V
  rw [show (fun b => H a x + ∑ i, w b i * L a i x) =
    (fun _ : B => H a x) + (fun b => ∑ i, w b i * L a i x) from rfl, map_add]
  change j (H a x) + q (fun b => ∑ i, w b i * L a i x) = _
  rw [hH, specialize_germ_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change q ((fun b => w b i) * (fun _ => L a i x)) = _
  rw [map_mul]
  change q (fun b => w b i) * j (L a i x) = _
  rw [hL]

private theorem specialize_germ_P {B K : Type} [Field K] {g : ℕ} (U : Ultrafilter B)
    (S : Fin g → Finset K) (a : Fin g → K) (w : B → Fin g → K) (i : Fin g) :
    let q := Germ.coeRingHom (U : Filter B) (R := K)
    let j := q.comp (Pi.constRingHom B K)
    q (fun b => P S a (w b) i) =
      P (liftSets j S) (j ∘ a) (fun k => q (fun b => w b k)) i := by
  dsimp only
  unfold P liftSets
  rw [specialize_germ_prod, Finset.prod_map]
  apply Finset.prod_congr rfl
  intro x _
  exact specialize_germ_V U a w x

theorem specialize (K : Type) [Field K] [CharZero K] (g : ℕ) (_hg : 0 < g)
    (S : Fin g → Finset K) (a : Fin g → K) (_good : Good S a) (branch : Branch S a) :
    ∃ D : MvPolynomial (Fin g) K, D ≠ 0 ∧
      ∀ w, eval w D ≠ 0 → UniqueAt S a w := by
  classical
  by_contra noOpen
  have dense (D : MvPolynomial (Fin g) K) (hD : D ≠ 0) :
      ∃ w, (¬ UniqueAt S a w) ∧ eval w D ≠ 0 := by
    by_contra hn
    apply noOpen
    refine ⟨D, hD, fun w hw => ?_⟩
    by_contra hbad
    exact hn ⟨w, hbad, hw⟩
  let B := {y : Option (Fin g) → K // ¬ UniqueAt S a (fun i => y none * (1 + y (some i)))}
  let w (b : B) (i : Fin g) := b.val none * (1 + b.val (some i))
  let locus (D : MvPolynomial (Option (Fin g)) K) : Set B := {b | eval b.val D ≠ 0}
  -- Products of nonzero polynomials give common refinements of the nonvanishing loci.
  let F : Filter B :=
    { sets := {s | ∃ D, D ≠ 0 ∧ locus D ⊆ s}
      univ_sets := ⟨1, one_ne_zero, Set.subset_univ _⟩
      sets_of_superset := fun ⟨D, hD, hDs⟩ hst => ⟨D, hD, hDs.trans hst⟩
      inter_sets := by
        rintro s t ⟨D, hD, hDs⟩ ⟨Q, hQ, hQt⟩
        refine ⟨D * Q, mul_ne_zero hD hQ, ?_⟩
        intro b hb
        change eval b.val (D * Q) ≠ 0 at hb
        rw [map_mul] at hb
        obtain ⟨hbD, hbQ⟩ := mul_ne_zero_iff.mp hb
        exact ⟨hDs hbD, hQt hbQ⟩ }
  have : F.NeBot := by
    refine neBot_iff.mpr (fun he => ?_)
    have hempty : (∅ : Set B) ∈ F := empty_mem_iff_bot.mpr he
    obtain ⟨D, hD, hsub⟩ := hempty
    obtain ⟨y, hy, hyD⟩ := specialize_dense_parameters (fun u => ¬ UniqueAt S a u) dense D hD
    exact hsub (a := ⟨y, hy⟩) hyD
  let U := Ultrafilter.of F
  let E := Germ (U : Filter B) K
  let q := Germ.coeRingHom (U : Filter B) (R := K)
  let j : K →+* E := q.comp (Pi.constRingHom B K)
  let y (i : Option (Fin g)) : E := q (fun b => b.val i)
  let W (i : Fin g) : E := q (fun b => w b i)
  have hW (i : Fin g) : W i = y none * (1 + y (some i)) := by
    change q ((fun b : B => b.val none) * (1 + fun b : B => b.val (some i))) = _
    rw [map_mul, map_add, map_one]
  have hEval (D : MvPolynomial (Option (Fin g)) K) :
      eval₂Hom j y D = q (fun b => eval b.val D) := by
    let r := eval₂Hom (Pi.constRingHom B K) (fun i (b : B) => b.val i)
    have hleft : eval₂Hom j y = q.comp r := by
      apply MvPolynomial.ringHom_ext <;> intro c <;> simp [r, j, y]
    have hright (b : B) : (Pi.evalRingHom (fun _ : B => K) b).comp r = eval b.val := by
      apply MvPolynomial.ringHom_ext <;> intro c
      · simp only [RingHom.comp_apply, r, eval₂Hom_C, eval_C]
        rfl
      · simp [r]
    rw [hleft, RingHom.comp_apply]
    exact congrArg q (funext fun b => RingHom.congr_fun (hright b) D)
  have hInj : Function.Injective (eval₂Hom j y) := by
    intro D Q h
    by_contra hne
    have hDQ : D - Q ≠ 0 := sub_ne_zero.mpr hne
    have hn : ∀ᶠ b in (U : Filter B), eval b.val (D - Q) ≠ 0 :=
      Ultrafilter.of_le F (show locus (D - Q) ∈ F from ⟨D - Q, hDQ, Set.Subset.rfl⟩)
    have hz : q (fun b => eval b.val (D - Q)) = q (0 : B → K) := by
      rw [← hEval, map_sub, h, sub_self, map_zero]
    obtain ⟨b, hb, hzero⟩ := (hn.and (Germ.coe_eq.mp hz)).exists
    exact hb hzero
  have hcenter : Center j W := by
    rw [show W = (fun i => y none * (1 + y (some i))) from funext hW]
    exact SZ.place j y hInj
  obtain ⟨hsafe, huniq⟩ := branch E j W hcenter
  have nonzero {f : B → K} (hf : q f ≠ 0) : ∀ᶠ b in (U : Filter B), f b ≠ 0 := by
    have h : ∀ᶠ b in (U : Filter B), f b = 0 ∨ f b ≠ 0 :=
      Eventually.of_forall (fun b => em (f b = 0))
    rcases U.eventually_or.mp h with hz | hn
    · exact (hf (Germ.coe_eq.mpr hz)).elim
    · exact hn
  -- Branch gives safety in the germ field, so safety holds eventually on the index set.
  have safePoints : ∀ᶠ b in (U : Filter B), Safe S a (w b) := by
    refine (nonzero (f := fun b => V a (w b) 2) ?_).and (eventually_all.mpr fun i =>
      nonzero (f := fun b => P S a (w b) i) ?_)
    · have hx := specialize_germ_V U a w (2 : K)
      change q (fun b => V a (w b) 2) = V (j ∘ a) W (j 2) at hx
      rw [hx, map_ofNat]
      exact hsafe.1
    · have hx := specialize_germ_P U S a w i
      change q (fun b => P S a (w b) i) = P (liftSets j S) (j ∘ a) W i at hx
      rw [hx]
      exact hsafe.2 i
  have rival (b : B) (hb : Safe S a (w b)) : ∃ v, Same S a (w b) v ∧ w b ≠ v := by
    by_contra hn
    apply b.property
    refine ⟨hb, fun v hv => ?_⟩
    by_contra hne
    exact hn ⟨v, hv, hne⟩
  -- Each safe index is still a bad point and therefore supplies a distinct rival.
  let v (b : B) : Fin g → K := if hb : Safe S a (w b) then (rival b hb).choose else w b
  have rivals : ∀ᶠ b in (U : Filter B), Same S a (w b) (v b) ∧ w b ≠ v b :=
    safePoints.mono fun b hb => by simpa only [v, dite_eq_left hb] using (rival b hb).choose_spec
  let Z (i : Fin g) : E := q (fun b => v b i)
  have hSame : Same (liftSets j S) (j ∘ a) W Z := by
    constructor
    · change (∑ i, q (fun b => w b i)) = ∑ i, q (fun b => v b i)
      rw [← specialize_germ_sum, ← specialize_germ_sum]
      exact Germ.coe_eq.mpr (rivals.mono fun b hb => hb.1.1)
    · intro i
      change P (liftSets j S) (j ∘ a) (fun k => q (fun b => w b k)) i ^ 2 =
        P (liftSets j S) (j ∘ a) (fun k => q (fun b => v b k)) i ^ 2
      rw [← specialize_germ_P U S a w, ← specialize_germ_P U S a v, ← map_pow, ← map_pow]
      exact Germ.coe_eq.mpr (rivals.mono fun b hb => hb.1.2 i)
  have hEq : W = Z := huniq Z hSame
  have eqPoints : ∀ᶠ b in (U : Filter B), w b = v b := by
    have h : ∀ᶠ b in (U : Filter B), ∀ i, w b i = v b i :=
      eventually_all.mpr fun i => Germ.coe_eq.mp (congrFun hEq i)
    exact h.mono fun _ hb => funext hb
  obtain ⟨b, hb, he⟩ := (rivals.and eqPoints).exists
  exact hb.2 he

end SZ

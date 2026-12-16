import Words

namespace Marin.Explicit
open LaurentPolynomial Matrix
set_option maxRecDepth 3500
noncomputable section

def K := FractionRing (PowerSeries ℚ)
instance : Field K := inferInstanceAs (Field (FractionRing (PowerSeries ℚ)))
abbrev L := LaurentPolynomial K
def emb : PowerSeries ℚ →+* K := algebraMap _ (FractionRing (PowerSeries ℚ))
theorem emb_inj : Function.Injective emb := IsFractionRing.injective (PowerSeries ℚ) (FractionRing (PowerSeries ℚ))
def q : K := emb PowerSeries.X
theorem q_ne : q ≠ 0 := by
  rw [q, ← map_zero emb]
  exact emb_inj.ne PowerSeries.X_ne_zero

def base : Vars K :=
  ⟨fun a => q ^ a, fun _ => 1, zpow_zero _, rfl, zpow_add₀ q_ne, by simp⟩
abbrev generic : Vars L :=
  ⟨fun a => C (q ^ a), T, by simp, T_zero, by intros; dsimp; rw [zpow_add₀ q_ne, map_mul], T_add⟩

theorem univ : Function.Injective generic.u := by
  intro i j h
  change (T i : L) = T j at h
  apply_fun LaurentPolynomial.degree at h
  rw [degree_T, degree_T] at h
  exact WithBot.coe_injective h

variable {R : Type} [CommRing R] (v : Vars R)
-- Keep determinant expansion out of conversion on concrete matrices.
private theorem volume_exists (R I : Type) [CommRing R] [Fintype I] [DecidableEq I] :
    ∃ d : Matrix I I R →* R, ∀ c : R, d (c • 1) = c ^ Fintype.card I :=
  ⟨detMonoidHom, fun c => by rw [coe_detMonoidHom, det_smul, det_one, mul_one]⟩

def vol : Mat R →* R := (volume_exists R Ix).choose
theorem vol_smul (c : R) : vol (c • 1) = c ^ 9 := by
  simpa only [Ix, Fintype.card_fin] using (volume_exists R Ix).choose_spec c

def specEq (x : Mat R) (n : ℤ) : Prop := vol x ^ 6 = v.u (-6 * n)

/-- The weight is unique even if the determinant has a root of unity factor. -/
structure Weighted where
  val : Mat R
  wt : ℤ
  spec : specEq v val wt

theorem determined (hv : Function.Injective v.u) {a b : Weighted v} (e : a.val = b.val) : a = b := by
  have ha := a.spec
  have hb := b.spec
  unfold specEq at ha hb
  rw [e, hb] at ha
  have h := ha.symm
  have t := hv h
  obtain ⟨x,m,_⟩ := a
  obtain ⟨y,n,_⟩ := b
  change x = y at e
  change -6*m = -6*n at t
  have : m = n := by omega
  subst y n
  rfl

def unit : Weighted v := ⟨1,0, by simp [specEq, v.u0]⟩
def times (x y : Weighted v) : Weighted v :=
  ⟨x.val * y.val,x.wt+y.wt, by
    have a := x.spec
    have b := y.spec
    unfold specEq at *
    rw [map_mul, mul_pow, a, b, ← v.ua, mul_add]⟩

abbrev gen (i : Fin 4) (b : Bool := true) : Mat R := readM v (letter (i,b))
theorem cancel (i : Fin 4) : vol (gen v i) * vol (gen v i false) = 1 := by
  have h := respects v (.cancel i true)
  simp only [cons, nil, mul_one, Bool.not_true] at h
  unfold gen
  rw [← map_mul, h, map_one]

theorem same (i : Fin 4) : vol (gen v i) = vol (gen v 0) := by
  by_cases hi : i = 0
  · rw [hi]
  have h := congrArg vol (respects v (.braid i hi))
  simp only [cons, nil, mul_one, map_mul] at h
  apply (isUnit_of_mul_eq_one _ _ (cancel v 0)).mul_left_cancel
  apply (isUnit_of_mul_eq_one _ _ (cancel v i)).mul_left_cancel
  calc
    _ = vol (gen v i) * (vol (gen v 0) * vol (gen v i)) := rfl
    _ = vol (gen v 0) * (vol (gen v i) * vol (gen v 0)) := by unfold gen; exact h.symm
    _ = _ := by ac_rfl

theorem positive_det (i : Fin 4) : vol (gen v i) ^ 6 = v.u (-6 * 3) := by
  have h := congrArg vol (delta_sq v)
  simp only [deltaWord, cons, nil, mul_one, map_mul, vol_smul, map_one,
    Fintype.card_fin] at h
  change vol (gen v 2) * (vol (gen v 1) * vol (gen v 0)) *
    (vol (gen v 2) * (vol (gen v 1) * vol (gen v 0))) = (v.u (-2) : R) ^ 9 at h
  rw [same v 2, same v 1, show v.u (-2) ^ 9 = v.u (-6 * 3) by
    rw [show (-6*3 : ℤ) = 9 * (-2) by decide]
    exact (show ∀ n : ℕ, v.u (-2) ^ n = v.u (n * (-2)) by
      intro n; induction n with
      | zero => simp [v.u0]
      | succ n ih => rw [pow_succ, ih, ← v.ua, Nat.cast_succ, add_mul, one_mul]) 9] at h
  rw [same v i]
  convert h using 1
  · ring

def cost (b : Bool) : ℤ := if b then 3 else -3
theorem gen_det (i : Fin 4) (b : Bool) :
    vol (gen v i b) ^ 6 = v.u (-6 * cost b) := by
  cases b
  · apply ((isUnit_of_mul_eq_one _ _ (cancel v i)).pow 6).mul_left_cancel
    rw [← mul_pow, cancel v, one_pow, positive_det v, ← v.ua]
    exact v.u0.symm
  · exact positive_det v i

def total (w : Word) : ℤ := (w.map fun a => cost a.2).sum
def weighted (w : Word) : Weighted v :=
  ⟨eval v w, total w, by
    unfold specEq
    induction w with
    | nil => simp [nil, total, v.u0]
    | cons a w ih =>
      rw [cons, map_mul, mul_pow, ih]
      obtain ⟨i,b⟩ := a
      have hd := gen_det v i b
      unfold gen at hd
      rw [hd, ← v.ua, ← mul_add]
      rfl⟩

variable (hv : Function.Injective v.u)
def image (hv : Function.Injective v.u) : Braid → Weighted v := Braid.lift (weighted v) (times v)
  (fun w z => determined v hv (append v w z)) (fun h => determined v hv (respects v h))

theorem image_mul (x y : Braid) : image v hv (braid.mul x y) = times v (image v hv x) (image v hv y) :=
  Braid.lift_mul (weighted v) (times v) (fun w z => determined v hv (append v w z)) (fun h => determined v hv (respects v h)) x y

theorem image_val (x : Braid) : (image v hv x).val = onBraid v x :=
  Quotient.inductionOn x fun _ => rfl

theorem image_unit : image v hv braid.one = unit v := determined v hv (nil v)
theorem simple_weight : ∀ x, (image v hv (braid.simple x)).wt = 3 * degree x := by
  change ∀ x : Factor, total (if x.1 then deltaWord ++ inverseWord (atm x.2) else atm x.2) = 3 * degree x
  decide +kernel

theorem delta_weight : (image v hv (braid.delta 1)).wt = 9 := by
  rw [braid_presented.delta, braid_eval]
  rfl

end
end Marin.Explicit

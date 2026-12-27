import LewisFitting.Radical

/- Remove the factor set by taking two
coprime powers, using determinants and the product of a row. -/
namespace Lewis
open Representation Module
noncomputable section
variable {P C : Type} [Group P] [Group C]

theorem correction [Fintype C] (z : C → C → ℂˣ)
    (coc : ∀ x y k, z x y * z (x*y) k = z y k * z x (y*k))
    (δ : C → ℂˣ) {d : ℕ} (big : 1 < d) (cop : (Nat.card C).Coprime d)
    (det : ∀ x y, δ x * δ y = z x y ^ d * δ (x*y)) :
    ∃ f : C → ℂˣ, ∀ x y, f (x*y) = f x * f y * z x y := by
  let a (x : C) := ∏ k, z x k
  have row (x y : C) : a x * a y = z x y ^ Nat.card C * a (x*y) := by
    have eq := Finset.prod_congr (s₁ := Finset.univ) rfl (fun k _ => coc x y k)
    rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib,Finset.prod_const,
      Finset.card_univ,Fintype.card_eq_nat_card] at eq
    have r : ∏ k, z x (y*k) = a x := Equiv.prod_comp (Equiv.mulLeft y) (z x)
    rw [r] at eq
    rw [mul_comm]; exact eq.symm
  obtain ⟨t,_,e⟩ := Nat.exists_mul_mod_eq_one_of_coprime cop big
  let b := Nat.card C * t / d
  have h : Nat.card C * t = 1 + d*b := by
    simpa only [b,e] using (Nat.mod_add_div (Nat.card C * t) d).symm
  refine ⟨fun x => δ x ^ b / a x ^ t,fun x y => ?_⟩
  rw [div_mul_div_comm,← mul_pow,← mul_pow,det,row,mul_pow,mul_pow,
    ← pow_mul,← pow_mul,h,pow_add,pow_one,div_mul_eq_mul_div]
  dsimp only
  rw [div_eq_div_iff_mul_eq_mul]
  simp only [mul_comm,mul_left_comm,mul_assoc]

variable (s : Simple P) (α : C →* MulAut P) (u : C → s.V ≃ₗ[ℂ] s.V)
    (intw : ∀ g x, (u g).toLinearMap * s.ρ x = s.ρ (α g x) * (u g).toLinearMap)

include intw in
theorem factorPair (g h : C) :
    ∃ z : ℂˣ, (u g).toLinearMap * (u h).toLinearMap = (z : ℂ) • (u (g*h)).toLinearMap := by
  let A (x : C) := (u x).toLinearMap
  let T := (u (g*h)).symm.toLinearMap
  have l : T * A (g*h) = 1 := (u (g*h)).symm_comp
  have r : A (g*h) * T = 1 := (u (g*h)).comp_symm
  have eq (x : P) : T * (A g * A h) * s.ρ x = s.ρ x * (T * (A g * A h)) := by
    have e : A g * A h * s.ρ x = s.ρ (α (g*h) x) * (A g * A h) := by
      unfold A
      rw [mul_assoc,intw,← mul_assoc,intw,mul_assoc,map_mul,MulAut.mul_apply]
    have f : T * s.ρ (α (g*h) x) = s.ρ x * T := by
      have z := congrArg (fun w : End ℂ s.V => T * w * T) (intw (g*h) x)
      change T * (A (g*h) * s.ρ x) * T = T * (s.ρ (α (g*h) x) * A (g*h)) * T at z
      rw [← mul_assoc,l,one_mul,mul_assoc T _ T,mul_assoc,r,mul_one] at z
      exact z.symm
    rw [mul_assoc,e,← mul_assoc,f,mul_assoc]
  obtain ⟨z,hz⟩ := schurScalar s.ρ _ eq
  have e : A g * A h = z • A (g*h) := by
    rw [← one_mul (A g * A h),← r,mul_assoc,hz,mul_smul_comm,mul_one]
  have : Nontrivial s.V := nonzeroRep s.irr
  have nz : z ≠ 0 := by
    intro n
    obtain ⟨v,hv⟩ := exists_ne (0 : s.V)
    rw [n,zero_smul] at e
    apply hv
    apply (u h).injective
    apply (u g).injective
    rw [map_zero,map_zero]
    exact congrArg (fun w : End ℂ s.V => w v) e
  exact ⟨Units.mk0 z nz,e⟩

theorem coprimeAction [Finite C] [Finite P]
    (big : 1 < finrank ℂ s.V) (cop : (Nat.card C).Coprime (finrank ℂ s.V))
    (eq : ∀ g x, s.ρ.character (α g x) = s.ρ.character x) :
    ∃ U : Representation ℂ C s.V, ∀ g x, U g * s.ρ x = s.ρ (α g x) * U g := by
  let := Fintype.ofFinite C
  choose u h using fun g => intertwiner s (α g) (eq g)
  choose z hz using factorPair s α u h
  have : Nontrivial s.V := nonzeroRep s.irr
  obtain ⟨v,hv⟩ := exists_ne (0 : s.V)
  have coc (x y k : C) : z x y * z (x*y) k = z y k * z x (y*k) := by
    have e := mul_assoc (u x).toLinearMap (u y).toLinearMap (u k).toLinearMap
    rw [hz,hz y k,smul_mul_assoc,mul_smul_comm,hz,hz,mul_assoc,smul_smul,smul_smul] at e
    apply Units.ext
    apply smul_left_injective ℂ ((map_ne_zero_iff (u (x*(y*k))) (u _).injective).mpr hv)
    exact congrArg (fun w : End ℂ s.V => w v) e
  have det (x y : C) : (u x).det * (u y).det = z x y ^ finrank ℂ s.V * (u (x*y)).det := by
    apply Units.ext
    simp only [Units.val_mul,LinearEquiv.coe_det,Units.val_pow_eq_pow_val]
    rw [← map_mul,hz,LinearMap.det_smul]
  obtain ⟨f,hf⟩ := correction z coc (fun x => (u x).det) big cop det
  let F (x : C) := (f x : ℂ) • (u x).toLinearMap
  have m (x y : C) : F (x*y) = F x * F y := by
    unfold F
    rw [hf,Units.val_mul,Units.val_mul,smul_mul_assoc,mul_smul_comm,hz,smul_smul,smul_smul,
      mul_assoc]
  have o : F 1 = 1 := by
    have e := m 1 1
    rw [one_mul] at e
    apply LinearMap.ext
    intro w
    apply (u 1).injective
    have h' : F 1 w = F 1 (F 1 w) := congrArg (fun a : End ℂ s.V => a w) e
    change (f 1 : ℂ) • u 1 w = (f 1 : ℂ) • u 1 (F 1 w) at h'
    simpa [inv_smul_smul₀ (Units.ne_zero (f 1))] using congrArg ((f 1 : ℂ)⁻¹ • ·) h'.symm
  refine ⟨⟨⟨F,o⟩,m⟩,fun g x => ?_⟩
  change F g * _ = _ * F g
  unfold F
  rw [smul_mul_assoc,mul_smul_comm,h]

end
end Lewis

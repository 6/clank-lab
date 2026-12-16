import ResidueS

/- Only the S conjugacy over K and one
   square column are used. No integral conjugator is required. -/
namespace Marin.Rigidity
open Module Slot
open Explicit (Ix Mat exponential)
noncomputable section
set_option maxHeartbeats 1400000
variable {F K : Type} [Field F] [CharZero F] [Field K]
variable {f : PowerSeries F →+* K} {M : Braid →* Mat K} {m : F}
local notation "cc" => PowerSeries.constantCoeff F

def LocalConjugacy (M : Braid →* Mat K) (m : F) (f : PowerSeries F →+* K) :=
  ∃ U : (Mat K)ˣ, M (generators 0) = U.val * f.mapMatrix (localS m) * (U⁻¹).val

def SquareColumn (M : Braid →* Mat K) (m : F) (f : PowerSeries F →+* K) :=
  ∀ i, ∃ b : PowerSeries F, (M (generators 0 * generators 0)) i (idx v) = f b ∧
    PowerSeries.coeff F 1 b = 2*m*(e v : Vec F) i

lemma conjugate_split (hm : m ≠ 1) (hf : Function.Injective f)
    (conjS : LocalConjugacy M m f) :
    Spectrum (Matrix.toLin' (M (generators 0)))
      (f (exponential m)) (f (exponential 1)) (f (exponential (-1))) := by
  obtain ⟨U,hU⟩ := conjS
  obtain ⟨b,hb⟩ := local_split m hm f hf
  let u := Matrix.toLin' U.val
  let t := Matrix.toLin' (U⁻¹).val
  have htu (z) : t (u z) = z := by
    change (Matrix.toLin' (U⁻¹).val).comp (Matrix.toLin' U.val) z = z
    rw [← Matrix.toLin'_mul, Units.inv_mul,Matrix.toLin'_one]; rfl
  have hut (z) : u (t z) = z := by
    change (Matrix.toLin' U.val).comp (Matrix.toLin' (U⁻¹).val) z = z
    rw [← Matrix.toLin'_mul, Units.mul_inv,Matrix.toLin'_one]; rfl
  let l := LinearEquiv.ofBijective u ⟨Function.LeftInverse.injective htu,
    Function.RightInverse.surjective hut⟩
  refine ⟨b.map l,fun i => ?_⟩
  rw [Basis.map_apply,hU,Matrix.toLin'_mul,Matrix.toLin'_mul,
    LinearMap.comp_apply,LinearMap.comp_apply]
  change u (Matrix.toLin' (f.mapMatrix (localS m)) (t (u (b i)))) = _ • u (b i)
  rw [htu,hb,map_smul]

theorem transportData (hm : m ≠ 1) (hf : Function.Injective f)
    (path : PathData M f) (conjS : LocalConjugacy M m f) (jet : SquareColumn M m f) :
    ∃ R : Rep Braid F, (∀ x, f.mapMatrix (R x) = M x) ∧ LocalData R generators m f := by
  obtain ⟨R,hR,red⟩ := liftRep hf path
  have spec : Spectrum (act f R (generators 0)) (f (exponential m))
      (f (exponential 1)) (f (exponential (-1))) := by
    have h := conjugate_split hm hf conjS
    rw [← hR] at h
    exact h
  have first (i) : PowerSeries.coeff F 1 (R (generators 0 * generators 0) i (idx v)) =
      2*m*(e v : Vec F) i := by
    obtain ⟨b,hb,cb⟩ := jet i
    rw [← hR] at hb
    rw [hf hb, cb]
  obtain ⟨_,w,hw,ev,ran⟩ := primitiveAt m hm f hf (g := generators) (R := R)
    (red 0 v) first spec
  let c := PowerSeries.C F ((2*m-2)⁻¹)
  have nz : 2*m-2 ≠ 0 := by intro h; apply hm; linear_combination h/2
  have fz : f c ≠ 0 := by
    rw [← map_zero f]
    apply hf.ne
    intro he
    have := congrArg cc he
    simp [c,nz] at this
  have scale {k : Type} [Field k] (l : PowerSeries F →+* k) :
      l ∘ (c • w) = l c • (l ∘ w) := by funext i; exact map_mul l _ _
  refine ⟨R,hR,red,c • w,?_,?_,?_⟩
  · rw [scale,hw,smul_smul]
    simp [c,nz]
  · rw [scale,map_smul,ev,smul_comm]
  · intro z
    obtain ⟨a,h⟩ := ran z
    exact ⟨a / f c, by rw [h,scale,smul_smul,div_mul_cancel₀ _ fz]⟩

theorem faithful_transport (hm : ∀ r : ℚ, m ≠ r) (hf : Function.Injective f)
    (path : PathData M f) (conjS : LocalConjugacy M m f) (jet : SquareColumn M m f) :
    Function.Injective M := by
  obtain ⟨R,hR,d⟩ := transportData (by simpa using hm 1) hf path conjS jet
  intro x y h
  apply faithful_presented hm hf d
  exact (hR x).trans (h.trans (hR y).symm)

#print axioms transportData
#print axioms faithful_transport
end
end Marin.Rigidity

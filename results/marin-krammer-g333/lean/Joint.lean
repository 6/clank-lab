import LocalData

/- The four generator labels and their squares
   suffice. These relations make no assertion about arbitrary paths. -/
namespace Marin.Rigidity
open Module Slot
open Explicit (Ix exponential)
noncomputable section
variable {G F K : Type} [Group G] [Field F] [CharZero F] [Field K]
variable {R : Rep G F} {g : Fin 4 → G} {m : F} {f : PowerSeries F →+* K}
local notation "cc" => PowerSeries.constantCoeff F

omit [CharZero F] in
lemma transport (d : ∀ i a, act cc R (g i) (e a) = e (Labels.permute i a))
    (l : Laws g) (i : Fin 4) (a : Slot) (ha : mirror a = gen i) :
    ∃ h, h * g 0 = g i * h ∧ act cc R h (e v) = e a := by
  cases i using Fin.cases with
  | zero =>
    have : a = v := Labels.labels.injective ha
    exact ⟨1, by simp, by simp [this]⟩
  | succ i =>
    have : a = A i := Labels.labels.injective
      (ha.trans ((show ∀ j, gen (Fin.succ j) = mirror (A j) by decide) i))
    refine ⟨g 0 * g i.succ, (l.braid i).trans (mul_assoc _ _ _), ?_⟩
    rw [map_mul, End.mul_apply, d, d, Labels.move, this]

def Six (p : Braid ≃ G) (g : Fin 4 → G) (R : Rep G F) (m : F)
    (f : PowerSeries F →+* K) : Prop :=
  CorranPicantin21 p g ∧ CorranLeeLee221 (onGenerators g) g ∧
  Marin22 R (onGenerators g) ∧ HalfTurn (onGenerators g) (squares g) ∧
  Marin21Proof R (squares g) m ∧ Marin61iv f R (onGenerators g) m

theorem six_of_local {p : Braid ≃ G} (cp : CorranPicantin21 p g)
    (hf : Function.Injective f) (d : LocalData R g m f) : Six p g R m f := by
  have commute (i : Fin 4) (h : G) (hh : h * g 0 = g i * h) (z : Vec K) :
      act f R (g i) (act f R h z) = act f R h (act f R (g 0) z) := by
    rw [← End.mul_apply, ← End.mul_apply, ← map_mul, ← map_mul, hh]
  refine ⟨cp, fun i => ⟨i,rfl,rfl⟩, ?_, ?_, ?_, ?_⟩
  · rintro _ _ ⟨i,rfl,rfl⟩ a b hab
    rw [d.reduction, show Labels.permute i a = b from
      Labels.labels.injective ((Labels.action i a).trans hab)]
  · rintro _ _ ⟨i,rfl,rfl⟩
    exact ⟨i,rfl,rfl⟩
  · rintro _ a ⟨i,rfl,ha⟩ j
    obtain ⟨h,hh,hv⟩ := transport d.reduction (laws cp) i a ha
    obtain ⟨w, hw, ev, _⟩ := d.line
    apply columnJet hf (w := act (RingHom.id _) R h w)
    · rw [baseChange,hw,hv]
    · rw [baseChange,commute i h hh, ev,map_smul]
    · intro b
      rw [map_mul,End.mul_apply,d.reduction,d.reduction,Labels.square]
  · rintro _ _ ⟨i,rfl,rfl⟩ _ _ hm
    obtain ⟨h,hh,_⟩ := transport d.reduction (laws cp) i (Labels.lookup (gen i))
      (Labels.labels.right_inv _)
    obtain ⟨b,hb⟩ := localSpectrum hf hm d
    let u := LinearEquiv.ofBijective (act f R h) (action_iso (act f R) h)
    refine ⟨b.map u, fun j => ?_⟩
    rw [Basis.map_apply]
    change act f R (g i) (act f R h (b j)) = _ • act f R h (b j)
    rw [commute i h hh,hb,map_smul]

instance : Group Braid where
  one := Braid.one
  mul := Braid.mul
  inv := Braid.inv
  one_mul := Braid.one_mul
  mul_one := Braid.mul_one
  mul_assoc := Braid.mul_assoc
  inv_mul_cancel := Braid.inv_mul

def generators (i : Fin 4) := Braid.ofWord [(i,true)]
lemma presented : CorranPicantin21 (Equiv.refl Braid) generators :=
  ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem faithful_presented {T : Rep Braid F} (hm : ∀ r : ℚ, m ≠ r)
    (hf : Function.Injective f) (d : LocalData T generators m f) :
    Function.Injective (fun x => f.mapMatrix (T x)) := by
  obtain ⟨cp,cl,red,half,jet,spec⟩ := six_of_local presented hf d
  exact faithful_of_sources _ m hm f hf cp cl red half jet spec

#print axioms six_of_local
#print axioms faithful_presented
end
end Marin.Rigidity

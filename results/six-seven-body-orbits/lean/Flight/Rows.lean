import Flight.DoublePrice
import Flight.OrdinaryPrice

/-! # The finite list of outer events

The two-ordinary-edge volume estimate is a separate obligation. It concerns
only the merged phase, with no statement about trajectories or scattering. -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Filter MeasureTheory Set Metric
open scoped ENNReal
set_option synthInstance.maxSize 3072
variable [Setting] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {i j s : ι} {m : ι → ℝ} {B v z U V R S : ℝ}
local notation "d" => Setting.d

def ordinaryPair (m : ι → ℝ) (i j s : ι) (B W U V R S : ℝ) :=
  {u : FullPhase ι | Frame m B W u ∧
    Annulus U W R (u.1 j-u.1 i) (u.2 j-u.2 i) ∧
    Annulus V W S (u.1 s-u.1 i) (u.2 s-u.2 i)}

def OO (n : ℕ) (m : ι → ℝ) (B : ℝ) :=
  ∀ i j s, i ≠ j → i ≠ s → j ≠ s → ∀ᶠ v in atTop, ∀ U V R S : ℝ,
    v^(-60:ℝ) ≤ U → U ≤ 4*width v → v^(-60:ℝ) ≤ V → V ≤ 4*width v →
    v^(-0.35:ℝ) ≤ R → v^(-0.35:ℝ) ≤ S → R*S ≤ v^(1.021:ℝ) →
    Fits v (if n = 6 then 6.8 else 12.8) (ordinaryPair m i j s B (width v) U V R S)

inductive Kind where
  | cutoff | ordinary | delayed | target | twoO | mixed | shared | opposite
  deriving DecidableEq

instance : Fintype Kind := ⟨{.cutoff,.ordinary,.delayed,.target,.twoO,.mixed,.shared,.opposite},
  fun k => by cases k <;> simp⟩

abbrev Label (ι : Type) := ι × ι × ι × Bool × Bool × Kind

def tripleOK (i j s : ι) := i ≠ j ∧ i ≠ s ∧ j ≠ s

def pairOK (v U V R S : ℝ) := v^(-60:ℝ) ≤ U ∧ U ≤ 4*width v ∧
    v^(-60:ℝ) ≤ V ∧ V ≤ 4*width v ∧ v^(-0.35:ℝ) ≤ R ∧ v^(-0.35:ℝ) ≤ S ∧ R*S ≤ v^(1.021:ℝ)

def row (n : ℕ) (m : ι → ℝ) (B : ℝ) (θ : Bool → ℝ) (v z : ℝ)
    (i j s : ι) (b c : Bool) (U V R S : ℝ) (a : FullPhase ι × Space) : Kind → Prop
  | .cutoff => i ≠ j ∧ a ∈ tiny m i j B v z
  | .ordinary => i ≠ j ∧ a ∈ plain n m i j B v z
  | .delayed => i ≠ j ∧ a ∈ slow m i j B v z
  | .target => i ≠ j ∧ 0 < U ∧ a ∈ one m i j B (width v) (radius v z) (θ b) U (singleFee n v z)
  | .twoO => tripleOK i j s ∧ pairOK v U V R S ∧ a.1 ∈ ordinaryPair m i j s B (width v) U V R S ∧
      a.2 ∈ closedBall (0 : Space) (radius v z)
  | .mixed => tripleOK i j s ∧ pairOK v U V R S ∧ a.1 ∈ adjacent m i j s B (width v) U V R ∧
      shot s i (θ b) (radius v z) (width v) V S a
  | .shared => tripleOK i j s ∧ pairOK v U V R S ∧ U ≤ V ∧
      a ∈ both m i j s B (width v) (radius v z) (θ b) U V R S
  | .opposite => i ≠ j ∧ θ b * θ c < 0 ∧ 1/2 ≤ U ∧ 0 < R ∧ R ≤ S ∧ R*S ≤ v^(1.021:ℝ) ∧
      a ∈ double m i j B (width v) (radius v z) (θ b) (θ c) U R S

omit [Setting] in
lemma by_member {X : Type} [MeasureSpace X] {r : ℝ} {E : Set X}
    (h : ∀ a ∈ E, Fits v r E) : Fits v r E := by
  rcases E.eq_empty_or_nonempty with e|⟨a,ha⟩
  · simp [Fits,e]
  exact h _ ha

omit [DecidableEq ι] in
lemma pay_pair (hl : Low n d) (ho : OO n m B) (ht : tripleOK i j s) :
    ∀ᶠ v in atTop, ∀ z, Bin n v z → ∀ U V R S : ℝ, pairOK v U V R S →
      Fits v (cost n d z) (ordinaryPair m i j s B (width v) U V R S ×ˢ
        closedBall (0 : Space) (radius v z)) := by
  filter_upwards [ho i j s ht.1 ht.2.1 ht.2.2,up_const _ (ballVolume_nonneg d)]
    with v hv hb z b U V R S h
  obtain ⟨hu,hu',hw,hw',hr,hs,hp⟩ := h
  exact pay_ball b hb (hv U V R S hu hu' hw hw' hr hs hp) (b.up _) (by
    rcases hl with ⟨rfl,hd|hd⟩|⟨rfl,hd⟩ <;> rw [hd] <;>
      norm_num [cost,basePower] <;> linarith [b.hi])

omit [Setting] in
lemma pairOK.pos (h : pairOK v U V R S) (hv : 0 < v) :
    0 < U ∧ 0 < V ∧ 0 < R ∧ 0 < S :=
  ⟨(Real.rpow_pos_of_pos hv _).trans_le h.1,(Real.rpow_pos_of_pos hv _).trans_le h.2.2.1,
    (Real.rpow_pos_of_pos hv _).trans_le h.2.2.2.2.1,(Real.rpow_pos_of_pos hv _).trans_le h.2.2.2.2.2.1⟩

end SixSeven.Flight.Twin

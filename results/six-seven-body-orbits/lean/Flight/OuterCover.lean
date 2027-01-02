import Flight.Rows

/-! # Sum over labels and four dyadic parameters, without measurability of projections -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Filter MeasureTheory Set Metric
open scoped ENNReal
set_option synthInstance.maxSize 3072
variable [Setting] {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    {m : ι → ℝ} {B : ℝ} {θ : Bool → ℝ}
local notation "d" => Setting.d

abbrev Scales := ℝ × ℝ × ℝ × ℝ

def piece (n : ℕ) (m : ι → ℝ) (B : ℝ) (θ : Bool → ℝ) (v z : ℝ)
    (l : Label ι) (p : Scales) :=
  {a | row n m B θ v z l.1 l.2.1 l.2.2.1 l.2.2.2.1 l.2.2.2.2.1 p.1 p.2.1 (4*p.2.2.1) (4*p.2.2.2) a l.2.2.2.2.2}

theorem pay_piece (hm : ∀ l, 0 < m l) (hl : Low n d) (hc : Fintype.card ι = n-2)
    (hb : 0 < B) (ht : ∀ b, θ b ≠ 0) (ho : OO n m B) (l : Label ι) :
    ∀ᶠ v in atTop, ∀ z, Bin n v z → ∀ p, Fits v (cost n d z) (piece n m B θ v z l p) := by
  obtain ⟨i,j,s,b,c,k⟩ := l
  by_cases hij : i ≠ j
  case neg =>
    refine Eventually.of_forall fun v z _ p => by_member fun a h => ?_
    cases k <;> simp [piece,row,tripleOK,not_ne_iff.mp hij] at h
  cases k
  case cutoff | ordinary | delayed | target =>
    filter_upwards [pay_unmarked hm hl hc hij hb,pay_single hm hl hc hij hb (ht b)]
      with v hv hs z h p
    first
    | exact (hv _ h).1.mono fun _ ha => ha.2
    | exact (hv _ h).2.1.mono fun _ ha => ha.2
    | exact (hv _ h).2.2.mono fun _ ha => ha.2
    | exact by_member fun _ ha => (hs _ h _ ha.2.1).mono fun _ h' => h'.2.2
  case opposite =>
    by_cases hh : θ b * θ c < 0
    · filter_upwards [pay_double hm hl hc hij hb hh] with v hv z h p
      apply by_member
      rintro _ ⟨_,_,hu,hr,hrs,hp,_⟩
      exact (hv _ h _ _ _ hu hr hrs hp).mono fun _ h' => h'.2.2.2.2.2.2
    exact Eventually.of_forall fun _ _ _ _ => by_member fun _ h => (hh h.2.1).elim
  all_goals
    by_cases hs : tripleOK i j s
    case neg => exact Eventually.of_forall fun _ _ _ _ => by_member fun _ h => (hs h.1).elim
    filter_upwards [pay_pair hl ho hs,pay_adjacent hm hl hc hij hs.2.1 hs.2.2 hb (ht b),
      pay_both hm hl hc hij hs.2.1 hs.2.2 hb (ht b)] with v hv ha hd z h p
    apply by_member
    rintro _ ⟨_,hp,_⟩
  · exact (hv z h _ _ _ _ hp).mono fun _ h' => h'.2.2
  · obtain ⟨hu,hw,hr,hs'⟩ := hp.pos h.pos
    exact (ha z h _ _ _ _ hu hp.2.1 hw hr hs' hp.2.2.2.2.2.2).mono fun _ h' => h'.2.2
  · obtain ⟨hu,hw,hr,hs'⟩ := hp.pos h.pos
    rename_i hh
    exact (hd z h _ _ _ _ hu hh.1 hp.2.1 hr hs' hp.2.2.2.2.2.2).mono fun _ h' => h'.2.2.2

def grids (v : ℝ) : Finset Scales := mesh v ×ˢ mesh v ×ˢ mesh v ×ˢ mesh v

def outer (n : ℕ) (m : ι → ℝ) (B : ℝ) (θ : Bool → ℝ) (v z : ℝ) :=
  ⋃ l ∈ (Finset.univ : Finset (Label ι)), ⋃ p ∈ grids v, piece n m B θ v z l p

def outerPower (n dim : ℕ) (z : ℝ) := (dim:ℝ)*z + basePower n - 4*z - 0.025

theorem pay_all (hm : ∀ l, 0 < m l) (hl : Low n d) (hc : Fintype.card ι = n-2)
    (hb : 0 < B) (ht : ∀ b, θ b ≠ 0) (ho : OO n m B) :
    ∀ᶠ v in atTop, ∀ z, Bin n v z →
      Fits v (outerPower n d z) (outer n m B θ v z) := by
  let I : Finset (Label ι) := Finset.univ
  have hf := eventually_all.mpr (pay_piece hm hl hc hb ht ho)
  filter_upwards [up_const (I.card:ℝ) (by positivity), mesh_small,hf] with v hi hg ha z b
  have h₀ := b.um hg (b.um hg (b.um hg hg))
  have h₁ : Up v ((grids v).card:ℝ) (0.0003+(0.0003+(0.0003+0.0003))) := by
    simpa only [grids,Finset.card_product,Nat.cast_mul] using h₀
  have h₂ := Fits.cover b.toBase hi
    (fun l => ⋃ p ∈ grids v, piece n m B θ v z l p)
    (Set.Subset.rfl) fun l _ =>
      Fits.cover b.toBase h₁ (piece n m B θ v z l) Set.Subset.rfl fun p _ => ha l z b p
  exact Fits.by_cost h₂ (b.upper (b.up _) (by unfold cost outerPower; linarith))

end SixSeven.Flight.Twin

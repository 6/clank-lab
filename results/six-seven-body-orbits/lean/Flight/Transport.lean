import Flight.OuterCover
import Flight.Initial

/-! # Transport of the edge tests to a single merged phase and momentum -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set Metric
open scoped Classical
variable [Setting] {n : ℕ} {ι : Type} [Fintype ι]
    {m : Option ι → ℝ} {θ : Bool → ℝ} {B v z U V R S : ℝ} {p : Snapshot ι}
    {a : FullPhase (Option ι) × Space}

def sep (a : FullPhase (Option ι) × Space) (i j : Option ι) := a.1.1 j - a.1.1 i
def vel (a : FullPhase (Option ι) × Space) (i j : Option ι) := a.1.2 j - a.1.2 i

structure Transport (n : ℕ) (m : Option ι → ℝ) (B : ℝ) (θ : Bool → ℝ)
    (v z : ℝ) (p : Snapshot ι) (a : FullPhase (Option ι) × Space) : Prop where
  bin : Bin n v z
  frame : Frame m B (width v) a.1
  ball : ‖a.2‖ ≤ radius v z
  signs : ∀ b c, b ≠ c → θ b * θ c < 0
  ordinary : ∀ i j : ι,
    area (sep a (some i) (some j)) (vel a (some i) (some j)) = p.J (.inl i) (.inl j)
  speed : ∀ i j : ι, ‖vel a (some i) (some j)‖ ≤ width v
  slow : ∀ i j : ι, ‖p.V (.inl i) (.inl j)‖ ≤ speedCut v →
    ‖p.L (.inl i) (.inl j)‖ ≤ v^(0.42:ℝ) →
      ‖sep a (some i) (some j)‖ ≤ 2*v^(0.42:ℝ) ∧ ‖vel a (some i) (some j)‖ ≤ speedCut v
  far : ∀ i : ι, 1 ≤ ‖p.x (.inl i)-p.center‖ → 1/2 ≤ ‖sep a none (some i)‖
  target : ∀ (i : ι) b,
    let x := sep a none (some i)
    let u := vel a none (some i) + θ b • a.2
    ‖u‖ ≤ width v ∧ ∀ e f : Space, ‖e‖ = 1 → ‖f‖ = 1 →
      |wedge x u e f| ≤ 2*p.J (.inl i) (.inr b) + 1

structure Clear (n : ℕ) (m : Option ι → ℝ) (B : ℝ) (θ : Bool → ℝ)
    (v z : ℝ) (p : Snapshot ι) (a : FullPhase (Option ι) × Space) : Prop
    extends Transport n m B θ v z p a where
  outside : a ∉ outer n m B θ v z

structure Length (v : ℝ) (x : Space) (U : ℝ) : Prop where
  mem : U ∈ mesh v
  lo : v^(-60:ℝ) ≤ U
  hi : U ≤ 4*width v
  left : U/2 < ‖x‖
  right : ‖x‖ ≤ U

namespace Clear
variable (h : Clear n m B θ v z p a)
include h

lemma no (i j s : Option ι) (b c : Bool) (k : Kind)
    (hu : U ∈ mesh v) (hv : V ∈ mesh v) (hr : R ∈ mesh v) (hs : S ∈ mesh v) :
    ¬row n m B θ v z i j s b c U V (4*R) (4*S) a k := by
  intro hh
  apply h.outside
  refine mem_iUnion₂.mpr ⟨(i,j,s,b,c,k),Finset.mem_univ _,mem_iUnion₂.mpr ⟨(U,V,R,S),?_,hh⟩⟩
  simp only [grids,Finset.mem_product]
  exact ⟨hu,hv,hr,hs⟩

lemma start : ∃ x, x ∈ mesh v := by
  have hv := h.bin.pos
  have hh : v^(-60:ℝ) ≤ v^3 := (h.bin.upper (h.bin.up (-60)) (by norm_num : (-60:ℝ) ≤ 3)).2.trans_eq
    (by norm_cast)
  obtain ⟨x,hx,_⟩ := mesh_covers hv hh le_rfl
  exact ⟨x,hx⟩

lemma upper (i j : Option ι) : ‖sep a i j‖ ≤ 2*width v := by
  have hu := (le_max_left _ _).trans (show max ‖a.1.1‖ ‖a.1.2‖ ≤ width v from h.frame.cap)
  rw [two_mul]
  exact (norm_sub_le _ _).trans (add_le_add ((norm_le_pi_norm _ _).trans hu)
    ((norm_le_pi_norm _ _).trans hu))

lemma length {i j : Option ι} (hij : i ≠ j) : ∃ U, Length v (sep a i j) U := by
  obtain ⟨x,hx⟩ := h.start
  have hl : v^(-60:ℝ) ≤ ‖sep a i j‖ := by
    by_contra! hs
    exact h.no i j none false false .cutoff hx hx hx hx
      ⟨hij,⟨h.frame.x,h.frame.p,h.frame.spin,h.frame.cap,hs.le⟩,mem_closedBall_zero_iff.mpr h.ball⟩
  have hu := h.upper i j
  have hw : 2*width v ≤ v^3 := h.bin.le (h.bin.um h.bin.two h.bin.w)
    (h.bin.dn h.bin.low 3) (by norm_num)
  obtain ⟨U,hU,h₁,h₂⟩ := mesh_covers h.bin.pos hl (hu.trans hw)
  exact ⟨U,hU,hl.trans h₂,by linarith,h₁,h₂⟩

lemma ow (i j : ι) (e f : Space) (he : ‖e‖ = 1) (hf : ‖f‖ = 1) :
    |wedge (sep a (some i) (some j)) (vel a (some i) (some j)) e f| ≤
      2*p.J (.inl i) (.inl j) := by
  rw [← h.ordinary]
  exact wedge_area _ _ _ _ he hf

lemma ordinary_large {i j : ι} (hij : i ≠ j) :
    v^(-delta n) < p.J (.inl i) (.inl j) := by
  by_contra! ht
  obtain ⟨x,hx⟩ := h.start
  exact h.no (some i) (some j) none false false .ordinary hx hx hx hx
    ⟨fun e => hij (Option.some.inj e),edge_of_frame h.frame (h.upper _ _)
      (fun e f he hf => (h.ow _ _ e f he hf).trans (by linarith)),mem_closedBall_zero_iff.mpr h.ball⟩

lemma slow_large {i j : ι} (hij : i ≠ j) (hj : p.J (.inl i) (.inl j) ≤ v^(0.04:ℝ))
    (hw : ‖p.V (.inl i) (.inl j)‖ ≤ speedCut v) : v^(0.42:ℝ) < ‖p.L (.inl i) (.inl j)‖ := by
  by_contra! ht
  obtain ⟨x,hx⟩ := h.start
  obtain ⟨hl,hv⟩ := h.slow i j hw ht
  have hh := edge_of_frame h.frame hl (R := 2*v^(0.04:ℝ))
    (fun e f he hf => (h.ow _ _ e f he hf).trans (by linarith))
  exact h.no (some i) (some j) none false false .delayed hx hx hx hx
    ⟨fun e => hij (Option.some.inj e),⟨hh.1,hv,hh.2.2⟩,mem_closedBall_zero_iff.mpr h.ball⟩

lemma fire {i : ι} {b : Bool} (hu : Length v (sep a none (some i)) U)
    (hr : 2*p.J (.inl i) (.inr b)+1 ≤ R) :
    shot none (some i) (θ b) (radius v z) (width v) U R a :=
  ⟨⟨hu.left,h.ball,fun e f he hf => ((h.target i b).2 e f he hf).trans hr⟩,
    hu.right,(h.target i b).1⟩

lemma target_large (i : ι) (b : Bool) : v^(beta n z) < p.J (.inl i) (.inr b) := by
  by_contra! ht
  obtain ⟨U,hu⟩ := h.length (show none ≠ some i by simp)
  have hb := (exponents n h.bin.lo).2.2.1
  have hp : 1 ≤ v^(beta n z) := h.bin.le h.bin.u1 (h.bin.down _) (by linarith)
  have he : 2*2*v^(beta n z) ≤ singleFee n v z :=
    h.bin.le (h.bin.um (h.bin.um h.bin.two h.bin.two) (h.bin.up _)) (h.bin.down _) (by linarith)
  exact h.no none (some i) none b b .target hu.mem hu.mem hu.mem hu.mem
    ⟨by simp,(Real.rpow_pos_of_pos h.bin.pos _).trans_le hu.lo,h.frame,h.fire hu (by linarith)⟩

end Clear
end SixSeven.Flight.Twin

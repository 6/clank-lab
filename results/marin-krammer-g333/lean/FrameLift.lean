import Overlap

/- Transport an arbitrary initial series matrix.
   A lift obeys the endpoint law on every interval in every regular ball,
   even intervals straddling the chosen subdivision. -/
namespace Marin.Paths
open Metric Set Rigidity
open Explicit (Mat)
open scoped unitInterval
noncomputable section
set_option maxHeartbeats 600000
local notation "M₀" => Mat (PowerSeries ℂ)

structure Patch where
  c : V
  ρ : ℝ
  reg : ∀ z ∈ ball c ρ, Regular z

def Patch.dom (B : Patch) : Set X := Subtype.val ⁻¹' ball B.c B.ρ

lemma Patch.op (B : Patch) : IsOpen B.dom := isOpen_ball.preimage continuous_subtype_val

lemma Patch.cover (x : X) : ∃ B : Patch, x ∈ B.dom := by
  have op : IsOpen {v | Regular v} := by
    unfold Regular
    simp only [setOf_and]
    repeat' first | apply IsOpen.inter | apply isOpen_ne_fun
    all_goals fun_prop
  obtain ⟨ρ,pos,h⟩ := Metric.isOpen_iff.mp op x.val x.property
  exact ⟨⟨x.val,ρ,fun _ hz => h hz⟩,mem_ball_self pos⟩

variable (r : Root) (m : ℂ)

def Patch.move (B : Patch) (x y : X) (P : M₀) : M₀ :=
  ballSeries r m B.c y.val * (↑(ball_unit r m B.c x.val).unit⁻¹ * P)

lemma Patch.recover (B : Patch) (x : X) (P : M₀) :
    B.move r m x x P = P := by
  have h : ballSeries r m B.c x.val * (↑(ball_unit r m B.c x.val).unit⁻¹ : M₀) = 1 :=
    (ball_unit r m B.c x.val).unit.val_inv
  rw [Patch.move,← mul_assoc,h,one_mul]

lemma Patch.act (B : Patch) (x y : X) (P : M₀) :
    B.move r m x y (ballSeries r m B.c x.val * P) = ballSeries r m B.c y.val * P := by
  have h : (↑(ball_unit r m B.c x.val).unit⁻¹ : M₀) * ballSeries r m B.c x.val = 1 :=
    (ball_unit r m B.c x.val).unit.inv_val
  rw [Patch.move,← mul_assoc (↑(ball_unit r m B.c x.val).unit⁻¹ : M₀),h,one_mul]

lemma Patch.chain (B : Patch) (x y z : X) (P : M₀) :
    B.move r m y z (B.move r m x y P) = B.move r m x z P :=
  B.act r m y z _

lemma Patch.change {B C : Patch} {x y : X} (hx : x ∈ B.dom) (hy : y ∈ B.dom)
    (kx : x ∈ C.dom) (ky : y ∈ C.dom) (P : M₀) :
    B.move r m x y P = C.move r m x y P :=
  ball_overlap r m B.reg C.reg (x := x.val) (y := y.val) ⟨hx,kx⟩ ⟨hy,ky⟩
    ((B.recover r m x P).trans (C.recover r m x P).symm)

def LiftTo (p : I → X) (U : I → M₀) (t : I) : Prop :=
  ∀ (B : Patch) (a b : I), a ≤ b → b ≤ t → MapsTo p (Icc a b) B.dom →
    U b = B.move r m (p a) (p b) (U a)

abbrev FrameLift (p : I → X) (U : I → M₀) := LiftTo r m p U 1

variable {p : I → X} {U W : I → M₀}

private lemma extendLift {a b : I} (le : a ≤ b) (old : LiftTo r m p U a)
    (B : Patch) (inside : MapsTo p (Icc a b) B.dom) :
    ∃ W, LiftTo r m p W b ∧ W 0 = U 0 := by
  let W := fun s => if s ≤ a then U s else B.move r m (p a) (p s) (U a)
  have left (s) (h : s ≤ a) : W s = U s := if_pos h
  have right (s) (h : a ≤ s) : W s = B.move r m (p a) (p s) (U a) := by
    rcases h.eq_or_lt with e|e
    · subst s; rw [left _ le_rfl,B.recover]
    · exact if_neg (not_le.mpr e)
  refine ⟨W,?_,left 0 bot_le⟩
  intro C s t st tb sub
  by_cases ta : t ≤ a
  · rw [left t ta,left s (st.trans ta)]
    exact old C s t st ta sub
  have at' := le_of_not_ge ta
  have ht : p t ∈ B.dom := inside ⟨at',tb⟩
  have kt : p t ∈ C.dom := sub (right_mem_Icc.mpr st)
  rw [right t at']
  rcases le_total s a with sa|sa
  · rw [left s sa,Patch.change r m (inside (left_mem_Icc.mpr le)) ht (sub ⟨sa,at'⟩) kt,
      old C s a sa le_rfl (fun _ h => sub ⟨h.1,h.2.trans at'⟩),C.chain]
  · rw [right s sa,← Patch.change r m (inside ⟨sa,st.trans tb⟩) ht
      (sub (left_mem_Icc.mpr st)) kt,B.chain]

private lemma subdivision (hp : Continuous p) :
    ∃ t : ℕ → I, t 0 = 0 ∧ Monotone t ∧ (∃ n, t n = 1) ∧
      ∀ k, ∃ B : Patch, MapsTo p (Icc (t k) (t (k+1))) B.dom := by
  obtain ⟨t,start,inc,⟨n,stop⟩,sub⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun B : Patch => p ⁻¹' B.dom) (fun B => B.op.preimage hp)
    (fun s _ => mem_iUnion.mpr (Patch.cover (p s)))
  exact ⟨t,start,inc,⟨n,stop n le_rfl⟩,sub⟩

theorem lift_exists (hp : Continuous p) (P : M₀) :
    ∃ U, FrameLift r m p U ∧ U 0 = P := by
  obtain ⟨t,start,inc,⟨n,stop⟩,sub⟩ := subdivision hp
  have build (k) : ∃ U, LiftTo r m p U (t k) ∧ U 0 = P := by
    induction k with
    | zero =>
      rw [start]
      refine ⟨fun _ => P,?_,rfl⟩
      intro B a b ab hb _
      obtain rfl := ab.antisymm (hb.trans bot_le)
      exact (B.recover r m _ P).symm
    | succ k ih =>
      obtain ⟨U,hU,e⟩ := ih
      obtain ⟨B,hB⟩ := sub k
      obtain ⟨W,hW,f⟩ := extendLift r m (inc k.le_succ) hU B hB
      exact ⟨W,hW,f.trans e⟩
  simpa only [stop,FrameLift] using build n

theorem lift_unique (hp : Continuous p) (u : FrameLift r m p U)
    (w : FrameLift r m p W) (e : U 0 = W 0) : U = W := by
  obtain ⟨t,start,inc,⟨n,stop⟩,sub⟩ := subdivision hp
  have same (k) : ∀ s ≤ t k, U s = W s := by
    induction k with
    | zero =>
      rw [start]
      intro s hs
      rwa [hs.antisymm bot_le]
    | succ k ih =>
      intro s hs
      rcases le_total s (t k) with h|h
      · exact ih s h
      obtain ⟨B,hB⟩ := sub k
      have small : MapsTo p (Icc (t k) s) B.dom := fun _ ht => hB ⟨ht.1,ht.2.trans hs⟩
      rw [u B _ _ h le_top small,w B _ _ h le_top small,ih _ le_rfl]
  exact funext fun s => same n s (stop.symm ▸ (show s ≤ (1:I) from le_top))

#print axioms lift_exists
#print axioms lift_unique
end
end Marin.Paths

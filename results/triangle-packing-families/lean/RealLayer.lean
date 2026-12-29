import Rows

/-! The paper's layers in (x,q) coordinates, with physical height q√3.
In particular the origin of the flat columns starts as an arbitrary real. -/
namespace TrianglePacking
noncomputable section
namespace RealLayer

abbrev XY := ℝ × ℝ

def sep (a b : XY) := 1 ≤ (a.1-b.1)^2+3*(a.2-b.2)^2
def col (a : XY) := a.1-a.2
def flat (c : ℝ) (i r : ℤ) : XY := (c+i+(r : ℝ)/2,(r : ℝ)/2)
def lifted (ε : ℝ) (i r : ℤ) : XY := (i+((r : ℝ)+ε)/2,((r : ℝ)+ε)/2)

theorem column_bound (a b : XY) :
    3/4*(col a-col b)^2 ≤ (a.1-b.1)^2+3*(a.2-b.2)^2 := by
  unfold col
  nlinarith [sq_nonneg ((a.1-b.1-(a.2-b.2))/2+2*(a.2-b.2))]

structure IsLayer (M R : ℕ) (ε : ℝ) (P : Finset XY) : Prop where
  rows : 1 ≤ R
  excess : 0 ≤ ε ∧ ε ≤ 1
  grid : ∃ V : ℤ, 0 < V ∧ (∃ F : ℤ, (F : ℝ) = V*ε) ∧
    ∀ a ∈ P, ∃ x q : ℤ, (x : ℝ) = 2*V*a.1 ∧ (q : ℝ) = 2*V*a.2
  wall : ∀ a ∈ P, 0 ≤ a.2 ∧ a.2 ≤ a.1 ∧ a.1+a.2 ≤ (M : ℝ)-1+ε
  below : ∀ a ∈ P, a.2 < (R+ε)/2
  apart : ∀ a ∈ P, ∀ b ∈ P, a ≠ b → sep a b
  upper : ∀ a ∈ P, ∀ r : ℤ, r = R ∨ r = R+1 → ∀ i : ℤ, 0 ≤ i → i ≤ M-1-r →
    sep a (lifted ε i r)
  strip : ∃ c : ℝ,
    (∀ i r : ℤ, 0 ≤ i → i ≤ 7 → 0 ≤ r → r < R → flat c i r ∈ P) ∧
    ∀ a ∈ P, c-1 < col a → col a < c+8 →
      ∃ i r : ℤ, 0 ≤ i ∧ i ≤ 7 ∧ 0 ≤ r ∧ r < R ∧ a = flat c i r

private def Rep (V : ℤ) (a : XY) (p : Pt) : Prop :=
  (p.1 : ℝ) = 2*V*col a ∧ (p.2 : ℝ) = 2*V*a.2

variable {V F C : ℤ} {c ε : ℝ} {a b : XY} {p q : Pt}

private theorem Rep.unique (hp : Rep V a p) (hq : Rep V a q) : p = q :=
  Prod.ext (Int.cast_injective (hp.1.trans hq.1.symm)) (Int.cast_injective (hp.2.trans hq.2.symm))

private theorem Rep.point (hv : 0 < (V : ℝ)) (hp : Rep V a p) (hq : Rep V b p) : a = b := by
  have hc := mul_left_cancel₀ (by positivity : 2*(V : ℝ) ≠ 0) (hp.1.symm.trans hq.1)
  have hy := mul_left_cancel₀ (by positivity : 2*(V : ℝ) ≠ 0) (hp.2.symm.trans hq.2)
  unfold col at hc
  exact Prod.ext (by linarith) hy

private theorem Rep.distance (hp : Rep V a p) (hq : Rep V b q) (h : sep a b) :
    4*(V*V) ≤ d2 p q := by
  suffices 4*((V : ℝ)*V) ≤ (d2 p q : ℝ) by exact_mod_cast this
  unfold sep at h
  unfold d2
  push_cast
  rw [hp.1,hp.2,hq.1,hq.2]
  unfold col
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (2*(V : ℝ)))]

private theorem rep_flat (hc : (C : ℝ) = 2*V*c) (i r : ℤ) :
    Rep V (flat c i r) (C+2*V*i,r*V) := by
  simp only [Rep,flat,col]
  push_cast
  rw [hc]
  constructor <;> ring

private theorem rep_lifted (hf : (F : ℝ) = V*ε) (i r : ℤ) :
    Rep V (lifted ε i r) (2*V*i,r*V+F) := by
  simp only [Rep,lifted,col]
  push_cast
  rw [hf]
  constructor <;> ring

private def encode (V : ℤ) (a : XY) : Pt := (⌊2*V*col a⌋,⌊2*V*a.2⌋)

private theorem encoded (h : ∃ x q : ℤ, (x : ℝ) = 2*V*a.1 ∧ (q : ℝ) = 2*V*a.2) :
    Rep V a (encode V a) := by
  obtain ⟨x,q,hx,hq⟩ := h
  have he : 2*V*col a = ((x-q : ℤ) : ℝ) := by
    rw [col,mul_sub,← hx,← hq,Int.cast_sub]
  simp only [Rep,encode,he,← hq,Int.floor_intCast,and_self]


theorem IsLayer.integer {M R : ℕ} {P : Finset XY} (h : IsLayer M R ε P) :
    ∃ (V F C : ℤ) (Q : Finset Pt), Layer V M R F C Q ∧
      Q.card = P.card ∧ (F : ℝ) / V = ε := by
  classical
  obtain ⟨V,hv,⟨F,hf⟩,grid⟩ := h.grid
  obtain ⟨c,flatP,gapP⟩ := h.strip
  have hv' : 0 < (V : ℝ) := by exact_mod_cast hv
  have hr := h.rows
  let C := (encode V (flat c 0 0)).1
  have hc : (C : ℝ) = 2*V*c := by
    simpa [flat,col,C] using (encoded (grid _ (flatP 0 0 le_rfl (by decide) le_rfl (by omega)))).1
  let Q := P.image (encode V)
  have hrep (p : Pt) (hp : p ∈ Q) : ∃ a ∈ P, Rep V a p := by
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hp
    exact ⟨a,ha,encoded (grid _ ha)⟩
  have hcard : Q.card = P.card := by
    apply Finset.card_image_of_injOn
    intro a ha b hb he
    exact Rep.point hv' (encoded (grid a ha)) (he.symm ▸ encoded (grid b hb) : Rep V b (encode V a))
  refine ⟨V,F,C,Q,?_,hcard,(div_eq_iff hv'.ne').mpr (hf.trans (mul_comm _ _))⟩
  have hf0 : 0 ≤ F := by
    have : (0 : ℝ) ≤ F := hf.symm ▸ mul_nonneg hv'.le h.excess.1
    exact_mod_cast this
  have hf1 : F ≤ V := by
    have : (F : ℝ) ≤ V := hf.symm ▸ mul_le_of_le_one_right hv'.le h.excess.2
    exact_mod_cast this
  have wall (p : Pt) (hp : p ∈ Q) :
      0 ≤ p.2 ∧ 0 ≤ p.1 ∧ p.1+2*p.2 ≤ ((M : ℤ)-1)*(2*V)+2*F := by
    obtain ⟨a,ha,hp⟩ := hrep p hp
    obtain ⟨hy,hx,hz⟩ := h.wall a ha
    suffices 0 ≤ (p.2 : ℝ) ∧ 0 ≤ (p.1 : ℝ) ∧
        (p.1 : ℝ)+2*p.2 ≤ ((M : ℝ)-1)*(2*V)+2*F by exact_mod_cast this
    rw [hp.2,hp.1,col,hf]
    exact ⟨by positivity,mul_nonneg (by positivity) (sub_nonneg.mpr hx),
      by linarith [mul_le_mul_of_nonneg_left hz hv'.le]⟩
  have flats (i r : ℤ) (hi : 0 ≤ i) (hi' : i ≤ 7) (hr : 0 ≤ r) (hr' : r < R) :
      (C+2*V*i,r*V) ∈ Q := by
    have hm := flatP i r hi hi' hr hr'
    exact Finset.mem_image.mpr ⟨_,hm,(encoded (grid _ hm)).unique (rep_flat hc i r)⟩
  refine ⟨hv,hf0,hf1,hr,flat_width hv hf1 hr (fun p hp => (wall p hp).2) flats,
    wall,?_,?_,?_,flats,?_⟩
  · intro p hp
    obtain ⟨a,ha,hp⟩ := hrep p hp
    suffices (p.2 : ℝ) < R*(V : ℝ)+F by exact_mod_cast this
    rw [hp.2,hf]
    linarith [mul_lt_mul_of_pos_left (h.below a ha) hv']
  · intro p hp q hq hn
    obtain ⟨a,ha,hp⟩ := hrep p hp
    obtain ⟨b,hb,hq⟩ := hrep q hq
    exact hp.distance hq (h.apart a ha b hb (by rintro rfl; exact hn (hp.unique hq)))
  · intro p hp r hr i hi hi'
    obtain ⟨a,ha,hp⟩ := hrep p hp
    exact hp.distance (rep_lifted hf i r) (h.upper a ha r hr i hi hi')
  · intro p hp hlo hhi
    obtain ⟨a,ha,hp⟩ := hrep p hp
    have hl : (C : ℝ)-2*V < p.1 := by exact_mod_cast hlo
    have hu : (p.1 : ℝ) < C+8*(2*(V : ℝ)) := by exact_mod_cast hhi
    rw [hc,hp.1] at hl hu
    obtain ⟨i,r,hi,hi',hr,hr',rfl⟩ := gapP a ha
      (by apply lt_of_mul_lt_mul_left _ hv'.le; linarith)
      (by apply lt_of_mul_lt_mul_left _ hv'.le; linarith)
    exact ⟨i,r,hi,hi',hr,hr',hp.unique (rep_flat hc i r)⟩

/-- Lemma 6 with the original grid conditions and no extra width assumption. -/
theorem stretch {M R g : ℕ} {P : Finset XY} (h : IsLayer M R ε P)
    (hg : P.card = (∑ r ∈ Finset.range R, (M-r)) + g) (m : ℕ) (hm : M ≤ m) :
    L (T m+g) ≤ (m : ℝ)-1+ε := by
  obtain ⟨V,F,C,Q,hl,hq,he⟩ := h.integer
  simpa only [he] using stretch_le hl g (hq.trans hg) m hm

private def decode (V : ℤ) (p : Pt) : XY :=
  (((p.1 : ℝ)+p.2)/(2*V),(p.2 : ℝ)/(2*V))

private theorem decoded (hv : 0 < (V : ℝ)) (p : Pt) : Rep V (decode V p) p := by
  simp only [Rep,col,decode]
  constructor <;> field_simp
  ring

private theorem Rep.apart (hv : 0 < (V : ℝ)) (hp : Rep V a p) (hq : Rep V b q)
    (hd : 4*(V*V) ≤ d2 p q) : sep a b := by
  have hi : 4*((V : ℝ)*V) ≤ (d2 p q : ℝ) := by exact_mod_cast hd
  unfold d2 at hi
  push_cast at hi
  rw [hp.1,hp.2,hq.1,hq.2] at hi
  unfold col at hi
  unfold sep
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos (by positivity : 0 < 2*(V : ℝ)))
  linarith only [hi]

/-- An integer certificate gives a layer in the original coordinates. -/
theorem of_integer {M R : ℕ} {Q : Finset Pt} (h : Layer V M R F C Q) :
    ∃ P : Finset XY, IsLayer M R ((F : ℝ)/V) P ∧ P.card = Q.card := by
  classical
  let ε := (F : ℝ)/V
  let c := (C : ℝ)/(2*V)
  have hv : 0 < (V : ℝ) := by exact_mod_cast h.V_pos
  have hf : (F : ℝ) = V*ε := by unfold ε; field_simp
  have hc : (C : ℝ) = 2*V*c := by unfold c; field_simp
  let P := Q.image (decode V)
  have hrep (a : XY) (ha : a ∈ P) : ∃ p ∈ Q, Rep V a p := by
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨p,hp,decoded hv p⟩
  have hcard : P.card = Q.card := by
    apply Finset.card_image_of_injOn
    intro p _ q _ he
    exact (decoded hv p).unique (he.symm ▸ decoded hv q : Rep V (decode V p) q)
  have h0 : (0 : ℝ) ≤ F := by exact_mod_cast h.F_nonneg
  have h1 : (F : ℝ) ≤ V := by exact_mod_cast h.F_le
  refine ⟨P,⟨h.R_pos,⟨by positivity, (div_le_iff₀ hv).mpr (by linarith)⟩,
    ⟨V,h.V_pos,⟨F,hf⟩,?_⟩,?_,?_,?_,?_,⟨c,?_,?_⟩⟩,hcard⟩
  · intro a ha
    obtain ⟨p,_,hp⟩ := hrep a ha
    refine ⟨p.1+p.2,p.2,?_,hp.2⟩
    rw [Int.cast_add,hp.1,hp.2,col]
    ring
  · intro a ha
    obtain ⟨p,hp,hpa⟩ := hrep a ha
    have hw : 0 ≤ (p.2 : ℝ) ∧ 0 ≤ (p.1 : ℝ) ∧
        (p.1 : ℝ)+2*p.2 ≤ ((M : ℝ)-1)*(2*V)+2*F := by exact_mod_cast h.wall p hp
    rw [hpa.1,hpa.2,col,hf] at hw
    change 0 ≤ a.2 ∧ a.2 ≤ a.1 ∧ a.1+a.2 ≤ (M : ℝ)-1+ε
    refine ⟨?_,?_,?_⟩ <;> apply le_of_mul_le_mul_left _ hv <;> linarith
  · intro a ha
    obtain ⟨p,hp,hpa⟩ := hrep a ha
    have hh : (p.2 : ℝ) < R*(V : ℝ)+F := by exact_mod_cast h.below p hp
    rw [hpa.2,hf] at hh
    change a.2 < ((R : ℝ)+ε)/2
    apply lt_of_mul_lt_mul_left _ hv.le
    linarith
  · intro a ha b hb hn
    obtain ⟨p,hp,hpa⟩ := hrep a ha
    obtain ⟨q,hq,hqb⟩ := hrep b hb
    exact hpa.apart hv hqb (h.sep p hp q hq (by rintro rfl; exact hn (hpa.point hv hqb)))
  · intro a ha r hr i hi hi'
    obtain ⟨p,hp,hpa⟩ := hrep a ha
    exact hpa.apart hv (rep_lifted hf i r) (h.lat p hp r hr i hi hi')
  · intro i r hi hi' hr hr'
    exact Finset.mem_image.mpr ⟨_,h.flat i r hi hi' hr hr',
      (decoded hv _).point hv (rep_flat hc i r)⟩
  · intro a ha hlo hhi
    obtain ⟨p,hp,hpa⟩ := hrep a ha
    have hl : C-2*V < p.1 := by
      suffices (C : ℝ)-2*V < p.1 by exact_mod_cast this
      rw [hc,hpa.1]
      linarith [mul_lt_mul_of_pos_left hlo hv]
    have hu : p.1 < C+8*(2*V) := by
      suffices (p.1 : ℝ) < C+8*(2*(V : ℝ)) by exact_mod_cast this
      rw [hc,hpa.1]
      linarith [mul_lt_mul_of_pos_left hhi hv]
    obtain ⟨i,r,hi,hi',hr,hr',rfl⟩ := h.gap p hp hl hu
    exact ⟨i,r,hi,hi',hr,hr',hpa.point hv (rep_flat hc i r)⟩

end RealLayer
end
end TrianglePacking

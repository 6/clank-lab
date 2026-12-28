import Mathlib

/-!
Coloured cube complexes, their cellular chains, and the homological half of Morse theory at a
half-integral level, proved with no cited input.

A cube carries a finite set of colours (its directions). Its two faces in direction `i` are
`d false i` (the lower one) and `d true i` (the upper one). `ht` is the height of the lowest
vertex, and an edge raises the height by one. Values of `d` outside the colour set are junk.
-/

open Finset

namespace CdTwo

structure CubeCx (ι : Type) [LinearOrder ι] where
  Cube : Type
  col : Cube → Finset ι
  d : Bool → ι → Cube → Cube
  ht : Cube → ℤ
  col_d : ∀ ε i c, i ∈ col c → col (d ε i c) = (col c).erase i
  d_comm : ∀ ε δ i j c, i ∈ col c → j ∈ col c → i ≠ j → d ε i (d δ j c) = d δ j (d ε i c)
  ht_bot : ∀ i c, i ∈ col c → ht (d false i c) = ht c
  ht_top : ∀ i c, i ∈ col c → ht (d true i c) = ht c + 1

namespace CubeCx

variable {ι : Type} [LinearOrder ι] (X : CubeCx ι)

/-- Height of the highest vertex. -/
def top (c : X.Cube) : ℤ := X.ht c + (X.col c).card

/-- Finite integral chains, all dimensions together. -/
abbrev Ch := X.Cube →₀ ℤ

/-- The sign of direction `i` in the colour set `S`. -/
def sgn (S : Finset ι) (i : ι) : ℤ := (-1) ^ (S.filter (· < i)).card

/-- Signed sum of the lower (`false`) or upper (`true`) faces. -/
noncomputable def face (ε : Bool) : X.Ch →ₗ[ℤ] X.Ch :=
  Finsupp.lsum ℤ fun c => LinearMap.toSpanSingleton ℤ _
    (∑ i ∈ X.col c, Finsupp.single (X.d ε i c) (sgn (X.col c) i))

/-- The cellular boundary. -/
noncomputable def bd : X.Ch →ₗ[ℤ] X.Ch := X.face true - X.face false

/-- Sum of the coefficients on vertices. -/
noncomputable def aug : X.Ch →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ fun c => LinearMap.toSpanSingleton ℤ _ (if X.col c = ∅ then 1 else 0)

lemma face_single (ε : Bool) (c : X.Cube) (a : ℤ) : X.face ε (Finsupp.single c a) =
    a • ∑ i ∈ X.col c, Finsupp.single (X.d ε i c) (sgn (X.col c) i) := by
  simp [face]

lemma aug_single (c : X.Cube) (a : ℤ) :
    X.aug (Finsupp.single c a) = if X.col c = ∅ then a else 0 := by
  simp [aug]

lemma sgn_swap (S : Finset ι) {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (h : i ≠ j) :
    sgn S i * sgn (S.erase i) j = -(sgn S j * sgn (S.erase j) i) := by
  wlog hij : i < j generalizing i j
  · rw [this hj hi h.symm (lt_of_le_of_ne (not_lt.mp hij) h.symm), neg_neg]
  have h1 : (S.erase j).filter (· < i) = S.filter (· < i) := by
    ext x; simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨⟨_, a⟩, b⟩; exact ⟨a, b⟩
    · rintro ⟨a, b⟩; exact ⟨⟨(b.trans hij).ne, a⟩, b⟩
  have h2 : (S.erase i).filter (· < j) = (S.filter (· < j)).erase i := by
    ext x; simp only [mem_filter, mem_erase]; tauto
  have h3 : i ∈ S.filter (· < j) := by simp [hi, hij]
  have h4 := card_erase_add_one h3
  unfold sgn
  rw [h1, h2, ← h4, pow_succ]; ring

/-- The two face maps anticommute with themselves and with each other. -/
lemma face_face (ε δ : Bool) (x : X.Ch) : X.face ε (X.face δ x) = -X.face δ (X.face ε x) := by
  have key : ∀ c : X.Cube, X.face ε (X.face δ (Finsupp.single c 1)) =
      -X.face δ (X.face ε (Finsupp.single c 1)) := by
    intro c
    set S := X.col c with hS
    let F : Bool → Bool → ι → ι → X.Ch := fun ε δ i j =>
      Finsupp.single (X.d ε j (X.d δ i c)) (sgn S i * sgn (S.erase i) j)
    have e : ∀ ε δ, X.face ε (X.face δ (Finsupp.single c 1)) =
        ∑ i ∈ S, ∑ j ∈ S.erase i, F ε δ i j := by
      intro ε δ
      rw [face_single, one_smul, map_sum]
      refine sum_congr rfl fun i hi => ?_
      rw [face_single, X.col_d δ i c hi, smul_sum]
      refine sum_congr rfl fun j _ => ?_
      simp [F, hS]
    have swap : ∀ ε δ, ∑ i ∈ S, ∑ j ∈ S.erase i, F ε δ i j =
        -∑ i ∈ S, ∑ j ∈ S.erase i, F δ ε i j := by
      intro ε δ
      rw [sum_sigma', sum_sigma', ← sum_neg_distrib]
      refine sum_bij' (fun p _ => ⟨p.2, p.1⟩) (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨i, j⟩ h; simp only [mem_sigma, mem_erase] at h ⊢; exact ⟨h.2.2, h.2.1.symm, h.1⟩
      · rintro ⟨i, j⟩ h; simp only [mem_sigma, mem_erase] at h ⊢; exact ⟨h.2.2, h.2.1.symm, h.1⟩
      · intros; rfl
      · intros; rfl
      · rintro ⟨i, j⟩ h
        simp only [mem_sigma, mem_erase] at h
        simp only [F]
        rw [X.d_comm ε δ j i c h.2.2 h.1 h.2.1, sgn_swap S h.1 h.2.2 h.2.1.symm,
          Finsupp.single_neg]
    rw [e, e, swap]
  have : X.face ε ∘ₗ X.face δ = -(X.face δ ∘ₗ X.face ε) := by
    apply Finsupp.lhom_ext'; intro c; apply LinearMap.ext_ring; simpa using key c
  exact congrArg (fun g : X.Ch →ₗ[ℤ] X.Ch => g x) this

lemma face_sq (ε : Bool) (x : X.Ch) : X.face ε (X.face ε x) = 0 :=
  self_eq_neg.mp (X.face_face ε ε x)

/-- The boundary of a boundary is zero. -/
lemma bd_bd (x : X.Ch) : X.bd (X.bd x) = 0 := by
  simp only [bd, LinearMap.sub_apply, map_sub, face_sq, X.face_face false true]
  simp

/-! ### Supports and heights -/

/-- Chains supported on a set of cubes. -/
abbrev on (P : Set X.Cube) : Submodule ℤ X.Ch := Finsupp.supported ℤ ℤ P

lemma face_on {P Q : Set X.Cube} (ε : Bool)
    (h : ∀ c ∈ P, ∀ i ∈ X.col c, X.d ε i c ∈ Q) {x : X.Ch} (hx : x ∈ X.on P) :
    X.face ε x ∈ X.on Q := by
  replace hx : x ∈ Submodule.span ℤ ((fun c => Finsupp.single c (1 : ℤ)) '' P) := by
    rwa [← Finsupp.supported_eq_span_single]
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    rw [face_single, one_smul]
    exact Submodule.sum_mem _ fun i hi => Finsupp.single_mem_supported _ _ (h c hc i hi)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

lemma on_disjoint {P Q : Set X.Cube} (h : Disjoint P Q) {x : X.Ch}
    (hP : x ∈ X.on P) (hQ : x ∈ X.on Q) : x = 0 :=
  (Submodule.disjoint_def.mp (Finsupp.disjoint_supported_supported h)) x hP hQ

lemma on_mono {P Q : Set X.Cube} (h : P ⊆ Q) {x : X.Ch} (hP : x ∈ X.on P) : x ∈ X.on Q :=
  Finsupp.supported_mono h hP

lemma split (P : Set X.Cube) (x : X.Ch) :
    ∃ y z, y ∈ X.on P ∧ z ∈ X.on Pᶜ ∧ x = y + z ∧
      (∀ Q, x ∈ X.on Q → y ∈ X.on (P ∩ Q) ∧ z ∈ X.on (Pᶜ ∩ Q)) := by
  classical
  refine ⟨x.filter (· ∈ P), x.filter (· ∉ P), ?_, ?_, (Finsupp.filter_add_filter_not x _).symm, ?_⟩
  · intro c hc; simp at hc; exact hc.2
  · intro c hc; simp at hc; exact hc.2
  · intro Q hQ
    refine ⟨fun c hc => ?_, fun c hc => ?_⟩ <;> simp at hc
    · exact ⟨hc.2, hQ (by simpa using hc.1)⟩
    · exact ⟨hc.2, hQ (by simpa using hc.1)⟩

lemma top_d_true {i : ι} {c : X.Cube} (h : i ∈ X.col c) : X.top (X.d true i c) = X.top c := by
  have := card_erase_add_one h
  unfold top; rw [X.ht_top i c h, X.col_d _ i c h]; push_cast [← this]; ring

lemma top_d_false {i : ι} {c : X.Cube} (h : i ∈ X.col c) :
    X.top (X.d false i c) = X.top c - 1 := by
  have := card_erase_add_one h
  unfold top; rw [X.ht_bot i c h, X.col_d _ i c h]; push_cast [← this]; ring

lemma ht_le_top (c : X.Cube) : X.ht c ≤ X.top c := by unfold top; omega

/-- Homological condition on all descending (`true`) or all ascending (`false`) links at once:
the complex of cubes with a given highest (lowest) vertex is exact. -/
def LinkExact (ε : Bool) : Prop := ∀ x, X.face ε x = 0 → ∃ y, X.face ε y = x

/-- Pushing down: a chain whose boundary lies at height at most `t` can be replaced by one
that itself lies at height at most `t`. -/
lemma push_down (h : X.LinkExact true) (t : ℤ) (n : ℕ) : ∀ y : X.Ch,
    y ∈ X.on {c | X.top c ≤ t + n} → X.bd y ∈ X.on {c | X.top c ≤ t} →
    ∃ y' ∈ X.on {c | X.top c ≤ t}, X.bd y' = X.bd y := by
  induction n with
  | zero => intro y hy _; exact ⟨y, by simpa using hy, rfl⟩
  | succ n ih =>
    intro y hy hb
    set k : ℤ := t + (n + 1 : ℕ) with hk
    obtain ⟨a, b, ha, hb', rfl, hs⟩ := X.split {c | X.top c = k} y
    have hb'' : b ∈ X.on {c | X.top c ≤ k - 1} :=
      X.on_mono (fun c hc => by
        have h1 : X.top c ≠ k := hc.1
        have h2 : X.top c ≤ k := hc.2
        show X.top c ≤ k - 1; omega) (hs _ hy).2
    have t1 : X.face true a = 0 := by
      apply X.on_disjoint (P := {c | X.top c = k}) (Q := {c | X.top c ≤ k - 1})
      · rw [Set.disjoint_left]; intro c h1 h2
        have h1 : X.top c = k := h1
        have h2 : X.top c ≤ k - 1 := h2
        omega
      · exact X.face_on true (fun c hc i hi => (X.top_d_true hi).trans hc) ha
      · have e : X.face true a = X.bd (a + b) - X.face true b + X.face false (a + b) := by
          simp only [bd, LinearMap.sub_apply, map_add]; abel
        rw [e]
        refine add_mem (sub_mem (X.on_mono (fun c hc => ?_) hb) ?_) ?_
        · have hc : X.top c ≤ t := hc
          show X.top c ≤ k - 1; push_cast at hk; omega
        · exact X.face_on true (fun c hc i hi => by
            show X.top _ ≤ _; rw [X.top_d_true hi]; exact hc) hb''
        · exact X.face_on false (fun c hc i hi => by
            have hc : X.top c ≤ k := hc
            show X.top _ ≤ _; rw [X.top_d_false hi]; omega) hy
    obtain ⟨z, hz⟩ := h a t1
    obtain ⟨z1, z2, hz1, hz2, rfl, -⟩ := X.split {c | X.top c = k} z
    have hz' : X.face true z1 = a := by
      have : X.face true z2 = 0 := by
        apply X.on_disjoint (P := {c | X.top c = k}ᶜ) (Q := {c | X.top c = k})
          disjoint_compl_left
        · exact X.face_on true (fun c hc i hi => by
            show ¬ X.top _ = _; rw [X.top_d_true hi]; exact hc) hz2
        · have e : X.face true z2 = a - X.face true z1 := by rw [← hz, map_add]; abel
          rw [e]
          exact sub_mem ha (X.face_on true (fun c hc i hi => (X.top_d_true hi).trans hc) hz1)
      rw [← hz, map_add, this, add_zero]
    obtain ⟨y', h1, h2⟩ := ih (a + b - X.bd z1) (by
      have e : a + b - X.bd z1 = b + X.face false z1 := by
        simp only [bd, LinearMap.sub_apply, hz']; abel
      rw [e]
      have hk' : k - 1 = t + n := by push_cast at hk; omega
      rw [← hk']
      refine add_mem hb'' (X.face_on false (fun c hc i hi => ?_) hz1)
      have hc : X.top c = k := hc
      show X.top _ ≤ _; rw [X.top_d_false hi, hc]) (by
      rw [map_sub, bd_bd, sub_zero]; exact hb)
    exact ⟨y', h1, by rw [h2, map_sub, bd_bd, sub_zero]⟩

/-- The complex turned upside down. -/
def op : CubeCx ι where
  Cube := X.Cube
  col := X.col
  d := fun ε => X.d (!ε)
  ht := fun c => -X.top c
  col_d := fun ε => X.col_d (!ε)
  d_comm := fun ε δ => X.d_comm (!ε) (!δ)
  ht_bot := fun i c h => by simp [X.top_d_true h]
  ht_top := fun i c h => by simp [X.top_d_false h]; ring

lemma op_face (ε : Bool) : X.op.face ε = X.face (!ε) := rfl

lemma op_bd (x : X.Ch) : X.op.bd x = -X.bd x := by
  show X.face false x - X.face true x = -(X.face true x - X.face false x); abel

lemma op_top (c : X.Cube) : X.op.top c = -X.ht c := by
  show -X.top c + (X.col c).card = _; unfold top; ring

/-- Pushing up, the mirror image of `push_down`. -/
lemma push_up (h : X.LinkExact false) (t : ℤ) (n : ℕ) (y : X.Ch)
    (hy : y ∈ X.on {c | t - n ≤ X.ht c}) (hb : X.bd y ∈ X.on {c | t ≤ X.ht c}) :
    ∃ y' ∈ X.on {c | t ≤ X.ht c}, X.bd y' = X.bd y := by
  have h1 : y ∈ X.op.on {c | X.op.top c ≤ -t + n} := fun c hc => by
    have h : t - n ≤ X.ht c := hy hc
    exact le_of_eq_of_le (X.op_top c) (by omega)
  have h2 : X.op.bd y ∈ X.op.on {c | X.op.top c ≤ -t} := fun c hc => by
    rw [op_bd] at hc
    have h : t ≤ X.ht c := neg_mem hb hc
    exact le_of_eq_of_le (X.op_top c) (by omega)
  obtain ⟨y', h3, h4⟩ := X.op.push_down h (-t) n y h1 h2
  refine ⟨y', fun c hc => ?_, ?_⟩
  · have h : X.op.top c ≤ -t := h3 hc
    rw [op_top] at h
    show t ≤ X.ht c; omega
  · have h5 : -X.bd y' = -X.bd y := (X.op_bd y').symm.trans (h4.trans (X.op_bd y))
    exact neg_injective h5

/-- The cellular boundary as a finite sum. A cube `c` with coefficient `a` contributes `±a` times its
upper face minus its lower face, in each of its directions. -/
noncomputable def boundary (x : X.Cube →₀ ℤ) : X.Cube →₀ ℤ :=
  x.sum fun c a => ∑ i ∈ X.col c,
    (Finsupp.single (X.d true i c) (a * sgn (X.col c) i) -
      Finsupp.single (X.d false i c) (a * sgn (X.col c) i))

/-- The sum of the coefficients on vertices, as a finite sum. -/
def vertexSum (x : X.Cube →₀ ℤ) : ℤ := x.sum fun c a => if X.col c = ∅ then a else 0

/-- Reduced integral homology vanishes. -/
def Acyclic : Prop :=
  ∀ x, X.boundary x = 0 → X.vertexSum x = 0 → ∃ y, X.boundary y = x

lemma boundary_eq (x : X.Ch) : X.boundary x = X.bd x := by
  induction x using Finsupp.induction_linear with
  | zero => simp [boundary]
  | add f g hf hg =>
    rw [map_add, ← hf, ← hg, boundary, Finsupp.sum_add_index']
    · rfl
    · intro c; simp
    · intro c a b; rw [← sum_add_distrib]; refine sum_congr rfl fun i _ => ?_
      simp only [add_mul, Finsupp.single_add]; abel
  | single c a =>
    rw [boundary, Finsupp.sum_single_index (by simp)]
    simp only [bd, LinearMap.sub_apply, face_single, smul_sum, Finsupp.smul_single, smul_eq_mul,
      sum_sub_distrib]

lemma vertexSum_eq (x : X.Ch) : X.vertexSum x = X.aug x := by
  simp only [vertexSum, aug, Finsupp.lsum_apply]
  refine Finsupp.sum_congr fun c _ => ?_
  split_ifs <;> simp

/-- The same condition in terms of the linear maps `bd` and `aug`. -/
theorem acyclic_iff : X.Acyclic ↔ ∀ x, X.bd x = 0 → X.aug x = 0 → ∃ y, X.bd y = x := by
  simp only [Acyclic, boundary_eq, vertexSum_eq]

/-- The cubes that cross the level `t + 1/2`: they have vertices on both sides. -/
def cross (t : ℤ) : Set X.Cube := {c | X.ht c ≤ t ∧ t < X.top c}

open Classical in
/-- Forget the cubes that do not cross the level. -/
noncomputable def cut (t : ℤ) : X.Ch →ₗ[ℤ] X.Ch :=
  (Finsupp.lsum ℤ fun c => LinearMap.toSpanSingleton ℤ _
    (if c ∈ X.cross t then Finsupp.single c 1 else 0))

/-- Boundary map of the level at height `t + 1/2`. The cell of the level cut from a crossing
cube `c` has as faces the cells cut from the crossing faces of `c`. -/
noncomputable def lbd (t : ℤ) : X.Ch →ₗ[ℤ] X.Ch := X.cut t ∘ₗ X.bd

/-- Augmentation of the level: its vertices are the crossing edges. -/
noncomputable def laug : X.Ch →ₗ[ℤ] ℤ :=
  Finsupp.lsum ℤ fun c => LinearMap.toSpanSingleton ℤ _ (if (X.col c).card = 1 then 1 else 0)

lemma cut_of_mem {t : ℤ} {x : X.Ch} (h : x ∈ X.on (X.cross t)) : X.cut t x = x := by
  replace h : x ∈ Submodule.span ℤ ((fun c => Finsupp.single c (1 : ℤ)) '' X.cross t) := by
    rwa [← Finsupp.supported_eq_span_single]
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨c, hc, rfl⟩ := hx; simp [cut, hc]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy]
  | smul a x _ hx => rw [map_smul, hx]

lemma cut_of_disj {t : ℤ} {x : X.Ch} (h : x ∈ X.on (X.cross t)ᶜ) : X.cut t x = 0 := by
  replace h : x ∈ Submodule.span ℤ ((fun c => Finsupp.single c (1 : ℤ)) '' (X.cross t)ᶜ) := by
    rwa [← Finsupp.supported_eq_span_single]
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    have hc : c ∉ X.cross t := hc
    simp [cut, hc]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, hx, smul_zero]

lemma cut_mem (t : ℤ) (x : X.Ch) : X.cut t x ∈ X.on (X.cross t) := by
  obtain ⟨y, z, hy, hz, rfl, -⟩ := X.split (X.cross t) x
  rw [map_add, X.cut_of_mem hy, X.cut_of_disj hz, add_zero]; exact hy

lemma bd_top_le {t : ℤ} {x : X.Ch} (h : x ∈ X.on {c | X.top c ≤ t}) :
    X.bd x ∈ X.on {c | X.top c ≤ t} := by
  refine sub_mem (X.face_on true (fun c hc i hi => ?_) h) (X.face_on false (fun c hc i hi => ?_) h)
  · show X.top _ ≤ _; rw [X.top_d_true hi]; exact hc
  · have hc : X.top c ≤ t := hc
    show X.top _ ≤ _; rw [X.top_d_false hi]; omega

lemma bd_ht_ge {t : ℤ} {x : X.Ch} (h : x ∈ X.on {c | t ≤ X.ht c}) :
    X.bd x ∈ X.on {c | t ≤ X.ht c} := by
  refine sub_mem (X.face_on true (fun c hc i hi => ?_) h) (X.face_on false (fun c hc i hi => ?_) h)
  · have hc : t ≤ X.ht c := hc
    show _ ≤ X.ht _; rw [X.ht_top _ _ hi]; omega
  · show _ ≤ X.ht _; rw [X.ht_bot _ _ hi]; exact hc

/-- The boundary only sees the crossing part, once one has cut. -/
lemma lbd_cut (t : ℤ) (x : X.Ch) : X.lbd t (X.cut t x) = X.lbd t x := by
  obtain ⟨a, b, ha, hb, rfl, -⟩ := X.split (X.cross t) x
  rw [map_add, X.cut_of_mem ha, X.cut_of_disj hb, add_zero, map_add, left_eq_add]
  obtain ⟨p, q, hp, hq, rfl, hs⟩ := X.split {c | X.top c ≤ t} b
  have hq' : q ∈ X.on {c | t + 1 ≤ X.ht c} := X.on_mono (fun c hc => by
    have h1 : ¬ X.top c ≤ t := hc.1
    have h2 : ¬ (X.ht c ≤ t ∧ t < X.top c) := hc.2
    show t + 1 ≤ X.ht c; by_contra h; exact h2 ⟨by omega, by omega⟩) (hs _ hb).2
  have z1 : X.lbd t p = 0 := X.cut_of_disj (X.on_mono (fun c hc => by
    show ¬ (X.ht c ≤ t ∧ t < X.top c)
    have hc : X.top c ≤ t := hc
    omega) (X.bd_top_le hp))
  have z2 : X.lbd t q = 0 := X.cut_of_disj (X.on_mono (fun c hc => by
    show ¬ (X.ht c ≤ t ∧ t < X.top c)
    have hc : t + 1 ≤ X.ht c := hc
    omega) (X.bd_ht_ge hq'))
  rw [map_add, z1, z2, add_zero]

/-- The level is a chain complex. -/
lemma lbd_lbd (t : ℤ) (x : X.Ch) : X.lbd t (X.lbd t x) = 0 := by
  show X.lbd t (X.cut t (X.bd x)) = 0
  rw [lbd_cut]; show X.cut t (X.bd (X.bd x)) = 0; rw [bd_bd, map_zero]

lemma aug_bd (x : X.Ch) : X.aug (X.bd x) = 0 := by
  have : X.aug ∘ₗ X.bd = 0 := by
    apply Finsupp.lhom_ext'; intro c; apply LinearMap.ext_ring
    have : ∀ ε, X.aug (X.face ε (Finsupp.single c 1)) =
        ∑ i ∈ X.col c, if (X.col c).erase i = ∅ then sgn (X.col c) i else 0 := by
      intro ε
      rw [face_single, one_smul, map_sum]
      exact sum_congr rfl fun i hi => by rw [aug_single, X.col_d _ _ _ hi]
    simp [bd, this]
  exact congrArg (fun g : X.Ch →ₗ[ℤ] ℤ => g x) this

lemma exists_bound (g : X.Cube → ℤ) (x : X.Ch) : ∃ n : ℕ, x ∈ X.on {c | g c ≤ n} := by
  refine ⟨∑ c ∈ x.support, (g c).toNat, fun c hc => ?_⟩
  have := single_le_sum (f := fun c => (g c).toNat) (fun _ _ => Nat.zero_le _) hc
  have h2 := Int.self_le_toNat (g c)
  show g c ≤ _
  have h3 : ((g c).toNat : ℤ) ≤ (∑ c ∈ x.support, (g c).toNat : ℕ) := by exact_mod_cast this
  exact h2.trans h3

/-- Vertices have no boundary. -/
lemma bd_vertices {x : X.Ch} (h : x ∈ X.on {c | X.col c = ∅}) : X.bd x = 0 := by
  have : ∀ ε, X.face ε x = 0 := fun ε => by
    have := X.face_on (Q := ∅) ε (P := {c | X.col c = ∅}) (fun c hc i hi => by
      have hc : X.col c = ∅ := hc
      simp [hc] at hi) h
    simpa using this
  simp [bd, this]

lemma aug_of_no_vertex {x : X.Ch} (h : x ∈ X.on {c | X.col c = ∅}ᶜ) : X.aug x = 0 := by
  replace h : x ∈ Submodule.span ℤ
      ((fun c => Finsupp.single c (1 : ℤ)) '' {c | X.col c = ∅}ᶜ) := by
    rwa [← Finsupp.supported_eq_span_single]
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, hc, rfl⟩ := hx
    have hc : X.col c ≠ ∅ := hc
    simp [aug_single, hc]
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_smul, hx, smul_zero]

/-- **Homological Morse theory for a level.** If the complex is acyclic and all ascending and
descending links are acyclic, the level at height `t + 1/2` is acyclic. -/
theorem level_exact (hX : X.Acyclic) (hd : X.LinkExact true) (ha : X.LinkExact false) (t : ℤ)
    (x : X.Ch) (hx : x ∈ X.on (X.cross t)) (h0 : X.lbd t x = 0) (h1 : X.laug x = 0) :
    ∃ y ∈ X.on (X.cross t), X.lbd t y = x := by
  rw [acyclic_iff] at hX
  -- the boundary splits into a part below and a part above
  obtain ⟨a, b, haA, hb, hab, hs⟩ := X.split {c | X.top c ≤ t} (X.bd x)
  have hncr : X.bd x ∈ X.on (X.cross t)ᶜ := by
    obtain ⟨p, q, hp, hq, e, -⟩ := X.split (X.cross t) (X.bd x)
    have : p = 0 := by
      have h0 : X.cut t (X.bd x) = 0 := h0
      rw [e, map_add, X.cut_of_mem hp, X.cut_of_disj hq, add_zero] at h0; exact h0
    rw [e, this, zero_add]; exact hq
  have hbB : b ∈ X.on {c | t + 1 ≤ X.ht c} := X.on_mono (fun c hc => by
    have h1 : ¬ X.top c ≤ t := hc.1
    have h2 : ¬ (X.ht c ≤ t ∧ t < X.top c) := hc.2
    show t + 1 ≤ X.ht c; by_contra h; exact h2 ⟨by omega, by omega⟩) (hs _ hncr).2
  have da : X.bd a = 0 := by
    apply X.on_disjoint (P := {c | X.top c ≤ t}) (Q := {c | t + 1 ≤ X.ht c})
    · rw [Set.disjoint_left]; intro c h1 h2
      have h1 : X.top c ≤ t := h1
      have h2 : t + 1 ≤ X.ht c := h2
      have := X.ht_le_top c; omega
    · exact X.bd_top_le haA
    · have : X.bd a = -X.bd b := by
        have := X.bd_bd x; rw [hab, map_add] at this; exact eq_neg_of_add_eq_zero_left this
      rw [this]; exact neg_mem (X.bd_ht_ge hbB)
  have db : X.bd b = 0 := by
    have := X.bd_bd x; rwa [hab, map_add, da, zero_add] at this
  -- the lower part has augmentation zero
  have aa : X.aug a = 0 := by
    have low : ∀ z ∈ X.on (X.cross t), ∃ p q, p ∈ X.on {c | X.top c ≤ t} ∧
        q ∈ X.on {c | X.top c ≤ t}ᶜ ∧ X.bd z = p + q ∧ X.aug p = -X.laug z := by
      intro z hz
      replace hz : z ∈ Submodule.span ℤ ((fun c => Finsupp.single c (1 : ℤ)) '' X.cross t) := by
        rwa [← Finsupp.supported_eq_span_single]
      induction hz using Submodule.span_induction with
      | mem z hz =>
        obtain ⟨c, hc, rfl⟩ := hz
        by_cases h : (X.col c).card = 1
        · obtain ⟨i, hi⟩ := card_eq_one.mp h
          have hi' : i ∈ X.col c := by simp [hi]
          have tc : X.top c = X.ht c + 1 := by unfold top; rw [h]; simp
          have hc1 := hc.1
          have hc2 := hc.2
          refine ⟨-Finsupp.single (X.d false i c) 1, Finsupp.single (X.d true i c) 1, ?_, ?_, ?_, ?_⟩
          · exact neg_mem (Finsupp.single_mem_supported _ _
              (by show X.top _ ≤ t; rw [X.top_d_false hi']; omega))
          · exact Finsupp.single_mem_supported _ _
              (by show ¬ X.top _ ≤ t; rw [X.top_d_true hi']; omega)
          · simp only [bd, LinearMap.sub_apply, face_single, one_smul, hi, sum_singleton]
            simp [sgn, filter_singleton]; abel
          · rw [map_neg, aug_single, X.col_d _ _ _ hi', hi]
            simp [laug, h]
        · obtain ⟨p, q, hp, hq, e, hs⟩ :=
            X.split {d | X.top d ≤ t} (X.bd (Finsupp.single c 1))
          refine ⟨p, q, hp, hq, e, ?_⟩
          have hne : X.bd (Finsupp.single c 1) ∈ X.on {d | X.col d = ∅}ᶜ := by
            have : ∀ ε, X.face ε (Finsupp.single c 1) ∈ X.on {d | X.col d = ∅}ᶜ := fun ε =>
              X.face_on ε (P := {c}) (fun c' hc' i hi => by
                have hc' : c' = c := hc'
                subst hc'
                show ¬ X.col _ = ∅
                rw [X.col_d _ _ _ hi]
                intro h'
                have := card_erase_add_one hi
                rw [h'] at this; simp at this; exact h this.symm)
                (Finsupp.single_mem_supported _ _ rfl)
            exact sub_mem (this _) (this _)
          rw [X.aug_of_no_vertex (X.on_mono Set.inter_subset_right (hs _ hne).1)]
          simp [laug, h]
      | zero => exact ⟨0, 0, zero_mem _, zero_mem _, by simp, by simp⟩
      | add z w _ _ hz hw =>
        obtain ⟨p, q, hp, hq, e, f⟩ := hz
        obtain ⟨p', q', hp', hq', e', f'⟩ := hw
        exact ⟨p + p', q + q', add_mem hp hp', add_mem hq hq', by rw [map_add, e, e']; abel,
          by rw [map_add, map_add, f, f']; ring⟩
      | smul r z _ hz =>
        obtain ⟨p, q, hp, hq, e, f⟩ := hz
        exact ⟨r • p, r • q, Submodule.smul_mem _ _ hp, Submodule.smul_mem _ _ hq,
          by rw [map_smul, e, smul_add], by rw [map_smul, map_smul, f, smul_neg]⟩
    obtain ⟨p, q, hp, hq, e, f⟩ := low x hx
    have : a = p := by
      have e' : a - p = q - b := by rw [hab] at e; exact sub_eq_sub_iff_add_eq_add.mpr (by rw [e, add_comm])
      have : a - p = 0 := X.on_disjoint disjoint_compl_right (sub_mem haA hp)
        (by rw [e']; exact sub_mem hq hb)
      exact sub_eq_zero.mp this
    rw [this, f, h1, neg_zero]
  have ab : X.aug b = 0 := by
    have := X.aug_bd x; rwa [hab, map_add, aa, zero_add] at this
  -- fill each part on its own side, without vertices
  obtain ⟨u, hu⟩ := hX a da aa
  obtain ⟨n, hn⟩ := X.exists_bound (fun c => X.top c - t) u
  obtain ⟨u', hu', eu⟩ := X.push_down hd t n u
    (X.on_mono (fun c hc => by
      have hc : X.top c - t ≤ n := hc
      show X.top c ≤ t + n; omega) hn) (by rw [hu]; exact haA)
  obtain ⟨w, hw⟩ := hX b db ab
  obtain ⟨m, hm⟩ := X.exists_bound (fun c => t + 1 - X.ht c) w
  obtain ⟨w', hw', ew⟩ := X.push_up ha (t + 1) m w
    (X.on_mono (fun c hc => by
      have hc : t + 1 - X.ht c ≤ m := hc
      show t + 1 - m ≤ X.ht c; omega) hm) (by rw [hw]; exact hbB)
  have strip : ∀ (z : X.Ch) (P : Set X.Cube), z ∈ X.on P →
      ∃ z' ∈ X.on P, X.bd z' = X.bd z ∧ X.aug z' = 0 := by
    intro z P hz
    obtain ⟨p, q, hp, hq, rfl, hs⟩ := X.split {c | X.col c = ∅} z
    exact ⟨q, X.on_mono Set.inter_subset_right (hs _ hz).2,
      by rw [map_add, X.bd_vertices hp, zero_add], X.aug_of_no_vertex hq⟩
  obtain ⟨u'', hu'', eu', au⟩ := strip u' _ hu'
  obtain ⟨w'', hw'', ew', aw⟩ := strip w' _ hw'
  have ax : X.aug x = 0 := X.aug_of_no_vertex (X.on_mono (fun c hc => by
    show ¬ X.col c = ∅
    intro h
    have h1 := hc.1
    have h2 := hc.2
    unfold top at h2; rw [h] at h2; simp at h2; omega) hx)
  obtain ⟨y, hy⟩ := hX (x - u'' - w'')
    (by rw [map_sub, map_sub, eu', ew', eu, ew, hu, hw, hab]; abel)
    (by rw [map_sub, map_sub, ax, au, aw]; ring)
  refine ⟨X.cut t y, X.cut_mem t y, ?_⟩
  rw [lbd_cut]
  show X.cut t (X.bd y) = x
  have c1 : X.cut t u'' = 0 := X.cut_of_disj (X.on_mono (fun c hc => by
    show ¬ (X.ht c ≤ t ∧ t < X.top c)
    have hc : X.top c ≤ t := hc
    omega) hu'')
  have c2 : X.cut t w'' = 0 := X.cut_of_disj (X.on_mono (fun c hc => by
    show ¬ (X.ht c ≤ t ∧ t < X.top c)
    have hc : t + 1 ≤ X.ht c := hc
    omega) hw'')
  rw [hy, map_sub, map_sub, c1, c2, X.cut_of_mem hx]; abel

end CubeCx

end CdTwo

import FoxLi.Build
import FoxLi.Parts

set_option linter.unusedSectionVars false

/-! Host, search, parts and embedding put together, for a numerically suitable host. -/

namespace FoxLi
open Finset Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

lemma allW_imp {P P' : Finset V → ℕ → Prop} (h : ∀ S k, P S k → P' S k) (t : WT V) :
    ∀ k, Sp.allW P k t → Sp.allW P' k t := by
  induction t with
  | leaf S => exact fun k => h S k
  | node c l r hl hr => exact fun k q => ⟨hl _ q.1, hr _ q.2⟩

lemma allS_imp {P P' : ℕ → Finset V → ℕ → Prop} (h : ∀ j S k, P j S k → P' j S k) (s : ST V) :
    ∀ j, Sp.allS P j s → Sp.allS P' j s := by
  induction s with
  | leaf t => exact fun j q => allW_imp (h j) t j q
  | node c l r hl hr => exact fun k q => ⟨hl _ q.1, hr _ q.2⟩

lemma cross_symm {E : V → V → ℝ} (hE : ∀ u v, E u v = E v u) (μ ν : V → ℝ) :
    cross E μ ν = cross E ν μ := by
  unfold cross; rw [sum_comm]
  exact sum_congr rfl fun u _ => sum_congr rfl fun v _ => by rw [hE v u]; ring

/-- Order preserving choice of bins. -/
lemma exists_bins {n L : ℕ} (E : Fin n → Fin n → Prop) (ord : Fin n → Fin n → ℕ)
    (Gd : Finset (Fin L)) (hG : n ^ 2 ≤ Gd.card) :
    ∃ bn : Fin n → Fin n → Fin L, (∀ z y, E z y → bn z y ∈ Gd) ∧
      ∀ z y z' y', E z y → E z' y' → ord z y < ord z' y' → bn z y < bn z' y' := by
  let O : Finset ℕ := (univ.filter fun e : Fin n × Fin n => E e.1 e.2).image fun e => ord e.1 e.2
  have hO : O.card ≤ Gd.card := by
    refine card_image_le.trans ((card_le_univ _).trans ?_)
    rw [Fintype.card_prod, Fintype.card_fin, ← sq]; exact hG
  have mem : ∀ z y, E z y → ord z y ∈ O := fun z y h =>
    mem_image.mpr ⟨(z, y), mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
  by_cases hne : ∃ z y, E z y
  · obtain ⟨z0, y0, h0⟩ := hne
    let ψ : O → Fin L := fun o =>
      Gd.orderEmbOfFin rfl (Fin.castLE hO ((O.orderIsoOfFin rfl).symm o))
    have ψm : ∀ o, ψ o ∈ Gd := fun o => Gd.orderEmbOfFin_mem rfl _
    have ψs : ∀ o o', o < o' → ψ o < ψ o' := fun o o' h =>
      (Gd.orderEmbOfFin rfl).strictMono ((O.orderIsoOfFin rfl).symm.strictMono h)
    refine ⟨fun z y => if h : E z y then ψ ⟨ord z y, mem z y h⟩ else ψ ⟨ord z0 y0, mem _ _ h0⟩,
      fun z y h => ?_, fun z y z' y' h h' hlt => ?_⟩
    · simp only [dif_pos h]; exact ψm _
    · simp only [dif_pos h, dif_pos h']; exact ψs _ _ hlt
  · push Not at hne
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn; exact ⟨fun z => z.elim0, fun z => z.elim0, fun z => z.elim0⟩
    · have : 0 < Gd.card := lt_of_lt_of_le (by positivity) hG
      obtain ⟨g, -⟩ := card_pos.mp this
      exact ⟨fun _ _ => g, fun z y h => absurd h (hne z y), fun z y _ _ h => absurd h (hne z y)⟩

variable {L M S T bb a0 m B Pn : ℕ} {ηs δ η κ : ℝ}

theorem assemble (X : Host V L M T Pn bb a0 S m B ηs δ η κ) (hS : 0 < S) (hηs : ηs < 1)
    (col : Sym2 V → Bool) (p : Sp) {n d lo Dn : ℕ}
    {a t : ℕ → ℕ} {lam Wk : ℕ → ℝ} {ε α Km ε' ζ τ c1 G e1 Wm : ℝ}
    (Nm : Nums p a t lam Wk n d (lo + Dn) (lo + Dn) lo (Fintype.card V) m B Pn δ η κ a0 ε α Km ε' ζ τ
      c1 G e1 Wm)
    -- the search
    {x y g0 γ cost kap Gm : ℝ} (hL : 0 < L) (hg0 : 0 < g0) (hx : 0 < x) (hy : 0 < y)
    (hγ : 0 < γ) (hκ : 1 ≤ kap)
    (h1 : x * p.ϑs ≤ cost) (h2 : y * (2 ^ p.b * p.ϑw) ≤ cost)
    (hGm : ∑ i ∈ Ico 0 p.h, (p.ch i + p.bon i) ≤ Gm)
    (ha0 : ∀ j k, j ≤ p.h → ∀ t < T, (a0:ℝ) ≤ g0 / (S / (1 - ηs)) ^ t * p.sz j k)
    (hK : (S / (1 - ηs)) ^ 2 ≤ kap * L * (M - 2 ^ p.h * (2 ^ p.b * bb)))
    (small : (kap - 1) * (2 * Gm + L * (2 ^ p.h * cost)) + L * (2 ^ p.h * cost) ≤ γ)
    (hstart : g0 * p.sz 0 0 ≤ Fintype.card V) (hT : Gm < γ * T)
    -- the parts
    (hf : ∀ k, p.f k ≤ 2) (hθ1 : p.θ ≤ 1)
    (hcap : ∀ k, (Dn:ℝ) ^ 2 / 2 ^ k ≤ (a k : ℝ) ^ 2) (haD : ∀ k, a k ≤ Dn) (hlo : 2 * lo ^ 2 ≤ Dn ^ 2)
    (hlo0 : 0 < lo) (hch : ∀ k ≤ p.h, 1 ≤ p.ch k * a k)
    (hp1 : Gm ≤ y * (ε * (p.ω * p.ω)))
    (hp2 : Gm ≤ x * (ε * (p.θ ^ p.h * p.ω * (p.θ ^ p.h * p.ω))))
    (hbig : ∀ k < p.h, 1 ≤ a0 * p.ρ k)
    (hbins : 8 * γ * (lo + Dn : ℕ) ≤ 1) (hLn : 2 * n ^ 2 ≤ L) :
    ∃ c : Bool, ∀ (E : Fin n → Fin n → Prop) (ord : Fin n → Fin n → ℕ), (∀ z y, E z y → z < y) →
      (∀ y, #{z | E z y} ≤ d) →
      ∃ φ : Fin n → V, Function.Injective φ ∧ (∀ z y, E z y → col s(φ z, φ y) = c) ∧
        ∀ z y z' y', E z y → E z' y' → ord z y < ord z' y' →
          X.rk s(φ z, φ y) < X.rk s(φ z', φ y') := by
  set H := X.field hS hηs col with hH
  have hS' : (0:ℝ) < S := by exact_mod_cast hS
  have η1 : 0 < 1 - ηs := by linarith
  obtain ⟨π, s, hπ, good, pot, use⟩ := H.search p hL (div_pos hS' η1) hg0 hx.le hy hγ
    (Nat.cast_nonneg _) hκ h1 h2 hGm ha0 hK small
    (by rw [show H.W [] = univ from X.root, card_univ]; exact hstart) hT
  let Q : Lf V → Prop := fun z => z.2 ≤ p.h ∧ H.Use p γ π z.1 z.2 ∧ z.1 ⊆ X.W π ∧ (a0:ℝ) ≤ z.1.card
  obtain ⟨mm, m1, -, m3⟩ := Sp.partsS (p := p) (Q := Q) (U := H.Use p γ π) (H.Ed0 π) a (D := Dn)
    Nm.hε hcap hf hθ1 hx hy s 0 good.depth (pot.trans hp1) (pot.trans hp2)
    (allS_imp (fun j S k (h : p.Big (H.W π) _ j S k) hU hj hk =>
      ⟨hk, hU, h.2, (ha0 j k hj _ hπ).trans h.1⟩) s 0 good.big)
  have big : (lo:ℝ) ^ 2 ≤ (cap a (mm true) * cap a (mm false) : ℕ) := by
    refine le_trans ?_ m3
    have : (2:ℝ) * lo ^ 2 ≤ Dn ^ 2 := by exact_mod_cast hlo
    rw [pow_zero, div_one]
    nlinarith [mul_le_mul_of_nonneg_left use (sq_nonneg (Dn:ℝ))]
  obtain ⟨c, hc⟩ : ∃ c, lo ≤ cap a (mm c) := by
    by_contra hn
    push Not at hn
    have e1 := hn true; have e2 := hn false
    have : lo ^ 2 ≤ cap a (mm true) * cap a (mm false) := by exact_mod_cast big
    nlinarith
  obtain ⟨l, l1, l2, l3⟩ := trim a haD (mm c) hc
  have lQ : ∀ z ∈ l, Q z := fun z hz => (m1 c).1 z (l1.subset hz)
  have lP := (m1 c).2.sublist l1
  let Sf : Fin l.length → Finset V := fun i => (l.get i).1
  let kf : Fin l.length → ℕ := fun i => (l.get i).2
  have qi : ∀ i, Q (l.get i) := fun i => lQ _ (List.get_mem _ _)
  have capS : cap a l = ∑ i, a (kf i) := by
    unfold cap
    rw [← List.sum_ofFn]
    congr 1
    conv_lhs => rw [← List.ofFn_get l]
    rw [List.map_ofFn]; rfl
  have r0 : 0 < l.length := by
    rcases Nat.eq_zero_or_pos l.length with e | e
    · rw [List.length_eq_zero_iff] at e; subst e
      simp [cap] at l2; omega
    · exact e
  have rR : l.length ≤ lo + Dn := by
    refine le_trans ?_ l3
    rw [capS]
    calc l.length = ∑ _i : Fin l.length, 1 := by simp
      _ ≤ _ := sum_le_sum fun i _ => Nm.a1 _
  have sym : ∀ u v, H.Ed π c u v = H.Ed π c v u := by
    intro u v
    show ind _ = ind _
    rw [Sym2.eq_swap]
  have pw : ∀ i i', i ≠ i' → cross (H.Ed π c) (unif (Sf i)) (unif (Sf i')) ≤ ε := by
    intro i i' h
    rcases lt_or_gt_of_ne h with h | h
    · exact List.pairwise_iff_get.mp lP i i' h
    · rw [cross_symm sym]; exact List.pairwise_iff_get.mp lP i' i h
  -- bins good for all parts
  let bad : Fin l.length → Finset (Fin L) := fun i =>
    univ.filter fun β => H.Bs p π β (Sf i) (kf i) ∨ H.Bw p π β (Sf i) (kf i)
  have badc : ∀ i, ((bad i).card : ℝ) ≤ 4 * γ * L * a (kf i) := by
    intro i
    have u : p.ch (kf i) * (bad i).card ≤ 4 * γ * L := (qi i).2.1
    have c1 := hch (kf i) (qi i).1
    have a0' : (0:ℝ) ≤ a (kf i) := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_right u a0'
    nlinarith [mul_le_mul_of_nonneg_right c1 (Nat.cast_nonneg (α := ℝ) (bad i).card)]
  let Gd : Finset (Fin L) := univ \ univ.biUnion bad
  have Gdc : n ^ 2 ≤ Gd.card := by
    have h3 : ((univ.biUnion bad).card : ℝ) ≤ L / 2 := by
      calc _ ≤ ∑ i, ((bad i).card : ℝ) := by exact_mod_cast card_biUnion_le
        _ ≤ ∑ i, 4 * γ * L * a (kf i) := sum_le_sum fun i _ => badc i
        _ = 4 * γ * L * (cap a l : ℕ) := by rw [← mul_sum, capS]; push_cast; rfl
        _ ≤ 4 * γ * L * (lo + Dn : ℕ) := mul_le_mul_of_nonneg_left (by exact_mod_cast l3) (by positivity)
        _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hbins (Nat.cast_nonneg (α := ℝ) L)]
    have h4 : Gd.card + (univ.biUnion bad).card = L := by
      have := card_sdiff_add_card_eq_card (subset_univ (univ.biUnion bad))
      rwa [card_univ, Fintype.card_fin] at this
    have h5 : (Gd.card : ℝ) + (univ.biUnion bad).card = L := by exact_mod_cast h4
    have h6 : (2:ℝ) * n ^ 2 ≤ L := by exact_mod_cast hLn
    have : (n:ℝ) ^ 2 ≤ Gd.card := by linarith
    exact_mod_cast this
  refine ⟨c, fun E ord E_lt hdeg => ?_⟩
  obtain ⟨bn, bn1, bn2⟩ := exists_bins E ord Gd Gdc
  obtain ⟨φ, φ1, φ2⟩ := build X hS hηs col p hπ Nm c Sf kf (fun i => (qi i).1)
    (fun i => (qi i).2.2.1) (fun i => (qi i).2.2.2)
    (fun i hi => (hbig _ hi).trans (mul_le_mul_of_nonneg_right (qi i).2.2.2 (p.ρ0 _).le))
    pw (by rw [← capS]; exact l2) (by rw [← capS]; exact l3) rR r0 E E_lt hdeg bn
    (fun z y hE i => by
      have h3 := (mem_sdiff.mp (bn1 z y hE)).2
      have h4 : bn z y ∉ bad i := fun h => h3 (mem_biUnion.mpr ⟨i, mem_univ _, h⟩)
      exact not_or.mp fun h => h4 (mem_filter.mpr ⟨mem_univ _, h⟩))
  refine ⟨φ, φ1, fun z y hE => ?_, fun z y z' y' hE hE' hlt => ?_⟩
  · obtain ⟨τ, -, -, h⟩ := φ2 z y hE; exact h
  · obtain ⟨τ, q1, q2, -⟩ := φ2 z y hE
    obtain ⟨τ', q1', q2', -⟩ := φ2 z' y' hE'
    exact X.mono π _ _ _ _ _ _ (bn2 z y z' y' hE hE' hlt) q1 q1' q2 q2'

end FoxLi

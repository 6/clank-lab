import Flight.Subtract

/-! # Outer volume for two edges with a common corrected velocity -/

noncomputable section
namespace SixSeven.Flight.Twin
open NBody Set MeasureTheory
open scoped ENNReal
set_option synthInstance.maxSize 3072
variable [Setting] {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}
    {m : ι → ℝ} {i j s : ι} {B : ℝ}

def target (m : ι → ℝ) (i j s : ι) (B W U V R S : ℝ) :=
  {z : FullPhase ι | Frame m B W z ∧ ∃ u : Space,
    Annulus U W R (z.1 j - z.1 i) (z.2 j - u) ∧
    Annulus V W S (z.1 s - z.1 i) (z.2 s - u)}

def aligned (W Q t : ℝ) (x v : Space) := ‖v-t • x‖ ≤ 3*Q ∧ ‖t • x‖ ≤ 4*W

omit [Setting] in
lemma two_grids {X : Type*} [MeasureSpace X] {S : Set X} {N M : ℕ} {A D : ℝ}
    (hn : (N:ℝ) ≤ A) (hm : (M:ℝ) ≤ A) (F : ℕ → ℕ → X → Prop)
    (hf : ∀ z ∈ S, ∃ n ∈ Finset.range N, ∃ l ∈ Finset.range M, F n l z)
    (h : ∀ n l, volume {z ∈ S | F n l z} ≤ ENNReal.ofReal D) :
    volume S ≤ ENNReal.ofReal (A*(A*D)) := by
  apply grid_cost hn (fun n z => ∃ l ∈ Finset.range M, F n l z) hf
  intro n
  apply grid_cost hm (F n) (fun _ h => h.2)
  intro l
  apply le_trans _ (h n l)
  exact measure_mono (fun _ h => ⟨h.1.1,h.2⟩)

set_option maxHeartbeats 1000000 in
theorem target_volume (hm : ∀ l, 0 < m l) (hc : Fintype.card ι = k+3)
    (hk : k+2 ≤ Setting.d) (hij : i ≠ j) (his : i ≠ s) (hjs : j ≠ s) (hb : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ W U V R S Q : ℝ, 0 < W → 0 < U → U ≤ V → 0 < Q → Q ≤ W →
      (R ≤ U*Q ∨ Q = W) → (S ≤ V*Q ∨ Q = W) →
      volume (target m i j s B W U V R S) ≤ ENNReal.ofReal
        (C * W^(k*(k+1)+(k+1)+2) * V^(k+1) * U^(k+2) * Q^k) := by
  have hj := hm j
  have hs := hm s
  obtain ⟨e,ej,es⟩ := indices hc hij his hjs
  obtain ⟨D,hD,hd⟩ := transfer e 0 hm hc hk hb (by positivity : 0 ≤ 4*(m j+m s)) ab (m j/m s)
  refine ⟨25*D*(1+m j/m s)^(k+1)*(6*m j)^(k+2),by positivity,
    fun W U V R S Q hw hu huv hq hqw hr ht => ?_⟩
  have hv := hu.trans_le huv
  obtain ⟨N,f,hn,hf⟩ := slope_grid hu hw hq hqw hr
  obtain ⟨M,g,ho,hg⟩ := slope_grid hv hw hq hqw ht
  let F (n l : ℕ) (z : FullPhase ι) := ∃ u : Space, aligned W Q (f n) (z.1 j-z.1 i) (z.2 j-u) ∧
      aligned W Q (g l) (z.1 s-z.1 i) (z.2 s-u)
  let A := D*W^(k*(k+1))*((1+m j/m s)*V*W)^(k+1)*(U*(6*m j*Q))^(k+2)
  refine (two_grids (D := A) hn ho F ?_ ?_).trans_eq ?_
  · rintro z ⟨_,u,h₁,h₂⟩
    obtain ⟨n,hn',ha⟩ := hf _ _ h₁
    obtain ⟨l,hl',hb'⟩ := hg _ _ h₂
    exact ⟨n,hn',l,hl',u,ha,hb'⟩
  · intro n l
    apply hd W ((1+m j/m s)*V) U (6*m j*Q) (slopes k (m j*f n) (m s*g l)) _
      hw (by positivity) hu (by positivity)
    rintro z ⟨⟨hfr,_,hx,hy⟩,u,h₁,h₂⟩
    obtain ⟨ha,hb',hc'⟩ := ff_columns e ej es hm z (f n) (g l) hw huv hx.2.1 hy.2.1 h₁.2 h₂.2
    exact ⟨hfr,ha,hb',hc',subtract e ej es hm z _ _ u h₁.1 h₂.1⟩
  · congr 1
    unfold A
    simp only [mul_pow,pow_add]
    field_simp
    ring

end SixSeven.Flight.Twin

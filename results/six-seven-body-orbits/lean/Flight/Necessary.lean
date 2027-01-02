import Flight.Advance
import Flight.Lifetime

/-! # A safe departure on a finite-ending orbit forces a bounded ending -/

noncomputable section
namespace SixSeven.Flight
open NBody Set
variable [Setting] {n : ℕ} {m : Fin n → ℝ} (hm : ∀ i, 0 < m i)
    {M T τ t : ℝ} {z : FullPhase (Fin n)} {q u : ℝ → Config (Fin n)}

lemma translate {s L : ℝ} (hr : Regular m q u (Ico 0 L)) (ht : 0 ≤ t)
    (hs : s ∈ Ico t L) :
    Regular m (fun r => q (t+r)) (fun r => u (t+r)) (Icc 0 (s-t)) := by
  have hi (x : ℝ) (hx : x ∈ Icc 0 (s-t)) : t+x ∈ Ico 0 L :=
    ⟨add_nonneg ht hx.1,by linarith only [hx.2,hs.2]⟩
  exact ⟨fun x hx => (hr.position _ (hi x hx)).comp_const_add _ _,
    fun x hx => (hr.velocity _ (hi x hx)).comp_const_add _ _,fun x hx => hr.free _ (hi x hx)⟩

theorem necessary (hM : 0 < M) (hz : z ∈ Ending m M T) (hex : z ∉ BoundedEnding hm M T)
    (h₀ : (q 0,u 0) = z) (hr : Regular m q u (Icc 0 τ)) (ht : t ∈ Icc 0 τ)
    (d : Triple n) (a : Plan) (ha : a.T = T)
    (make : ∀ x y : ℝ → Config (Fin n), x 0 = q t → y 0 = u t →
      ∃ p : Scene d hm, p.q = x ∧ p.u = y ∧ Valid p a) : False := by
  obtain ⟨L,hL,hn,x,y,hi,hs⟩ := lifetime hm hM hz
  have hτ : τ < L := lt_of_not_ge fun he => hn ⟨q,u,h₀,hr.mono (Icc_subset_Icc_right he)⟩
  have hreg : Regular m x y (Icc 0 τ) := hs.mono fun _ e => ⟨e.1,e.2.trans_lt hτ⟩
  obtain ⟨hx,hy⟩ := Prod.mk.inj ((hreg.on_path hm hi ht).symm.trans (hr.on_path hm h₀ ht))
  obtain ⟨p,hq,hu,h⟩ := make (fun r => x (t+r)) (fun r => y (t+r))
    (by simpa using hx) (by simpa using hy)
  have hp (s : ℝ) (e : s ∈ Ico t L) : Prefix p a (s-t) :=
    h.extend ⟨sub_nonneg.mpr e.1, by rw [ha]; linarith only [ht.1,e.2,hL.2]⟩
      (by rw [hq,hu]; exact translate hs ht.1 e)
  have he (s) (e : s ∈ Ico t L) :
      |totalEnergy m (x s) (y s)| ≤ |totalEnergy m (x 0) (y 0)| := by
    have h' : Regular m x y (Icc 0 s) := hs.mono fun _ h => ⟨h.1,h.2.trans_lt e.2⟩
    rw [h'.conserve_energy (right_mem_Icc.mpr (ht.1.trans e.1))]
  obtain ⟨B,hB⟩ := fixed_tail hm h.alpha h.sep_pos d (hs.mono (Ico_subset_Ico_left ht.1))
    (fun s e => ⟨d,fun _ => Iff.rfl,by simpa [hq] using (hp s e).off⟩)
    (R := 3*(a.C+a.L)) (fun s e => by simpa [hu] using (hp s e).outer) he
  have ht' : Reaches m z t := ⟨q,u,h₀,hr.mono (Icc_subset_Icc_right ht.2)⟩
  obtain ⟨b,X,Y,hb,hxy,hr',hf⟩ := must_exit hm hz hex ht.1 ht' B h.sep_pos
  have hbl : b < L := lt_of_not_ge fun e => hn ⟨X,Y,hxy,hr'.mono (Icc_subset_Icc_right e)⟩
  have hs' : Regular m x y (Icc 0 b) := hs.mono fun _ e => ⟨e.1,e.2.trans_lt hbl⟩
  have ht'' := right_mem_Icc.mpr (ht.1.trans hb.1.le)
  obtain ⟨e,f⟩ := Prod.mk.inj ((hs'.on_path hm hi ht'').symm.trans (hr'.on_path hm hxy ht''))
  exact hf (e ▸ f ▸ hB b ⟨hb.1.le,hbl⟩)

end SixSeven.Flight

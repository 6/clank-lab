import ScaledJets

/- Closing the last field of Reduction.Inputs. -/
noncomputable section
open Set Filter
namespace KLPS

theorem dense (q : ℕ) : DenseProxies weight q (uniformCost q) (@curve q) := by
  intro k S U ho hne
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp ho
  obtain ⟨a,ha⟩ := hne
  obtain ⟨g,hg,hv⟩ := seed_exists (a := a) hV ha
  have ht := (hg.plot_limit q).eventually (hV.eventually_mem hv)
  have he := (eventually_good q).and ((eventually_ge_atTop (max k S)).and
    (ht.and ((hg.pert_nn q).and ((hg.trial_band q).and (eventually_le k (hg.scaled_jets q))))))
  obtain ⟨s,hs,hs',hu,hn,hb,hj⟩ := he.exists
  let b : Space q := ⟨plot q (hg.pert s) (hg.pert_global s),
    plot_mem q (hg.pert_global s) hn (hg.pert_flat s)⟩
  have hkn : k+q < order q s := by
    have hk : k ≤ s := (le_max_left _ _).trans hs'
    unfold order
    nlinarith
  refine ⟨b, hu, order q s, freq s, s, hkn, (le_max_right _ _).trans hs', ?_⟩
  obtain ⟨p,hp,heq⟩ := poly_prim (hg.trial s) q
  have hd : p.natDegree < order q s := by
    have := hg.trial_degree hs
    unfold order
    omega
  have pd' (r : ℕ) (x : ℝ) (hx : x ∈ I) :
      D r (val p) x = iteratedDeriv r (prim q (val (hg.trial s))) x := by
    rw [(global_val _).within r hx,heq]
  refine ⟨⟨p, amp s, amp_pos _,hd,hs.size,hs.gap,?_,?_⟩⟩
  · intro x hx hw
    rw [pd' q x hx, prim_low (global_val _).continuous le_rfl, Nat.sub_self,prim_zero]
    exact hb x hx hw
  intro r hr x hx
  rw [pd' r x hx,b.jet r hx]
  have h := plot_jet q (hg.pert_global s) r hx
  exact (h ▸ hj r hr x hx)

theorem construction (q : ℕ) : Construction q := ⟨_, uniformCost_nn q, dense q⟩

theorem verified_inputs (q : ℕ) :
    Inputs q (@curve q) (constants weight q (uniformCost q)) :=
  inputs_of_proxies weight_ok weight_band (uniformCost_nn q) (dense q)

theorem local_stage (q k : ℕ) (U : Set (Space q)) (ho : IsOpen U) (hne : U.Nonempty) :
    ∃ x ∈ U, ∃ n : ℕ, k+q < n ∧
      Nonempty (Stage q k n (constants weight q (uniformCost q)) (curve x)) :=
  (verified_inputs q).local_stage k U ho hne

theorem simultaneous (q : ℕ) : Claim q := main_of_inputs (verified_inputs q)

theorem problem9 (q : ℕ) (hq : 0 < q) : OP9 q := op9_of_claim hq (simultaneous q)

end KLPS

#print axioms KLPS.local_stage
#print axioms KLPS.verified_inputs
#print axioms KLPS.simultaneous
#print axioms KLPS.problem9

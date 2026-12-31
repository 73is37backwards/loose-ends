module
public import problems.erdos_0983.lean.growth.LowerEventual
public import problems.erdos_0983.lean.growth.BandAvailability
@[expose] public section

namespace Erdos983Intermediate.Growth
open Filter Real Finset
open scoped Topology BigOperators

/-- The exponentially large lower construction, with every analytic and
finite counting step supplied by the preceding verified modules. -/
theorem hypergraph_exponential_lower {S : ℕ→ℝ} {t : ℕ→ℕ} {lam gam η ε a : ℝ}
    (hlam:0<lam) (hgam:0<gam) (hη:0<η) (hη':η<1) (hε:0<ε) (ha:0<a)
    (hcount : ε+lam/(2*gam)<1)
    (hmargin : ε+((1+η)/lam+ε)+lam*a<1)
    (hSt : Tendsto S atTop atTop)
    (hSX : Tendsto (fun n=>S n/X n) atTop (𝓝 0))
    (hSL : Tendsto (fun n=>S n/L n) atTop atTop)
    (hg : ∀ᶠ n in atTop, gam*X n*L n≤S n^2)
    (htEq : ∀ᶠ n in atTop, (t n:ℝ)=exp (X n-S n)) :
    ∀ᶠ n in atTop, lowerRadius a (X n) (S n)<f (n.primeCounting+t n) n := by
  let d := fun n => lowerDegree lam (X n) (S n)
  let B := fun n => lowerBand (X n) (d n)
  let w := fun n => lowerWidth η (B n)
  let r := fun n => lowerRadius a (X n) (S n)
  let P := fun n => Critical.broadPool (B n) (w n)
  let E := fun n => Critical.primeProductFamily (P n) (d n) n
  obtain ⟨hd2,hw,hn,hPN,hgrow,hlg⟩ := lower_band_availability hlam hη hη' hSt hSX hSL
  have hfamily := Critical.broad_family_eventual d B w
    (hd2.mono (fun n hn => Nat.lt_of_lt_of_le (by decide : 0<2) hn)) hw hn hgrow hlg
  have hlogs := lower_family_log (N:=fun n=>(E n).card) hlam hgam hη hη' hε hSt hSX hSL hg hfamily
  have hpool : ∀ᶠ n in atTop, (P n).card≤2^(B n+w n+1) := by
    apply Eventually.of_forall
    intro n
    calc
      _ ≤ (Icc 1 (2^(B n+w n+1):ℕ)).card := by
        apply Finset.card_le_card
        intro p hp
        obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp hp
        exact Finset.mem_Icc.mpr ⟨hp'.pos,hle⟩
      _ = _ := by simp
  have hMlog := lower_pool_log (M:=fun n=>(P n).card) hlam hη hε hSt hSX hpool
  have hF := lower_factorial_log hlam hgam hSt hg
  have hrate : ∀ᶠ n in atTop, (d n:ℝ)*log (r n:ℝ)≤lam*a*S n := by
    filter_upwards [X_tendsto.eventually_gt_atTop 0,hSt.eventually_gt_atTop 0] with n hx hs
    exact lower_radius_log_cap hlam ha hx hs
  have hP : ∀ᶠ n in atTop, P n⊆n.primesLE := hPN.mono (fun n hn=>Critical.broadPool_subset hn)
  have hEall (n : ℕ) (e : Finset ℕ) (he:e∈E n) : e⊆P n ∧ e.card=d n ∧ (∏ p∈e,p)≤n := by
    have H := Finset.mem_filter.mp he
    exact ⟨(Finset.mem_powersetCard.mp H.1).1,(Finset.mem_powersetCard.mp H.1).2,H.2⟩
  have hpos : ∀ᶠ n in atTop, 0<t n ∧ 0<(P n).card ∧ 0<(E n).card ∧ 1≤r n ∧ 2≤d n := by
    filter_upwards [hlogs,hd2,htEq,X_tendsto.eventually_gt_atTop 0,hSt.eventually_gt_atTop 0] with n hlog hd2 ht hx hs
    have ht' : 0<t n := by exact_mod_cast (show 0<(t n:ℝ) by rw [ht]; positivity)
    have hp : 0<(P n).card := by
      obtain ⟨e,he⟩ := Finset.card_pos.mp hlog.1
      have H := Finset.card_le_card (hEall n e he).1
      rw [(hEall n e he).2.1] at H
      exact (show 0<d n from Nat.lt_of_lt_of_le (by decide : 0<2) hd2).trans_le H
    have hr : 1≤r n := by
      apply Nat.le_floor
      simp only [Nat.cast_one]
      exact Real.one_le_exp_iff.mpr (by positivity)
    exact ⟨ht',hp,hlog.1,hr,hd2⟩
  exact hypergraph_lower_eventual (P:=P) (E:=E) (d:=d) (r:=r) hSt hSX X_tendsto hcount hmargin
    hpos htEq hMlog (hlogs.mono (fun _ h=>h.2)) hF hrate hP (Eventually.of_forall hEall)

#print axioms hypergraph_exponential_lower
end Erdos983Intermediate.Growth

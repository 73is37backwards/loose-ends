module

public import problems.tenenbaum_dyadic_occupancy_continuity.lean.FreshEstimates
public import problems.tenenbaum_dyadic_occupancy_continuity.lean.FreshStep
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators
open ErdosHall
namespace Occupancy
noncomputable section
set_option maxHeartbeats 500000

/-- The finite no-shifted-witness probability can be made arbitrarily small
once the preceding Fourier/tail estimate is available. The only analytic
hypothesis here is quantitative reciprocal Mertens plus that proved estimate. -/
theorem shifted_ratio_probability
    (hM:MertensRecipQuant) (H:ℕ) (hH:2≤H) (c η:ℝ) (hη:0<η) (hc:η<c)
    (hGood : ∀ δ:ℝ,0<δ→∃ b w t0:ℝ,0<b ∧ 2≤w ∧
      ∀ t≥t0, 1-δ≤eventProb (Finset.univ.filter (fun ω:PrimeBits (tailPrimes H t)=>
        b*t≤ratioLength (tailPrimes H t) ω η ∧ selectedLogMass (tailPrimes H t) ω≤w*t)))
    (ε:ℝ) (hε:0<ε) :
    ∃ t:ℝ, eventProb (noShiftedWitness (tailPrimes H t) c η)<ε := by
  classical
  obtain ⟨b,w,t1,hb,hw,hgood⟩:=hGood (ε/2) (by positivity)
  obtain ⟨t2,ρ,σ,ht2,htH,hρ,hσ,hest⟩:=fresh_estimates hM H hH w η hw hη
  have hw0 : 0<w := by linarith
  let β:=min (b/w) (1/(ρ*σ+1))
  have hβ : 0<β := lt_min (by positivity) (by positivity)
  have hβw : β*w≤b := by
    exact (le_div_iff₀ hw0).1 (min_le_left _ _)
  let γ:=ρ*σ*(β/96)
  have hγ : 0<γ := by dsimp [γ];positivity
  have hγ1 : γ≤1 := by
    have H := (le_div_iff₀ (by positivity : 0<ρ*σ+1)).1 (show β≤1/(ρ*σ+1) from min_le_right _ _)
    dsimp [γ]
    nlinarith
  let T:=max t1 (max t2 (max 1 (max ((c+η)/w) (4*(c+3*η)/(β*w)))))
  have hT1 : t1≤T := le_max_left _ _
  have hT2 : t2≤T := (le_max_left _ _).trans (le_max_right _ _)
  have hT0 : 0<T := ht2.trans_le hT2
  have hTc : (c+η)/w≤T := (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hTs : 4*(c+3*η)/(β*w)≤T := (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  let t : ℕ→ℝ := fun j=>T*(4*w)^j
  have htge : ∀ j,T≤t j := by
    intro j
    dsimp [t]
    apply le_mul_of_one_le_right hT0.le
    exact one_le_pow₀ (by linarith)
  have htstep : ∀ j,t (j+1)=4*(w*t j) := by
    intro j; dsimp [t];rw [pow_succ];ring
  let a : ℕ→ℝ := fun j=>eventProb (noShiftedWitness (tailPrimes H (t j)) c η)
  have hrec : ∀ j,a (j+1)≤(1-γ)*a j+γ*(ε/2) := by
    intro j
    have H0:=htge j
    have hj0 : 0<t j:=hT0.trans_le H0
    have htW : t j≤4*(w*t j) := by nlinarith
    have hh : tailPrimes H (t j)⊆tailPrimes H (4*(w*t j)):=tailPrimes_mono H htW
    have hcW : c+η≤w*t j := by
      have E := (div_le_iff₀ hw0).1 (hTc.trans H0)
      linarith
    have hsmall : 2*(c+3*η)≤β*(w*t j)/2 := by
      have E := (div_le_iff₀ (by positivity : 0<β*w)).1 (hTs.trans H0)
      nlinarith
    have hp : ∀ i:↑(tailPrimes H (4*(w*t j))),2 ≤ i.val :=
      fun i=>(mem_tailPrimes.mp i.property).1.two_le
    let P:=tailPrimes H (t j)
    let good:Finset (PrimeBits P):=Finset.univ.filter (fun ω=>b*t j≤ratioLength P ω η ∧ selectedLogMass P ω≤w*t j)
    let : Nonempty (PrimeBits P) := ⟨fun i=>⟨0,(mem_tailPrimes.mp i.property).1.pos⟩⟩
    have hgood' : 1-ε/2≤eventProb good := hgood _ (hT1.trans H0)
    have hbad : eventProb (badRatioPast P η β (w*t j))≤ε/2 := by
      apply le_trans (eventProb_mono (F:=Finset.univ\good) ?_)
      · rw [eventProb_compl];linarith
      · intro ω hω
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_univ _,?_⟩
        intro hg
        have E:=(Finset.mem_filter.mp hg).2
        rcases (Finset.mem_filter.mp hω).2 with h|h
        · have HH := mul_le_mul_of_nonneg_right hβw hj0.le
          nlinarith [E.1]
        · exact not_lt_of_ge E.2 h
    obtain ⟨hP0,hbase,hpnt⟩:=hest (t j) (hT2.trans H0)
    change eventProb (noShiftedWitness (tailPrimes H (t (j+1))) c η)≤_
    rw [htstep]
    exact shifted_failure_step hh hp c η β (w*t j) ρ σ (ε/2) hη hc hcW hβ hρ hσ hγ1 hsmall hbad hP0 hbase hpnt
  by_contra hn
  push Not at hn
  have H := recurrence_vanish a (ε/2) γ ε hγ hγ1 hrec (fun j=>hn (t j))
  linarith

#print axioms shifted_ratio_probability
end
end Occupancy


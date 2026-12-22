module

public import problems.tenenbaum_occupancy_linear_lower.lean.LowerProb

@[expose] public section
namespace Occupancy
open Finset ErdosHall
open scoped BigOperators
noncomputable section

theorem tilted_good_cross_of_controls
    (C K:ℝ) (hC:0≤C) (hK:0≤K)
    (hmean:∀ j k:ℕ,j≤k→|lowerMean j k-2*((k:ℝ)-j)|≤C)
    (hpotential:∀ (T:ℕ) (B:ℝ) (r:ℕ),
      (∑ j∈range (T+1),eventProb (band (Ω:=TiltBits (lowerPrimes T)) tiltY B (Real.log 2) r j))≤
        K*(1+Real.log 2*r))
    (hjoint:∀ (T:ℕ) (B L:ℝ) (j k r:ℕ),j+1+k≤T →
      eventProb (crossPiece (Ω:=TiltBits (lowerPrimes T)) tiltX tiltY B (Real.log 2) L T j k r) ≤
        Real.exp (((Real.exp 2-1)*(C+2))*(k+1:ℕ)-L*Real.exp ((k:ℝ)/2)-(r:ℝ))*
          eventProb (band (Ω:=TiltBits (lowerPrimes T)) tiltY B (Real.log 2) r j)) :
    ∃ L:ℝ,0≤L ∧ ∀ B>Real.log 2,∃ T:ℕ,
      (1/4:ℝ)≤eventProb (goodCross (Ω:=TiltBits (lowerPrimes T)) tiltX tiltY B L T) := by
  let D:=(Real.exp 2-1)*(C+2)
  obtain ⟨L,hL,hLD,hLprob⟩:=lower_bad_constant K D hK
  refine ⟨L,hL,?_⟩
  intro B hB
  have ha0 : 0≤Real.log 2 := Real.log_nonneg (by norm_num)
  have ha1 : Real.log 2≤1 := by linarith [Real.log_two_lt_d9]
  let T:=⌈max 400 (12*(B+1)+8*C)⌉₊
  have hT1 : 12*(B+1)+8*C≤T := (le_max_right _ _).trans (Nat.le_ceil _)
  have hT2 : 400≤T := by
    exact_mod_cast (show (400:ℝ)≤(T:ℝ) from (le_max_left _ _).trans (Nat.le_ceil _))
  have hb : eventProb (badCross (Ω:=TiltBits (lowerPrimes T)) tiltX tiltY B L T)≤1/2 := by
    have H := crossing_bad_bound (Ω:=TiltBits (lowerPrimes T)) tiltX tiltY B (Real.log 2) L K D T
      (lowerPrimes T).card ha0 ha1 hK hL hLD
      (fun ω j k _=>tiltY_history ω j k) (fun ω j k _=>tilt_history_bound ω j k)
      (hpotential T B) (hjoint T B L)
    exact H.trans hLprob
  have ht := tilted_terminal_tail C hC hmean T B (ha0.trans hB.le) hT1 hT2
  exact ⟨T,good_cross_mass tiltX tiltY B L T hb ht⟩

theorem tilted_good_cross_controls (T:ℕ) (B L:ℝ) (hB:Real.log 2<B) (hL:0≤L)
    (ω:TiltBits (lowerPrimes T))
    (hω:ω∈goodCross tiltX tiltY B L T) :
    ∃ j≤T, crossAt tiltY B ω j ∧
      (∀ i∈Icc 1 j,(tiltX ω i:ℝ)≤L*Real.exp ((j-i:ℕ)/2:ℝ)) ∧
      tiltY ω j≤B+(Real.log 2)*L ∧
      tiltS ω j/Real.exp (j:ℝ)≤1+L/(1-Real.exp (-(1:ℝ)/2)) := by
  classical
  have hw : ∃ j≤T, crossAt tiltY B ω j ∧
      ∀ i∈Icc 1 j,(tiltX ω i:ℝ)≤L*Real.exp ((j-i:ℕ)/2:ℝ) := by
    simpa [goodCross] using hω
  obtain ⟨j,hj,hcross,hgood⟩:=hw
  have hj0 : 0<j := by
    by_contra! h
    have hh : j=0 := by omega
    subst j
    exact (not_le_of_gt ((tiltY_zero ω).trans_lt hB)) hcross.1
  obtain ⟨hY,hS⟩:=good_cross_controls tiltX tiltY tiltS B (Real.log 2) L 1 hL
    (Real.log_nonneg (by norm_num)) (by norm_num) ω j hj0 hcross hgood
    (tiltY_step ω j hj0) (tiltS_bound ω j)
  exact ⟨j,hj,hcross,hgood,hY,hS⟩

#print axioms tilted_good_cross_of_controls
#print axioms tilted_good_cross_controls
end
end Occupancy


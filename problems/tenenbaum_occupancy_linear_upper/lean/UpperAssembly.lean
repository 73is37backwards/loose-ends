module

public import problems.tenenbaum_occupancy_linear_upper.lean.UpperTests
public import problems.tenenbaum_occupancy_linear_upper.lean.UpperConcrete
public import problems.tenenbaum_occupancy_linear_upper.lean.UpperStoppedTail

@[expose] public section
namespace Occupancy
open Finset ErdosHall
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 600000

/-- Uniform stopped energy tail from the verified local block moments and
the classical reciprocal-prime estimate. -/
theorem upper_energy_tail_of_blocks (hM:MertensRecipQuant)
    (E:∀ T:ℕ,Finset (lowerPrimes T)→ℝ)
    (hE:∀ T A,0≤E T A)
    (hmono:∀ T,Monotone (E T))
    (hstart:∀ T A,A⊆tiltPrefix (lowerPrimes T) 0→E T A=1)
    (C:ℝ) (hC:0≤C)
    (hP:∀ T i:ℕ,i<T→∀ A⊆tiltPrefix (lowerPrimes T) i,
      expect (fun ω:PrimeBits (lowerPrimes T)=>
        (E T (A∪prefixPrime (tiltPrefix (lowerPrimes T) (i+1)\tiltPrefix (lowerPrimes T) i) ω))^2-(E T A)^2)
      ≤ C*E T A*Real.exp (maskLogCount i A))
    (hQ:∀ T i:ℕ,i<T→∀ A⊆tiltPrefix (lowerPrimes T) i,
      expect (fun ω:TiltBits (lowerPrimes T)=>
        E T (A∪prefixTilt (tiltPrefix (lowerPrimes T) (i+1)\tiltPrefix (lowerPrimes T) i) ω)-E T A)
      ≤ C*Real.exp (maskLogCount i A)) :
    ∃ c:ℝ,0<c ∧ ∀ (T:ℕ) (x:ℝ),0<x →
      eventProb (univ.filter (fun ω:PrimeBits (lowerPrimes T)=>x≤upperPEnergy (E T) ω T))≤c/x := by
  obtain ⟨c,hc,hprod⟩:=upper_likelihood_product hM
  obtain ⟨C0,hC0,hmean⟩:=tilted_mean hM
  let K:=tiltPotentialConstant C0
  have hK : 0≤K := tiltPotentialConstant_nonneg hC0
  let D:=3*(2*K)/(1-2/Real.exp 1)
  have hD : 0≤D := by
    have H : 0<1-2/Real.exp 1 := sub_pos.mpr ((div_lt_one (Real.exp_pos _)).mpr Real.exp_one_gt_two)
    unfold D
    positivity
  let M:=1+(C*c)*(K+K*C*D)
  have hM0 : 0≤M := by unfold M; positivity
  refine ⟨c+M+Real.exp 1,by positivity,?_⟩
  intro T x hx
  let : Nonempty (PrimeBits (lowerPrimes T)) := ⟨fun i=>⟨0,(mem_logPrimes.mp i.property).1.pos⟩⟩
  by_cases hx1:Real.exp 1≤x
  · let B:=Real.log x
    have hB : 0≤B := Real.log_nonneg (by linarith [Real.exp_one_gt_two])
    have hBx : Real.exp B=x := Real.exp_log hx
    have hB1 : B+1≤x := (Real.add_one_le_exp B).trans_eq hBx
    let P:=lowerPrimes T
    let : Nonempty (PrimeBits P) := ⟨fun i=>⟨0,(mem_logPrimes.mp i.property).1.pos⟩⟩
    let EP:=upperPEnergy (E T)
    let EQ:=upperQEnergy (E T)
    have hP0 (ω:PrimeBits P):EP ω 0=1 := hstart T _ (filter_subset _ _)
    have hQ0 (ω:TiltBits P):EQ ω 0=1 := hstart T _ (filter_subset _ _)
    have hQmono (ω:TiltBits P) (i:ℕ) : EQ ω i≤EQ ω (i+1) :=
      hmono T (filter_subset_filter _ (tiltPrefix_mono P (by omega)))
    have hY (ω:TiltBits P) (i:ℕ) : tiltY ω i-1≤tiltY ω (i+1) := by
      have H:=tiltY_step ω (i+1) (by omega)
      simp only [Nat.add_sub_cancel] at H
      have hnon : 0≤Real.log 2*(tiltX ω (i+1):ℝ) := mul_nonneg (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)
      linarith
    have hRem (i:ℕ) (hi:i<T) :
        (∑j∈Ico (i+1) T,expect (fun ω=>energyIncrement EQ ω i*aliveInd B tiltY ω j))≤
        K*expect (fun ω=>energyIncrement EQ ω i*aliveInd B tiltY ω (i+1)*(B-tiltY ω (i+1)+1)) := by
      apply tilted_remaining_Ico C0 hC0 hmean T (i+1) (by omega) B
        (fun ω=>energyIncrement EQ ω i)
      · intro ω
        exact sub_nonneg.mpr (hQmono ω i)
      · intro ω ω' he
        unfold energyIncrement EQ upperQEnergy
        rw [he,prefixTilt_inter ω (tiltPrefix_mono P (by omega : i ≤ i+1)),
          prefixTilt_inter ω' (tiltPrefix_mono P (by omega : i ≤ i+1)),he]
    have hAccum := accumulated_energy_le B (tiltY (P:=P)) EQ T K C D hK hC hQ0 hQmono hY hRem
      (fun i hi=>upper_Q_step T i hi B C hC (E T) (hQ T i hi))
      (tilted_alive_count C0 hC0 hmean T B hB)
      (tilted_weighted_band C0 hC0 hmean T B hB)
    have hMoment := stopped_second_moment_bound B (primeY (P:=P)) EP (tiltY (P:=P)) EQ T (C*c) hP0
      (fun i hi=>upper_P_step T i hi B C c hC hprod (E T) (hE T) (hP T i hi))
    have hMoment' : expect (fun ω=>(EP ω (stopIndex B primeY ω T))^2)≤M*x := by
      apply hMoment.trans
      apply (add_le_add_right (mul_le_mul_of_nonneg_left hAccum (mul_nonneg hC hc.le)) 1).trans
      rw [hBx]
      have hsum : K*(B+1)+K*C*D*x≤(K+K*C*D)*x := by
        calc
          _ ≤ K*x+K*C*D*x := add_le_add (mul_le_mul_of_nonneg_left hB1 hK) le_rfl
          _ = _ := by ring
      calc
        _ ≤ 1+(C*c)*((K+K*C*D)*x) := add_le_add_right (mul_le_mul_of_nonneg_left hsum (mul_nonneg hC hc.le)) _
        _ ≤ x+(C*c)*((K+K*C*D)*x) := add_le_add (by linarith [Real.exp_one_gt_two]) le_rfl
        _ = M*x := by unfold M; ring
    have hHit : eventProb (univ.filter (fun ω:PrimeBits P=>¬alive B primeY ω T))≤c*Real.exp (-B) := by
      have he : (univ.filter (fun ω:PrimeBits P=>¬alive B primeY ω T))=
          univ.filter (fun ω:PrimeBits P=>∃j≤T,B≤primeY ω j) := by
        ext ω
        constructor
        · intro h
          have hh:= (mem_filter.mp h).2
          apply mem_filter.mpr
          refine ⟨mem_univ _,?_⟩
          by_contra hn
          apply hh
          intro j hj
          exact lt_of_not_ge (fun hge=>hn ⟨j,hj,hge⟩)
        · intro h
          obtain ⟨j,hj,hj'⟩:= (mem_filter.mp h).2
          exact mem_filter.mpr ⟨mem_univ _,fun hall=> (not_le_of_gt (hall j hj)) hj'⟩
      rw [he]
      exact upper_hit_prob T B c hc.le hprod
    have hTail:=stopped_tail_bound B (primeY (P:=P)) EP T x (c*Real.exp (-B)) (M*x) hx hHit hMoment'
    have hneg : Real.exp (-B)=1/x := by rw [Real.exp_neg,hBx,one_div]
    rw [hneg] at hTail
    change eventProb (univ.filter fun ω:PrimeBits P=>x≤EP ω T)≤_
    apply hTail.trans
    have he : c*(1/x)+M*x/x^2=(c+M)/x := by field_simp
    rw [he]
    exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos 1]) hx.le
  · have H := eventProb_mono (subset_univ (univ.filter fun ω:PrimeBits (lowerPrimes T)=>x≤upperPEnergy (E T) ω T))
    have hu : eventProb (univ:Finset (PrimeBits (lowerPrimes T)))=1 := by
      unfold eventProb
      rw [card_univ,div_self (by positivity)]
    rw [hu] at H
    exact H.trans ((le_div_iff₀ hx).mpr (by linarith))

#print axioms upper_energy_tail_of_blocks
end
end Occupancy


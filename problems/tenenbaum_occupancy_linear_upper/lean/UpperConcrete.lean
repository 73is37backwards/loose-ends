module
public import problems.tenenbaum_occupancy_linear_upper.lean.UpperBands
public import problems.tenenbaum_occupancy_linear_lower.lean.LowerQ
public import problems.tenenbaum_occupancy_linear_lower.lean.LowerStopMasks
@[expose] public section
open Finset ErdosHall
open scoped BigOperators Classical
namespace Occupancy
noncomputable section

theorem tiltPrefix_fibre_independent (P:Finset ℕ) (j n:ℕ) (A:Finset P) (R:ℝ):
    eventProb (fibre (prefixTilt (tiltPrefix P j)) A ∩
      incrementEvent (fun (t:ℕ) (ω:TiltBits P)=>tiltY ω t) R j n)=
    eventProb (fibre (prefixTilt (tiltPrefix P j)) A)*
      eventProb (incrementEvent (fun (t:ℕ) (ω:TiltBits P)=>tiltY ω t) R j n) := by
  apply tilt_cylinder_independent P (tiltPrefix P j)
  · intro x y h
    have H:prefixTilt (tiltPrefix P j) x=prefixTilt (tiltPrefix P j) y:=by
      ext i
      simp only [prefixTilt,mem_filter]
      by_cases hi:i∈tiltPrefix P j
      · simp [hi,tiltChosen,h i hi]
      · simp [hi]
    simp only [fibre,mem_filter,mem_univ,true_and,H]
  · intro x y h
    simp only [incrementEvent,mem_filter,mem_univ,true_and,tiltY_increment_depends x y j n h]

theorem tilt_alive_of_prefix {P:Finset ℕ} (B:ℝ) (j:ℕ) {x y:TiltBits P}
    (h:prefixTilt (tiltPrefix P j) x=prefixTilt (tiltPrefix P j) y) :
    alive B tiltY x j↔alive B tiltY y j := by
  constructor <;> intro H l hl
  · rw [←tiltY_eq_of_prefix hl h]
    exact H l hl
  · rw [tiltY_eq_of_prefix hl h]
    exact H l hl

theorem tilted_remaining_shift (C:ℝ) (hC:0≤C)
    (hmean:∀j k:ℕ,j≤k→|lowerMean j k-2*((k:ℝ)-j)|≤C)
    (T j M:ℕ) (hT:j+M≤T) (B:ℝ)
    (w:TiltBits (lowerPrimes T)→ℝ) (hw0:∀ω,0≤w ω)
    (hw:∀x y,prefixTilt (tiltPrefix (lowerPrimes T) j) x=prefixTilt (tiltPrefix (lowerPrimes T) j) y→w x=w y) :
    (∑n∈range (M+1),expect (fun ω=>w ω*aliveInd B tiltY ω (j+n)))≤
      tiltPotentialConstant C*expect (fun ω=>w ω*aliveInd B tiltY ω j*(B-tiltY ω j+1)) := by
  let P:=lowerPrimes T
  let F:=prefixTilt (tiltPrefix P j)
  let Y:=tiltY (P:=P)
  let D (R:ℝ):ℕ:=⌈12*(R+1)+8*C⌉₊
  let ρ:=Real.exp (-(1:ℝ)/200)
  have hρ:0≤ρ:=Real.exp_nonneg _
  have hρ1:ρ<1:=Real.exp_lt_one_iff.mpr (by norm_num)
  have hY:∀x y,F x=F y→Y x j=Y y j:=fun _ _ h=>tiltY_eq_of_prefix le_rfl h
  have hAlive:∀x y,F x=F y→(alive B Y x j↔alive B Y y j):=fun _ _ h=>tilt_alive_of_prefix B j h
  apply remaining_weighted_alive F Y B j M w hw0 hw hY hAlive (tiltPotentialConstant C)
  intro A hA
  apply fibre_alive_sum F Y B j M A hA D ρ _ hρ hρ1
    (tiltPotentialConstant_nonneg hC) hY hAlive
  · intro n hn R
    exact tiltPrefix_fibre_independent P j n A R
  · intro R hR n hn hDn
    have hD:12*(R+1)+8*C≤(D R:ℝ):=Nat.le_ceil _
    have H:=tilted_increment_tail C hC hmean T j n (by omega) R hR (hD.trans (by exact_mod_cast hDn))
    have he:ρ^n=Real.exp (-(n:ℝ)/200):=by
      unfold ρ
      rw [←Real.exp_nat_mul]
      congr 1
      ring
    rw [he]
    exact H
  · intro R hR
    have hD : (D R:ℝ)≤12*(R+1)+8*C+1:=
      (Nat.ceil_lt_add_one (by positivity:0≤12*(R+1)+8*C)).le
    have hpos:0≤1/(1-ρ):=by positivity
    unfold tiltPotentialConstant
    change (D R:ℝ)+1/(1-ρ)≤(13+8*C+1/(1-ρ))*(R+1)
    nlinarith [mul_nonneg hC hR,mul_nonneg hpos hR]

theorem tilted_remaining_Ico (C:ℝ) (hC:0≤C)
    (hmean:∀j k:ℕ,j≤k→|lowerMean j k-2*((k:ℝ)-j)|≤C)
    (T j:ℕ) (hj:j≤T) (B:ℝ)
    (w:TiltBits (lowerPrimes T)→ℝ) (hw0:∀ω,0≤w ω)
    (hw:∀x y,prefixTilt (tiltPrefix (lowerPrimes T) j) x=prefixTilt (tiltPrefix (lowerPrimes T) j) y→w x=w y) :
    (∑l∈Ico j T,expect (fun ω=>w ω*aliveInd B tiltY ω l))≤
      tiltPotentialConstant C*expect (fun ω=>w ω*aliveInd B tiltY ω j*(B-tiltY ω j+1)) := by
  by_cases he:j=T
  · subst j
    simp only [Ico_self,sum_empty]
    apply mul_nonneg (tiltPotentialConstant_nonneg hC)
    unfold ErdosHall.expect
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro ω _
    by_cases h:alive B tiltY ω T
    · simp [aliveInd,h]
      exact mul_nonneg (hw0 ω) (by linarith [h T le_rfl])
    · simp [aliveInd,h]
  · let M:=T-j-1
    have hT:j+M≤T:=by omega
    have H:=tilted_remaining_shift C hC hmean T j M hT B w hw0 hw
    have heq : (range (M+1)).image (fun n=>j+n)=Ico j T := by
      ext n
      simp only [mem_image,mem_range,mem_Ico]
      constructor
      · rintro ⟨n,hn,rfl⟩
        omega
      · intro hn
        exact ⟨n-j,by omega,by omega⟩
    rw [←heq,sum_image (fun x _ y _ hxy=>by omega)]
    exact H

theorem tilted_alive_count (C:ℝ) (hC:0≤C)
    (hmean:∀j k:ℕ,j≤k→|lowerMean j k-2*((k:ℝ)-j)|≤C)
    (T:ℕ) (B:ℝ) (hB:0≤B) :
    (∑j∈range T,expect (fun ω:TiltBits (lowerPrimes T)=>aliveInd B tiltY ω j))≤
      tiltPotentialConstant C*(B+1) := by
  have H:=tilted_remaining_Ico C hC hmean T 0 (Nat.zero_le _) B (fun _=>1)
    (fun _=>by norm_num) (fun _ _ _=>rfl)
  simp only [one_mul,Nat.Ico_zero_eq_range] at H
  apply H.trans
  apply mul_le_mul_of_nonneg_left _ (tiltPotentialConstant_nonneg hC)
  rw [←ErdosHall.expect_const (Ω:=TiltBits (lowerPrimes T)) (B+1)]
  apply expect_mono
  intro ω
  have hy:0≤tiltY ω 0:=by unfold tiltY;simp;positivity
  by_cases h:alive B tiltY ω 0
  · simp [aliveInd,h]
    linarith
  · simp [aliveInd,h]
    linarith

theorem tilted_weighted_band (C:ℝ) (hC:0≤C)
    (hmean:∀j k:ℕ,j≤k→|lowerMean j k-2*((k:ℝ)-j)|≤C)
    (T:ℕ) (B:ℝ) (hB:0≤B) :
    (∑j∈range T,expect (fun ω:TiltBits (lowerPrimes T)=>aliveInd B tiltY ω j*
      Real.exp (tiltY ω j)*(B-tiltY ω j+2)))≤
      (3*(2*tiltPotentialConstant C)/(1-2/Real.exp 1))*Real.exp B := by
  apply weighted_band_bound (tiltY (P:=lowerPrimes T)) B hB T (2*tiltPotentialConstant C)
    (by have:=tiltPotentialConstant_nonneg hC;positivity)
  · intro ω j _
    unfold tiltY
    have H:0≤Real.log 2*(tiltN ω j:ℝ):=mul_nonneg (Real.log_nonneg (by norm_num)) (Nat.cast_nonneg _)
    linarith
  · intro r
    have H:=tilt_band_potential C hC hmean T (B-r) 1 (by norm_num) 1
    have he (j:ℕ): visitBand (tiltY (P:=lowerPrimes T)) B r j=
        band (tiltY (P:=lowerPrimes T)) (B-r) 1 1 j := by
      unfold visitBand intervalVisit band
      norm_num
    simp only [he]
    have H':∑j∈range T,eventProb (band (tiltY (P:=lowerPrimes T)) (B-r) 1 1 j)≤
      ∑j∈range (T+1),eventProb (band (tiltY (P:=lowerPrimes T)) (B-r) 1 1 j) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ _)) (fun _ _ _=>eventProb_nonneg _)
    apply H'.trans
    convert H using 1; ring_nf

#print axioms tilted_remaining_Ico
#print axioms tilted_alive_count
#print axioms tilted_weighted_band
end
end Occupancy


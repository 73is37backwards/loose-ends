module

public import problems.tenenbaum_occupancy_linear_upper.lean.MaskedSigns
public import problems.tenenbaum_occupancy_linear_upper.lean.PrimeBlock
public import problems.tenenbaum_occupancy_linear_upper.lean.SignedTransport
public import problems.tenenbaum_occupancy_linear_upper.lean.UpperLR
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators Classical
open Finset ErdosHall Occupancy
namespace OccupancyLinearUpper
noncomputable section
set_option maxHeartbeats 500000

def maskNats {R:Finset ℕ} (S:Finset R) : Finset ℕ :=
  S.map (Function.Embedding.subtype (·∈R))

theorem maskNats_subset {R:Finset ℕ} (S:Finset R) : maskNats S⊆R := by
  intro p hp
  obtain ⟨i,hi,rfl⟩:=mem_map.mp hp
  exact i.property

theorem maskNats_eq_image {R:Finset ℕ} (S:Finset R) :
    maskNats S=S.image Subtype.val := by simp [maskNats,Finset.map_eq_image]

def blockDelta {R:Finset ℕ} (A:Finset ℕ) (S:Finset R) : ℝ :=
  squareEnergy (A∪maskNats S)-squareEnergy A

theorem signedCorr_maskNats {R:Finset ℕ} (S:Finset R) (u:ℝ) :
    signedCorr (fun p:↑(maskNats S)=>Real.logb 2 p.val) u =
      signedCorr (fun p:S=>Real.logb 2 p.val.val) u := by
  let e:=Finset.equivMap (Function.Embedding.subtype (·∈R)) S
  exact (signedCorr_equiv e (fun p:↑(maskNats S)=>Real.logb 2 p.val) u).symm

theorem blockDelta_signs {R:Finset ℕ} (A:Finset ℕ) (S:Finset R) (hAR:Disjoint A R) :
    blockDelta A S=∑ σ:↑A→Fin 3,signWeight σ*
      weightedNonzero (maskProb S) (fun p:R=>Real.logb 2 p.val)
        (signedLog (fun p:↑A=>Real.logb 2 p.val) σ) := by
  unfold blockDelta
  rw [union_comm A,squareEnergy_union (maskNats S) A (hAR.symm.mono_left (maskNats_subset S))]
  simp_rw [signedCorr_maskNats]
  rw [show squareEnergy A=∑ σ:↑A→Fin 3, signWeight σ*tri (signedLog (fun p:↑A=>Real.logb 2 p.val) σ) from by unfold squareEnergy signedCorr;simp]
  change (∑ σ:↑A→Fin 3,signWeight σ*signedCorr (fun p:S=>Real.logb 2 p.val.val) (signedLog (fun p:↑A=>Real.logb 2 p.val) σ))-
    (∑ σ:↑A→Fin 3,signWeight σ*tri (signedLog (fun p:↑A=>Real.logb 2 p.val) σ)) = _
  rw [←sum_sub_distrib]
  apply sum_congr rfl
  intro σ _
  have H := masked_nonzero S (fun p:R=>Real.logb 2 p.val) (signedLog (fun p:↑A=>Real.logb 2 p.val) σ)
  rw [H,mul_sub]
  congr 2
  unfold signedCorr
  congr 1
  exact congrArg (fun I:Fintype (↑S→Fin 3)=>@Finset.univ _ I) (Subsingleton.elim _ _)

theorem signWeight_sum {ι:Type*} [Fintype ι] :
    (∑ σ:ι→Fin 3,signWeight σ)=(2:ℝ)^Fintype.card ι := by
  have H:=coeffWeight_sum (fun _ :ι=>1)
  simpa [coeffWeight,signWeight,show (1:ℝ)+1=2 by norm_num] using H

theorem block_mean_generic {R:Finset ℕ} (A:Finset ℕ) (hAR:Disjoint A R)
    (X:R→Type*) [∀ i,Fintype (X i)] [∀ i,DecidableEq (X i)] [∀ i,Nonempty (X i)]
    (Y:∀ i,Finset (X i)) (C D:ℝ) (hC:0≤C)
    (hshort:∀ u:ℝ,(∑ i,eventProb (Y i)*tri (u-Real.logb 2 i.val))≤C)
    (hprod:∏ i,(1+eventProb (Y i))≤D) :
    expect (fun ω:∀i,X i=>blockDelta A (localMask X Y ω))≤
      C*D*(2:ℝ)^A.card := by
  have he : (fun ω:∀i,X i=>blockDelta A (localMask X Y ω)) = fun ω=>
      ∑ σ:↑A→Fin 3,signWeight σ*weightedNonzero (maskProb (localMask X Y ω))
        (fun p:R=>Real.logb 2 p.val) (signedLog (fun p:↑A=>Real.logb 2 p.val) σ) :=
    funext (fun ω=>blockDelta_signs A _ hAR)
  have hsum : (∑ σ:↑A→Fin 3,signWeight σ)=(2:ℝ)^A.card := by
    have H := signWeight_sum (ι:=↑A)
    rw [Fintype.card_coe] at H
    convert H using 1
    exact congrArg (fun I:Fintype (↑A→Fin 3)=> ∑ σ∈(@Finset.univ _ I),signWeight σ) (Subsingleton.elim _ _)
  rw [he,ErdosHall.expect_sum,←hsum]
  simp_rw [ErdosHall.expect_mul]
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro σ _
  rw [mul_comm (C*D)]
  apply mul_le_mul_of_nonneg_left _ (signWeight_nonneg σ)
  convert (expected_masked_nonzero_bound X Y (fun p:R=>Real.logb 2 p.val)
    (signedLog (fun p:↑A=>Real.logb 2 p.val) σ) C hshort).trans (mul_le_mul_of_nonneg_left hprod hC) using 1
  exact congrArg (fun I:Fintype (∀i:R,X i)=>@ErdosHall.expect _ I (fun ω=>weightedNonzero (maskProb (localMask X Y ω)) (fun p:R=>Real.logb 2 p.val) (signedLog (fun p:↑A=>Real.logb 2 p.val) σ))) (Subsingleton.elim _ _)

theorem block_first_moments (hM:MertensRecipQuant) :
    ∃ C:ℝ,0<C ∧ ∀ j:ℕ,∀ A:Finset ℕ,Disjoint A (upperBlock j) →
      expect (fun ω:PrimeBits (upperBlock j)=>blockDelta A (selectedIndices ω))≤C*(2:ℝ)^A.card/Real.exp j ∧
      expect (fun ω:TiltBits (upperBlock j)=>blockDelta A (tiltSelected ω))≤C*(2:ℝ)^A.card/Real.exp j ∧
      (∏ i:↑(upperBlock j),(1+1/(i.val:ℝ)))≤C := by
  obtain ⟨C,hC,hbounds⟩:=block_weight_bounds hM
  let K:=max C (C*C)
  refine ⟨K,by dsimp [K];positivity,?_⟩
  intro j A hAR
  let R:=upperBlock j
  have hp : ∀ i : R, 0 < i.val := fun i=>(mem_upperBlock.mp i.property).1.pos
  have hbP := hbounds j (fun i:R=>(1:ℝ)/i.val) (fun _=>by positivity) (fun i=>by apply div_le_div_of_nonneg_right (by norm_num) (by positivity))
  have hbQ := hbounds j (fun i:R=>2/((i.val:ℝ)+1)) (fun _=>by positivity) (fun i=>by apply div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hp i);linarith)
  let : ∀ i:R,Nonempty (Fin i.val) := fun i=>⟨⟨0,hp i⟩⟩
  have hYP : ∀ i:R,eventProb (localYes i.val)=(1:ℝ)/i.val := fun i=>localYes_mass (hp i)
  have hYQ : ∀ i:R,eventProb (tiltYes i.val)=2/((i.val:ℝ)+1) := fun i=>tiltYes_mass (hp i)
  have HP := block_mean_generic A hAR (fun i:R=>Fin i.val) (fun i=>localYes i.val)
    (C/Real.exp j) C (by positivity) (by simpa only [hYP] using hbP.1) (by simpa only [hYP] using hbP.2)
  have HQ := block_mean_generic A hAR (fun i:R=>Fin (i.val+1)) (fun i=>tiltYes i.val)
    (C/Real.exp j) C (by positivity) (by simpa only [hYQ] using hbQ.1) (by simpa only [hYQ] using hbQ.2)
  have heP : ∀ ω:PrimeBits R,localMask (fun i:R=>Fin i.val) (fun i=>localYes i.val) ω=selectedIndices ω := by
    intro ω;ext i;simp [localMask,selectedIndices,localYes,chosen]
  have heQ : ∀ ω:TiltBits R,localMask (fun i:R=>Fin (i.val+1)) (fun i=>tiltYes i.val) ω=tiltSelected ω := by
    intro ω;ext i;simp [localMask,tiltSelected,tiltYes,tiltChosen]
  have HP' : expect (fun ω:PrimeBits R=>blockDelta A (selectedIndices ω))≤(C/Real.exp j)*C*(2:ℝ)^A.card := by

    have Hf : (fun ω:PrimeBits R=>blockDelta A (localMask (fun i:R=>Fin i.val) (fun i=>localYes i.val) ω)) = fun ω=>blockDelta A (selectedIndices ω) := funext (fun ω=>congrArg (blockDelta A) (heP ω))
    rw [←Hf]
    convert HP using 1
  have HQ' : expect (fun ω:TiltBits R=>blockDelta A (tiltSelected ω))≤(C/Real.exp j)*C*(2:ℝ)^A.card := by

    have Hf : (fun ω:TiltBits R=>blockDelta A (localMask (fun i:R=>Fin (i.val+1)) (fun i=>tiltYes i.val) ω)) = fun ω=>blockDelta A (tiltSelected ω) := funext (fun ω=>congrArg (blockDelta A) (heQ ω))
    rw [←Hf]
    convert HQ using 1
  have H : (C/Real.exp (j:ℝ))*C*(2:ℝ)^A.card≤K*(2:ℝ)^A.card/Real.exp j := by
    rw [show (C/Real.exp (j:ℝ))*C*(2:ℝ)^A.card=(C*C)*(2:ℝ)^A.card/Real.exp j by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)
  exact ⟨HP'.trans H,HQ'.trans H,hbP.2.trans (le_max_left _ _)⟩

#print axioms blockDelta_signs
#print axioms block_first_moments
end
end OccupancyLinearUpper


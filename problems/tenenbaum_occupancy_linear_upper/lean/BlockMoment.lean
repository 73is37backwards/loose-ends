module

public import problems.tenenbaum_occupancy_linear_upper.lean.BlockMean
public import problems.tenenbaum_occupancy_linear_upper.lean.Bounds
public import Mathlib.Tactic

@[expose] public section
open scoped BigOperators Classical
open Finset ErdosHall Occupancy
namespace OccupancyLinearUpper
noncomputable section
set_option maxHeartbeats 500000

theorem blockDelta_nonneg {R:Finset ℕ} (A:Finset ℕ) (S:Finset R) (hAR:Disjoint A R) :
    0≤blockDelta A S := by
  rw [blockDelta_signs A S hAR]
  apply sum_nonneg
  intro σ _
  apply mul_nonneg (signWeight_nonneg σ)
  unfold weightedNonzero
  exact sum_nonneg (fun τ _=>mul_nonneg (coeffWeight_nonneg _ (fun i=>by unfold maskProb;split<;>norm_num) τ) (tri_nonneg _))

theorem blockDelta_le {R:Finset ℕ} (A:Finset ℕ) (S:Finset R) (hAR:Disjoint A R) :
    blockDelta A S≤(2:ℝ)^S.card*squareEnergy A := by
  have H := (squareEnergy_union_bounds A (maskNats S) (hAR.mono_right (maskNats_subset S))).2
  rw [show (maskNats S).card=S.card from by simp [maskNats]] at H
  unfold blockDelta
  linarith [squareEnergy_nonneg A]

theorem fresh_tilt_expect (R:Finset ℕ) (hp:∀ i:R,1 ≤ i.val) (g:Finset R→ℝ) :
    expect (fun ω:PrimeBits R=>(2:ℝ)^(selectedIndices ω).card*g (selectedIndices ω)) =
      (∏ i:R,(1+1/(i.val:ℝ)))*expect (fun ω:TiltBits R=>g (tiltSelected ω)) := by
  have H := prefix_weighted_likelihood R hp univ (fun S=>(2:ℝ)^S.card*g S)
  change (ErdosHall.expect fun ω:PrimeBits R=>(2:ℝ)^(selectedIndices ω).card*g (selectedIndices ω)) =
      ErdosHall.expect (fun ω:TiltBits R=>likelihoodFactor R univ (tiltSelected ω)*
        ((2:ℝ)^(tiltSelected ω).card*g (tiltSelected ω))) at H
  rw [H,←ErdosHall.expect_mul]
  congr 1
  funext ω
  unfold likelihoodFactor
  have hc : (1/2:ℝ)^(tiltSelected ω).card*(2:ℝ)^(tiltSelected ω).card=1 := by rw [←mul_pow];norm_num
  rw [mul_assoc,←mul_assoc ((1/2:ℝ)^(tiltSelected ω).card),hc,one_mul]

/-- Concrete conditional moment bounds on a fresh grid block, under the
original and tilted finite independent prime-selection laws. -/
theorem block_moment_bounds (hM:MertensRecipQuant) :
    ∃ C:ℝ,0<C ∧ ∀ j:ℕ,∀ A:Finset ℕ,Disjoint A (upperBlock j) →
      expect (fun ω:PrimeBits (upperBlock j)=>
        (squareEnergy (A∪maskNats (selectedIndices ω)))^2-(squareEnergy A)^2)
        ≤C*squareEnergy A*(2:ℝ)^A.card/Real.exp j ∧
      expect (fun ω:TiltBits (upperBlock j)=>blockDelta A (tiltSelected ω))≤
        C*(2:ℝ)^A.card/Real.exp j := by
  obtain ⟨C,hC,hmean⟩:=block_first_moments hM
  let K:ℝ:=(2+C)*C
  refine ⟨K,by dsimp [K];positivity,?_⟩
  intro j A hAR
  let R:=upperBlock j
  let E:=squareEnergy A
  let g:Finset R→ℝ := blockDelta A
  have hE : 0≤E:=squareEnergy_nonneg A
  have hp : ∀ i:R,1 ≤ i.val := fun i=>(mem_upperBlock.mp i.property).1.pos
  let : ∀ i:R,Nonempty (Fin i.val) := fun i=>⟨⟨0,hp i⟩⟩
  obtain ⟨HP,HQ,HC⟩:=hmean j A hAR
  refine ⟨?_,?_⟩
  · have Hpoint : ∀ ω:PrimeBits R,
        (squareEnergy (A∪maskNats (selectedIndices ω)))^2-E^2≤
          (2*E)*g (selectedIndices ω)+E*((2:ℝ)^(selectedIndices ω).card*g (selectedIndices ω)) := by
      intro ω
      let S:=selectedIndices ω
      have hD0 : 0≤g S := blockDelta_nonneg A S hAR
      have hD := blockDelta_le A S hAR
      have hD' := mul_le_mul_of_nonneg_right hD hD0
      change g S*g S≤(2:ℝ)^S.card*E*g S at hD'
      have he : squareEnergy (A∪maskNats S)=E+g S := by dsimp [E,g,blockDelta];ring
      change (squareEnergy (A∪maskNats S))^2-E^2≤_
      rw [he]
      nlinarith
    have H := expect_mono Hpoint
    rw [ErdosHall.expect_add,ErdosHall.expect_mul,ErdosHall.expect_mul,fresh_tilt_expect R hp g] at H
    change expect (fun ω:PrimeBits R=> (squareEnergy (A∪maskNats (selectedIndices ω)))^2-E^2)≤_
    apply H.trans
    have HP' : expect (fun ω:PrimeBits R=>g (selectedIndices ω))≤C*(2:ℝ)^A.card/Real.exp j := HP
    have HQ' : expect (fun ω:TiltBits R=>g (tiltSelected ω))≤C*(2:ℝ)^A.card/Real.exp j := HQ
    have hQ0 : 0≤expect (fun ω:TiltBits R=>g (tiltSelected ω)) := by
      rw [←ErdosHall.expect_const (Ω:=TiltBits R) 0]
      exact expect_mono (fun ω=>blockDelta_nonneg A _ hAR)
    have H1 := mul_le_mul_of_nonneg_left HP' (by positivity : 0≤2*E)
    have H2 := mul_le_mul_of_nonneg_left (mul_le_mul HC HQ' hQ0 hC.le) hE
    dsimp [K]
    calc
      _ ≤ (2*E)*(C*(2:ℝ)^A.card/Real.exp j)+E*(C*(C*(2:ℝ)^A.card/Real.exp j)) := add_le_add H1 H2
      _ = _ := by ring
  · have H : C≤K := by dsimp [K];nlinarith
    exact HQ.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right H (by positivity)) (by positivity))

#print axioms fresh_tilt_expect
#print axioms block_moment_bounds
end
end OccupancyLinearUpper


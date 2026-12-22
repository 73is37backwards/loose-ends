module

public import problems.tenenbaum_occupancy_linear_upper.lean.UpperAssembly
public import problems.tenenbaum_occupancy_linear_upper.lean.UpperFresh
public import problems.tenenbaum_occupancy_linear_upper.lean.SquarefreeGeometry
public import problems.tenenbaum_occupancy_linear_upper.lean.BlockMoment

@[expose] public section
namespace Occupancy
open Finset ErdosHall OccupancyLinearUpper
open scoped BigOperators Classical
noncomputable section

def maskSquareEnergy (T:ℕ) (A:Finset (lowerPrimes T)) : ℝ :=
  squareEnergy (A.image Subtype.val)

theorem maskSquareEnergy_start (T:ℕ) (A:Finset (lowerPrimes T))
    (hA:A⊆tiltPrefix (lowerPrimes T) 0) : maskSquareEnergy T A=1 := by
  have H := old_mask_subset hA
  rw [lowerPrimes_zero] at H
  unfold maskSquareEnergy
  by_cases h:A.image Subtype.val=∅
  · rw [h,squareEnergy_empty]
  · have hh:(A.image Subtype.val).Nonempty := nonempty_iff_ne_empty.mpr h
    obtain ⟨p,hp⟩:=hh
    have hp2 := mem_singleton.mp (H hp)
    rw [hp2] at hp
    have he : A.image Subtype.val={2} := Subset.antisymm H (singleton_subset_iff.mpr hp)
    rw [he,squareEnergy_two]

theorem squarefree_grid_upper_of_local (hM:MertensRecipQuant)
    (C:ℝ) (hC:0≤C)
    (hP:∀ i:ℕ,∀ A⊆lowerPrimes i,
      expect (fun ω:PrimeBits (upperFreshRaw i)=>
        (squareEnergy (A∪(selectedIndices ω).image Subtype.val))^2-(squareEnergy A)^2)
      ≤ C*squareEnergy A*((2:ℝ)^A.card/Real.exp (i:ℝ)))
    (hQ:∀ i:ℕ,∀ A⊆lowerPrimes i,
      expect (fun ω:TiltBits (upperFreshRaw i)=>
        squareEnergy (A∪(tiltSelected ω).image Subtype.val)-squareEnergy A)
      ≤ C*((2:ℝ)^A.card/Real.exp (i:ℝ))) :
    ∃ c:ℝ,0<c ∧ ∀ (T:ℕ) (z:ℝ),0<z→
      eventProb (univ.filter (fun ω:PrimeBits (lowerPrimes T)=>
        occupancy (maskProduct (selectedIndices ω))≤z))≤c*z := by
  have hlocalP (T i:ℕ) (hi:i<T) (A:Finset (lowerPrimes T))
      (hA:A⊆tiltPrefix (lowerPrimes T) i) :
      expect (fun ω:PrimeBits (lowerPrimes T)=>
        (maskSquareEnergy T (A∪prefixPrime
          (tiltPrefix (lowerPrimes T) (i+1)\tiltPrefix (lowerPrimes T) i) ω))^2-(maskSquareEnergy T A)^2)
        ≤ C*maskSquareEnergy T A*Real.exp (maskLogCount i A) := by
    unfold maskSquareEnergy
    simp_rw [image_union,prefixPrime_fresh_image hi]
    rw [expect_restrictPrime (upperFresh_subset hi) (fun i=>(mem_logPrimes.mp i.property).1.pos)
      (fun ω=> (squareEnergy (A.image Subtype.val∪(selectedIndices ω).image Subtype.val))^2-
        (squareEnergy (A.image Subtype.val))^2),maskLogCount_exp]
    exact hP i _ (old_mask_subset hA)
  have hlocalQ (T i:ℕ) (hi:i<T) (A:Finset (lowerPrimes T))
      (hA:A⊆tiltPrefix (lowerPrimes T) i) :
      expect (fun ω:TiltBits (lowerPrimes T)=>
        maskSquareEnergy T (A∪prefixTilt
          (tiltPrefix (lowerPrimes T) (i+1)\tiltPrefix (lowerPrimes T) i) ω)-maskSquareEnergy T A)
        ≤ C*Real.exp (maskLogCount i A) := by
    unfold maskSquareEnergy
    simp_rw [image_union,prefixTilt_fresh_image hi]
    rw [expect_restrictTilt (upperFresh_subset hi)
      (fun ω=>squareEnergy (A.image Subtype.val∪(tiltSelected ω).image Subtype.val)-
        squareEnergy (A.image Subtype.val)),maskLogCount_exp]
    exact hQ i _ (old_mask_subset hA)
  obtain ⟨c,hc,hTail⟩:=upper_energy_tail_of_blocks hM maskSquareEnergy
    (fun T A=>squareEnergy_nonneg _) (fun T A B h=>squareEnergy_mono (image_mono _ h))
    maskSquareEnergy_start C hC hlocalP hlocalQ
  refine ⟨c,hc,?_⟩
  intro T z hz
  let : Nonempty (PrimeBits (lowerPrimes T)) := ⟨fun i=>⟨0,(mem_logPrimes.mp i.property).1.pos⟩⟩
  have H := hTail T (1/z) (by positivity)
  have hs : (univ.filter (fun ω:PrimeBits (lowerPrimes T)=>occupancy (maskProduct (selectedIndices ω))≤z))⊆
      univ.filter (fun ω:PrimeBits (lowerPrimes T)=>1/z≤upperPEnergy (maskSquareEnergy T) ω T) := by
    intro ω hw
    let A:=(selectedIndices ω).image Subtype.val
    have hprime : ∀ p∈A,p.Prime := by
      intro p hp
      obtain ⟨i,hi,rfl⟩:=mem_image.mp hp
      exact (mem_logPrimes.mp i.property).1
    have hE : 0<squareEnergy A := by
      have hh := squareEnergy_mono (empty_subset A)
      rw [squareEnergy_empty] at hh
      linarith
    have hO := squareEnergy_occupancy A hprime
    have hprod : (∏p∈A,p)=maskProduct (selectedIndices ω) := by
      unfold A maskProduct
      rw [prod_image Subtype.val_injective.injOn]
    rw [hprod] at hO
    have h := hO.trans ((mem_filter.mp hw).2)
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    have hEeq : upperPEnergy (maskSquareEnergy T) ω T=squareEnergy A := by
      have hPrefix:tiltPrefix (lowerPrimes T) T=univ := by
        ext i
        simp [tiltPrefix]
      unfold upperPEnergy maskSquareEnergy A
      rw [hPrefix]
      rfl
    rw [hEeq]
    exact (div_le_iff₀ hz).mpr (by linarith [(div_le_iff₀ hE).mp h])
  apply (eventProb_mono hs).trans
  exact H.trans_eq (by field_simp)

theorem squarefree_grid_linear_upper (hM:MertensRecipQuant) :
    ∃ c:ℝ,0<c ∧ ∀ (T:ℕ) (z:ℝ),0<z→
      eventProb (univ.filter (fun ω:PrimeBits (lowerPrimes T)=>
        occupancy (maskProduct (selectedIndices ω))≤z))≤c*z := by
  obtain ⟨C,hC,hblock⟩:=block_moment_bounds hM
  apply squarefree_grid_upper_of_local hM C hC.le
  · intro i A hA
    have hd:Disjoint A (upperBlock i) := by
      rw [disjoint_left]
      intro p hp h' 
      exact (mem_sdiff.mp h').2 (hA hp)
    have H := (hblock i A hd).1
    simp_rw [maskNats_eq_image] at H
    change expect (fun ω:PrimeBits (upperBlock i)=>
      (squareEnergy (A∪(selectedIndices ω).image Subtype.val))^2-(squareEnergy A)^2)
      ≤ C*squareEnergy A*((2:ℝ)^A.card/Real.exp (i:ℝ))
    simpa only [mul_div_assoc] using H
  · intro i A hA
    have hd:Disjoint A (upperBlock i) := by
      rw [disjoint_left]
      intro p hp h'
      exact (mem_sdiff.mp h').2 (hA hp)
    have H := (hblock i A hd).2
    change expect (fun ω:TiltBits (upperBlock i)=>
      squareEnergy (A∪(tiltSelected ω).image Subtype.val)-squareEnergy A)
      ≤ C*((2:ℝ)^A.card/Real.exp (i:ℝ))
    simpa only [blockDelta,maskNats_eq_image,mul_div_assoc] using H

#print axioms squarefree_grid_upper_of_local
#print axioms squarefree_grid_linear_upper
end
end Occupancy


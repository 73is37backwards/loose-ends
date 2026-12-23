module

public import problems.erdos_prime_occupation.lean.FactorialMoment
public import problems.erdos_prime_occupation.lean.JointRankTransfer
public import problems.erdos_prime_occupation.lean.OrdinaryMoment

@[expose] public section
namespace PrimeOccupation
open Finset Filter MeasureTheory ProbabilityTheory ErdosHall Occupancy ErdosPrimeTargets
open scoped BigOperators Topology ENNReal Classical
noncomputable section

theorem rankTupleWeight_prefix {r:ℕ} (d:Fin r→ℕ) :
    rankTupleWeight (prefixTuple d)=tupleWeight d := by
  unfold rankTupleWeight tupleWeight
  exact prod_congr rfl fun i _=>by rw [prefix_gapSize]

theorem jointGapProb_domination (hM:MertensRecipQuant) (hL:AuldNeammaneeLocal) (r:ℕ) :
    ∃ C>0, ∀ N d,d∈gapTuples r N→0≤jointGapProb N d ∧ jointGapProb N d≤C*tupleWeight d := by
  obtain ⟨C,hC,hdom⟩:=rankJoint_domination hM hL r
  refine ⟨C,hC,?_⟩
  intro N d hd
  obtain ⟨hpos,hsum⟩:=mem_gapTuples.mp hd
  have H:=hdom N (prefixTuple d) (prefixTuple_mono d hpos) (prefixTuple_pos d hpos)
    (fun i=>(prefixTuple_le_sum d i).trans hsum)
  simpa only [rankJoint,jointGapProb,rankTupleWeight_prefix] using H

theorem jointGapProb_relative (hM:MertensRecipQuant) (hL:AuldNeammaneeLocal) (r:ℕ) (ε:ℝ) (hε:0<ε) :
    ∃ K:ℕ,∀ N d,d∈gapTuples r N→(∀ i,K≤d i)→
      |jointGapProb N d-(1/Real.sqrt 2)^r*tupleWeight d|≤ε*tupleWeight d := by
  obtain ⟨K,hK⟩:=rankJoint_relative hM hL r ε hε
  refine ⟨K,?_⟩
  intro N d hd hg
  obtain ⟨hpos,hsum⟩:=mem_gapTuples.mp hd
  have H:=hK N (prefixTuple d) (prefixTuple_mono d hpos) (prefixTuple_pos d hpos)
    (fun i=>(prefixTuple_le_sum d i).trans hsum)
    (fun i=>by rw [prefix_gapSize]; exact hg i)
  simpa only [rankJoint,jointGapProb,rankTupleWeight_prefix] using H

theorem modelHalfNormal (hM:MertensRecipQuant) (hL:AuldNeammaneeLocal) :
    ModelHalfNormalLaw := by
  apply modelHalfNormal_of_pos_factorialMoments
  · intro j
    obtain ⟨C,hC,hdom⟩:=jointGapProb_domination hM hL j
    exact model_factorial_bound_of_gap j C hC.le (fun N d hd=>(hdom N d hd).2)
  · intro m hm
    obtain ⟨C,hC,hdom⟩:=jointGapProb_domination hM hL (2*m)
    exact model_factorial_limit_of_gap m hm C hC.le hdom (jointGapProb_relative hM hL (2*m))

#print axioms modelHalfNormal
end
end PrimeOccupation


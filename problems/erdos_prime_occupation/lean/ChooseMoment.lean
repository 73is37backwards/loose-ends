module
public import problems.erdos_prime_occupation.lean.JointSum
public import problems.erdos_prime_occupation.lean.OrderedTuples
@[expose] public section
open Finset Filter MeasureTheory ProbabilityTheory ErdosHall Occupancy
open scoped BigOperators Topology ENNReal Classical
namespace PrimeOccupation
noncomputable section

theorem orderedTuples_rankHits (A:Finset ℕ) (N r:ℕ) :
    orderedTuples (rankHits A N) r =
      (orderedTuples (Icc 1 N) r).filter (fun k=>∀ i,hitsAt A (k i)) := by
  ext k
  simp only [mem_orderedTuples,mem_filter,rankHits]
  exact ⟨fun ⟨h,hm⟩=>⟨⟨fun i=>(h i).1,hm⟩,
    fun i=>(h i).2⟩,
    fun ⟨⟨h,hm⟩,hh⟩=>⟨fun i=>⟨h i,hh i⟩,hm⟩⟩

theorem model_choose_moment (N r:ℕ) :
    (∑ ω:PrimeBits (modelPrimes N),((modelOccupation N ω).choose r:ℝ)) /
      (Fintype.card (PrimeBits (modelPrimes N)):ℝ) =
    ∑ k∈orderedTuples (Icc 1 N) r,eventProb (windowHitEvent (modelPrimes N) k) := by
  have H (ω:PrimeBits (modelPrimes N)) :
      ((modelOccupation N ω).choose r:ℝ) =
      ∑ k∈orderedTuples (Icc 1 N) r,
        if ∀ i,hitsAt (modelMask ω) (k i) then (1:ℝ) else 0 := by
    unfold modelOccupation
    rw [partialOccupation_eq_rankHits,←card_orderedTuples,orderedTuples_rankHits]
    rw [←sum_filter]
    simp
  simp_rw [H]
  rw [sum_comm]
  unfold eventProb windowHitEvent
  rw [sum_div]
  apply sum_congr rfl
  intro k hk
  rw [←sum_filter]
  simp

#print axioms model_choose_moment
end
end PrimeOccupation


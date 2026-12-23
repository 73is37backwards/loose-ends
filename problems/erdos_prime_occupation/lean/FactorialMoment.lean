module

public import problems.erdos_prime_occupation.lean.ChooseMoment
public import problems.erdos_prime_occupation.lean.GapRank
public import problems.erdos_prime_occupation.lean.GapTransfer
public import problems.erdos_prime_occupation.lean.CosineMoment

@[expose] public section
namespace PrimeOccupation
open Finset Filter MeasureTheory ProbabilityTheory ErdosHall Occupancy ErdosPrimeTargets
open scoped BigOperators Topology ENNReal Classical
noncomputable section

def jointGapProb (N:ℕ) {r:ℕ} (d:Fin r→ℕ) : ℝ :=
  eventProb (windowHitEvent (modelPrimes N) (prefixTuple d))

theorem model_choose_gap_sum (N r:ℕ) :
    (∑ ω:PrimeBits (modelPrimes N),((modelOccupation N ω).choose r:ℝ)) /
      (Fintype.card (PrimeBits (modelPrimes N)):ℝ) =
    ∑ d∈gapTuples r N,jointGapProb N d := by
  rw [model_choose_moment,sum_orderedTuples_gaps]
  rfl

theorem model_factorial_gap_sum (N r:ℕ) :
    (∑ ω:PrimeBits (modelPrimes N),((modelOccupation N ω).descFactorial r:ℝ)) /
      (Fintype.card (PrimeBits (modelPrimes N)):ℝ) =
    (r.factorial:ℝ)*∑ d∈gapTuples r N,jointGapProb N d := by
  simp_rw [Nat.descFactorial_eq_factorial_mul_choose,Nat.cast_mul]
  rw [←mul_sum,mul_div_assoc,model_choose_gap_sum]

theorem model_factorial_limit_of_gap (m:ℕ) (hm:0<m) (C:ℝ) (hC:0≤C)
    (hdom:∀ N d,d∈gapTuples (2*m) N→0≤jointGapProb N d ∧ jointGapProb N d≤C*tupleWeight d)
    (hlarge:∀ ε>0,∃ K:ℕ,∀ N d,d∈gapTuples (2*m) N→
      (∀i,K≤d i)→|jointGapProb N d-(1/Real.sqrt 2)^(2*m)*tupleWeight d|≤ε*tupleWeight d) :
    Tendsto (fun N:ℕ=>
      ((∑ ω:PrimeBits (modelPrimes N),((modelOccupation N ω).descFactorial (2*m):ℝ)) /
        (Fintype.card (PrimeBits (modelPrimes N)):ℝ))/(N:ℝ)^m)
      atTop (𝓝 (evenGaussMoment m)) := by
  simp_rw [model_factorial_gap_sum]
  exact even_factorial_gap_transfer m hm (@jointGapProb · (2*m)) C hC hdom hlarge

theorem model_factorial_bound_of_gap (r:ℕ) (C:ℝ) (hC:0≤C)
    (hdom:∀ N d,d∈gapTuples r N→jointGapProb N d≤C*tupleWeight d) :
    ∃ B:ℝ,0≤B ∧ ∀ N,
      (∑ ω:PrimeBits (modelPrimes N),((modelOccupation N ω).descFactorial r:ℝ)) /
      (Fintype.card (PrimeBits (modelPrimes N)):ℝ) ≤ B*(Real.sqrt (N:ℝ))^r := by
  obtain ⟨D,hD,hbound⟩:=all_gap_order_bound
  refine ⟨(r.factorial:ℝ)*C*D^r,by positivity,?_⟩
  intro N
  rw [model_factorial_gap_sum]
  calc
    _ ≤ (r.factorial:ℝ)*∑ d∈gapTuples r N,C*tupleWeight d :=
      mul_le_mul_of_nonneg_left (sum_le_sum (hdom N)) (by positivity)
    _ = (r.factorial:ℝ)*C*(∑ d∈gapTuples r N,tupleWeight d) := by rw [←mul_sum]; ring
    _ ≤ (r.factorial:ℝ)*C*(D*Real.sqrt (N:ℝ))^r := mul_le_mul_of_nonneg_left (hbound r N) (by positivity)
    _ = _ := by rw [mul_pow]; ring

#print axioms model_factorial_limit_of_gap
#print axioms model_factorial_bound_of_gap
end
end PrimeOccupation


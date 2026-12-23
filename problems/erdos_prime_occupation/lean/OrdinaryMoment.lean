module
public import problems.erdos_prime_occupation.lean.ModelMeasure
public import Mathlib.Combinatorics.Enumerative.Stirling
@[expose] public section
open Filter Finset
open scoped BigOperators Topology
namespace PrimeOccupation
noncomputable section

def factorialAverage (N r:ℕ) : ℝ :=
  (∑ ω : Occupancy.PrimeBits (modelPrimes N), ((modelOccupation N ω).descFactorial r:ℝ)) /
    Fintype.card (Occupancy.PrimeBits (modelPrimes N))

theorem factorialAverage_nonneg (N r:ℕ) : 0≤factorialAverage N r := by
  unfold factorialAverage
  positivity

theorem normalizedPowerAverage_eq (N r:ℕ) :
    (∑ ω : Occupancy.PrimeBits (modelPrimes N),(modelNormalized N ω)^r) /
      Fintype.card (Occupancy.PrimeBits (modelPrimes N)) =
    ∑ j ∈ range (r+1), (Nat.stirlingSecond r j:ℝ) *
      (factorialAverage N j/(Real.sqrt N)^r) := by
  unfold modelNormalized factorialAverage
  simp_rw [div_pow, ← Nat.cast_pow, Nat.pow_eq_sum_stirlingSecond_mul_descFactorial,
    Nat.cast_sum,Nat.cast_mul]
  rw [←sum_div,sum_comm,sum_div,sum_div]
  apply sum_congr rfl
  intro j hj
  rw [←mul_sum]
  ring

theorem lowerFactorialTerm_tendsto_zero (j r:ℕ) (hjr:j<r)
    (C:ℝ) (_hC:0≤C)
    (hBound:∀N:ℕ,factorialAverage N j≤C*(Real.sqrt N)^j) :
    Tendsto (fun N:ℕ=>factorialAverage N j/(Real.sqrt N)^r) atTop (𝓝 0) := by
  have hD : Tendsto (fun N:ℕ=>(Real.sqrt (N:ℝ))^(r-j)) atTop atTop :=
    (tendsto_pow_atTop (Nat.sub_pos_of_lt hjr).ne').comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hU : Tendsto (fun N:ℕ=>C/(Real.sqrt N)^(r-j)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hD
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hU
  · exact Eventually.of_forall fun N=>div_nonneg (factorialAverage_nonneg N j) (by positivity)
  · filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
    have heq : (Real.sqrt (N:ℝ))^r=(Real.sqrt (N:ℝ))^j*(Real.sqrt (N:ℝ))^(r-j) := by
      rw [←pow_add,show j+(r-j)=r by omega]
    rw [heq]
    have hpos : 0<Real.sqrt (N:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hN)
    have hposj : 0<(Real.sqrt (N:ℝ))^j := pow_pos hpos _
    calc
      _ ≤ C*(Real.sqrt (N:ℝ))^j / ((Real.sqrt (N:ℝ))^j*(Real.sqrt (N:ℝ))^(r-j)) :=
        div_le_div_of_nonneg_right (hBound N) (by positivity)
      _ = C/(Real.sqrt (N:ℝ))^(r-j) := by
        field_simp [hpos.ne']

theorem modelHalfNormal_of_factorialMoments
    (hBound:∀j:ℕ,∃C:ℝ,0≤C ∧ ∀N:ℕ,factorialAverage N j≤C*(Real.sqrt N)^j)
    (hEven:∀m:ℕ,Tendsto (fun N:ℕ=>factorialAverage N (2*m)/(N:ℝ)^m)
      atTop (𝓝 (evenGaussMoment m))) :
    ModelHalfNormalLaw := by
  apply modelHalfNormal_of_evenMoments
  intro m
  simp_rw [normalizedPowerAverage_eq]
  have hLower : Tendsto (fun N:ℕ=>∑ j ∈ range (2*m),
      (Nat.stirlingSecond (2*m) j:ℝ)*(factorialAverage N j/(Real.sqrt N)^(2*m)))
      atTop (𝓝 0) := by
    have H := tendsto_finsetSum (range (2*m)) fun j hj=>by
      obtain ⟨C,hC,h⟩:=hBound j
      exact (lowerFactorialTerm_tendsto_zero j (2*m) (mem_range.mp hj) C hC h).const_mul
        (Nat.stirlingSecond (2*m) j:ℝ)
    simpa using H
  have hLast : Tendsto (fun N:ℕ=>factorialAverage N (2*m)/(Real.sqrt N)^(2*m))
      atTop (𝓝 (evenGaussMoment m)) := by
    convert hEven m using 1
    funext N
    rw [pow_mul,Real.sq_sqrt (by positivity : 0≤(N:ℝ))]
  simp only [sum_range_succ,Nat.stirlingSecond_self,Nat.cast_one,one_mul]
  simpa using hLower.add hLast

theorem factorialAverage_zero (N:ℕ) : factorialAverage N 0=1 := by
  unfold factorialAverage
  simp only [Nat.descFactorial_zero,Nat.cast_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  exact div_self (by exact_mod_cast Fintype.card_ne_zero : ((Fintype.card (Occupancy.PrimeBits (modelPrimes N))):ℝ)≠0)

theorem modelHalfNormal_of_pos_factorialMoments
    (hBound:∀j:ℕ,∃C:ℝ,0≤C ∧ ∀N:ℕ,factorialAverage N j≤C*(Real.sqrt N)^j)
    (hEven:∀m:ℕ,0<m→Tendsto (fun N:ℕ=>factorialAverage N (2*m)/(N:ℝ)^m)
      atTop (𝓝 (evenGaussMoment m))) :
    ModelHalfNormalLaw := by
  refine modelHalfNormal_of_factorialMoments hBound fun m=>?_
  by_cases hm:m=0
  · subst m
    simp [factorialAverage_zero,evenGaussMoment]
  · exact hEven m (Nat.pos_of_ne_zero hm)

#print axioms modelHalfNormal_of_pos_factorialMoments

#print axioms modelHalfNormal_of_factorialMoments
end
end PrimeOccupation

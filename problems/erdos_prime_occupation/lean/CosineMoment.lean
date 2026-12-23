module
public import problems.erdos_prime_occupation.lean.CosineTaylor
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Topology.Algebra.Order.Floor
@[expose] public section
open Finset MeasureTheory Filter
open scoped BigOperators Topology
namespace PrimeOccupation
noncomputable section

def evenGaussMoment (k:ℕ) : ℝ :=
  (Nat.factorial (2*k):ℝ)/((2:ℝ)^k*(k.factorial:ℝ))

def cosMomentCoeff (t:ℝ) (j:ℕ) : ℝ :=
  (-1:ℝ)^j*t^(2*j)/((2*j).factorial:ℝ)

theorem cosinePolynomial_scaled (t x:ℝ) (k:ℕ) :
    cosinePolynomial k (t*x)=∑j∈range k,cosMomentCoeff t j*x^(2*j) := by
  unfold cosinePolynomial cosMomentCoeff
  apply sum_congr rfl
  intro j _
  rw [mul_pow]
  ring

theorem cosinePolynomial_integrable (μ:Measure ℝ) (hInt:∀k,Integrable (fun x:ℝ=>x^(2*k)) μ)
    (t:ℝ) (k:ℕ) : Integrable (fun x=>cosinePolynomial k (t*x)) μ := by
  simp_rw [cosinePolynomial_scaled]
  exact integrable_finsetSum _ (fun j _=>(hInt j).const_mul _)

theorem cosinePolynomial_integral (μ:Measure ℝ) (hInt:∀k,Integrable (fun x:ℝ=>x^(2*k)) μ)
    (t:ℝ) (k:ℕ) : (∫x,cosinePolynomial k (t*x)∂μ)=
      ∑j∈range k,cosMomentCoeff t j*(∫x,x^(2*j)∂μ) := by
  simp_rw [cosinePolynomial_scaled]
  rw [integral_finsetSum _ (fun j _=>(hInt j).const_mul _)]
  simp_rw [integral_const_mul]

theorem cosine_integrable_prob (μ:Measure ℝ) [IsProbabilityMeasure μ] (t:ℝ) :
    Integrable (fun x:ℝ=>Real.cos (t*x)) μ := by
  apply Integrable.of_bound (by fun_prop) 1
  exact ae_of_all _ (fun x=>by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (t*x))

theorem cosine_integral_error (μ:Measure ℝ) [IsProbabilityMeasure μ]
    (hInt:∀k,Integrable (fun x:ℝ=>x^(2*k)) μ) (t:ℝ) (k:ℕ) (hk:0<k) :
    |(∫x,Real.cos (t*x)∂μ)-(∫x,cosinePolynomial k (t*x)∂μ)|≤
      (|t|^(2*k)/((2*k).factorial:ℝ))*(∫x,x^(2*k)∂μ) := by
  rw [←integral_sub (cosine_integrable_prob μ t) (cosinePolynomial_integrable μ hInt t k)]
  calc
    _ ≤ ∫x,|(Real.cos (t*x)-cosinePolynomial k (t*x))|∂μ := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        (f:=fun x=>Real.cos (t*x)-cosinePolynomial k (t*x)) (μ:=μ)
    _ ≤ ∫x,(|t|^(2*k)/((2*k).factorial:ℝ))*x^(2*k)∂μ := by
      apply integral_mono ((cosine_integrable_prob μ t).sub (cosinePolynomial_integrable μ hInt t k)).abs
        ((hInt k).const_mul _)
      intro x
      have H:=cosinePolynomial_error k hk (t*x)
      rw [abs_mul,mul_pow,←abs_pow x,show |x^(2*k)|=x^(2*k) by
        exact abs_of_nonneg (by rw [pow_mul]; positivity)] at H
      convert H using 1; ring
    _ = _ := integral_const_mul _ _

theorem gaussCoeff (t:ℝ) (j:ℕ) :
    cosMomentCoeff t j*evenGaussMoment j=(-t^2/2)^j/(j.factorial:ℝ) := by
  unfold cosMomentCoeff evenGaussMoment
  rw [show -t^2/2=(-1)*(t^2/2) by ring,mul_pow,div_pow,pow_mul]
  have h1: (j.factorial:ℝ)≠0:=by positivity
  have h2: ((2*j).factorial:ℝ)≠0:=by positivity
  field_simp [h1,h2]

theorem gaussErrorCoeff (t:ℝ) (k:ℕ) :
    (|t|^(2*k)/((2*k).factorial:ℝ))*evenGaussMoment k=(t^2/2)^k/(k.factorial:ℝ) := by
  unfold evenGaussMoment
  rw [←abs_pow,abs_of_nonneg (by rw [pow_mul];positivity),pow_mul,div_pow]
  have h1:(k.factorial:ℝ)≠0:=by positivity
  have h2:((2*k).factorial:ℝ)≠0:=by positivity
  field_simp [h1,h2]

theorem cosine_moment_limit (μ:ℕ→Measure ℝ) [∀n,IsProbabilityMeasure (μ n)]
    (hInt:∀n k,Integrable (fun x:ℝ=>x^(2*k)) (μ n))
    (hMom:∀k,Tendsto (fun n=>∫x,x^(2*k)∂μ n) atTop (𝓝 (evenGaussMoment k)))
    (t:ℝ) :
    Tendsto (fun n=>∫x,Real.cos (t*x)∂μ n) atTop (𝓝 (Real.exp (-t^2/2))) := by
  have hPoly (k:ℕ):
      Tendsto (fun n=>∫x,cosinePolynomial k (t*x)∂μ n) atTop
        (𝓝 (∑j∈range k,(-t^2/2)^j/(j.factorial:ℝ))) := by
    simp_rw [cosinePolynomial_integral _ (hInt _)]
    have H := tendsto_finsetSum (range k) (fun j _=>(tendsto_const_nhds (x:=cosMomentCoeff t j)).mul (hMom j))
    simpa only [gaussCoeff] using H
  have hErr (k:ℕ):
      Tendsto (fun n=>(|t|^(2*k)/((2*k).factorial:ℝ))*(∫x,x^(2*k)∂μ n)) atTop
        (𝓝 ((t^2/2)^k/(k.factorial:ℝ))) := by
    simpa only [gaussErrorCoeff] using (tendsto_const_nhds (x:=|t|^(2*k)/((2*k).factorial:ℝ))).mul (hMom k)
  have hsum:Tendsto (fun k:ℕ=>∑j∈range k,(-t^2/2)^j/(j.factorial:ℝ)) atTop
      (𝓝 (Real.exp (-t^2/2))) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (-t^2/2)).tendsto_sum_nat
  have htail:Tendsto (fun k:ℕ=>(t^2/2)^k/(k.factorial:ℝ)) atTop (𝓝 0) :=
    FloorSemiring.tendsto_pow_div_factorial_atTop (t^2/2)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨Kp,hkp⟩:=Metric.tendsto_atTop.mp hsum (ε/4) (by linarith)
  obtain ⟨Ke,hke⟩:=eventually_atTop.mp ((tendsto_order.mp htail).2 (ε/4) (by linarith))
  let k:=max 1 (max Kp Ke)
  have hk:0<k:=by dsimp [k];omega
  have hks:=hkp k (by dsimp [k];omega)
  have hkt:=hke k (by dsimp [k];omega)
  obtain ⟨Np,hp⟩:=Metric.tendsto_atTop.mp (hPoly k) (ε/4) (by linarith)
  obtain ⟨Ne,he⟩:= eventually_atTop.mp ((tendsto_order.mp (hErr k)).2 (ε/2) (by linarith))
  refine ⟨max Np Ne,?_⟩
  intro n hn
  have hp' := hp n ((le_max_left _ _).trans hn)
  have he' := he n ((le_max_right _ _).trans hn)
  have H := cosine_integral_error (μ n) (hInt n) t k hk
  rw [Real.dist_eq] at hks hp' ⊢
  linarith [abs_sub_le (∫x,Real.cos (t*x)∂μ n) (∫x,cosinePolynomial k (t*x)∂μ n) (Real.exp (-t^2/2)),
    abs_sub_le (∫x,cosinePolynomial k (t*x)∂μ n) (∑j∈range k,(-t^2/2)^j/(j.factorial:ℝ)) (Real.exp (-t^2/2))]

#print axioms cosine_moment_limit
end
end PrimeOccupation


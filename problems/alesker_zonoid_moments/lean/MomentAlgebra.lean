module
public import problems.alesker_zonoid_moments.lean.PlanarAlgebra
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
@[expose] public section
open scoped BigOperators Classical
open MvPolynomial Finset Finsupp MeasureTheory
namespace AleskerMoment
noncomputable section

/-- Evaluation on the nonnegative orthant uniquely determines a polynomial. -/
theorem polynomial_ext_nonnegative {ι:Type*} {P Q:MvPolynomial ι ℝ}
    (h:∀ x:ι→ℝ,(∀i,0≤x i)→MvPolynomial.eval x P=MvPolynomial.eval x Q):P=Q:=by
  apply MvPolynomial.funext_set (fun _=>Set.Ici (0:ℝ))
    (fun _=>Set.Ici_infinite _)
  intro x hx
  exact h x (fun i=>hx i (Set.mem_univ _))

theorem coeff_positive_linear_pow {ι:Type*}[Fintype ι](a:ι→ℝ)
    (ha:∀i,0≤a i)(m:ℕ):CoeffPositive ((linearForm a)^m):=by
  classical
  intro c
  rw [linearForm,coeff_linearCombination_X_pow_of_fintype]
  by_cases hc:c.sum (fun _ k=>k)=m
  · rw [ite_eq_left hc]
    apply mul_nonneg (Nat.cast_nonneg _)
    exact prod_nonneg (fun i _=>pow_nonneg (ha i) _)
  · simp [hc]

/-- The moment polynomial of a symmetric interval with Minkowski radius a·λ. -/
def intervalMomentPoly {ι:Type*}[Fintype ι](a:ι→ℝ)(q:ℕ):MvPolynomial ι ℝ :=
  C (2/(2*(q:ℝ)+1))*(linearForm a)^(2*q+1)

theorem interval_moment_positive {ι:Type*}[Fintype ι](a:ι→ℝ)
    (ha:∀i,0≤a i)(q:ℕ):CoeffPositive (intervalMomentPoly a q):=by
  unfold intervalMomentPoly
  exact coeff_positive_mul_const _ (coeff_positive_linear_pow a ha _) (by positivity)

theorem eval_linear_form {ι:Type*}[Fintype ι](a x:ι→ℝ):
    MvPolynomial.eval x (linearForm a)=∑i,a i*x i:=by
  simp [linearForm,smul_eq_C_mul]

theorem eval_interval_moment {ι:Type*}[Fintype ι](a x:ι→ℝ)(q:ℕ):
    MvPolynomial.eval x (intervalMomentPoly a q)=
      (2/(2*(q:ℝ)+1))*(∑i,a i*x i)^(2*q+1):=by
  simp [intervalMomentPoly,eval_linear_form]

/-- Integrating a finite-support polynomial family coefficient by coefficient. -/
def polynomialAverage {ι α:Type*}[MeasurableSpace α](μ:Measure α)
    (E:Finset (ι→₀ℕ))(P:α→MvPolynomial ι ℝ):MvPolynomial ι ℝ :=
  ∑ ν∈E,monomial ν (∫ t,(P t).coeff ν ∂μ)

theorem coeff_polynomial_average {ι α:Type*}[MeasurableSpace α](μ:Measure α)
    (E:Finset (ι→₀ℕ))(P:α→MvPolynomial ι ℝ)(ν:ι→₀ℕ):
    (polynomialAverage μ E P).coeff ν =
      if ν∈E then ∫ t,(P t).coeff ν ∂μ else 0:=by
  classical
  simp [polynomialAverage,coeff_monomial,Finset.sum_ite_eq']

/-- Evaluation and integration commute when all coefficient functions are
integrable and the polynomials have a common finite support bound. -/
theorem eval_polynomial_average {ι α:Type*}[MeasurableSpace α](μ:Measure α)
    (E:Finset (ι→₀ℕ))(P:α→MvPolynomial ι ℝ)
    (hsupp:∀t,(P t).support⊆E)
    (hint:∀ν∈E,Integrable (fun t=>(P t).coeff ν) μ)
    (x:ι→ℝ):
    MvPolynomial.eval x (polynomialAverage μ E P)
      =∫ t,MvPolynomial.eval x (P t) ∂μ:=by
  classical
  have hrep:∀t,P t=∑ν∈E,monomial ν ((P t).coeff ν):=by
    intro t
    calc
      _=∑ν∈(P t).support,monomial ν ((P t).coeff ν):=(P t).as_sum
      _=_:=Finset.sum_subset (hsupp t) (fun ν _ hn=>by rw [MvPolynomial.notMem_support_iff.mp hn,monomial_zero])
  have hev:∀t,MvPolynomial.eval x (P t)=∑ν∈E,(P t).coeff ν*(ν.prod fun i n=>x i^n):=by
    intro t
    conv_lhs => rw [hrep t]
    simp only [map_sum,eval_monomial]
  have hev' : (fun t=>MvPolynomial.eval x (P t)) =
      (fun t=>∑ν∈E,(P t).coeff ν*(ν.prod fun i n=>x i^n)):=funext hev
  rw [hev',integral_finsetSum E]
  · unfold polynomialAverage
    simp only [map_sum,eval_monomial]
    apply sum_congr rfl
    intro ν hν
    rw [integral_mul_const]
  · intro ν hν
    exact (hint ν hν).mul_const _

theorem polynomial_average_positive {ι α:Type*}[MeasurableSpace α](μ:Measure α)
    (E:Finset (ι→₀ℕ))(P:α→MvPolynomial ι ℝ)
    (hP:∀t,CoeffPositive (P t)):CoeffPositive (polynomialAverage μ E P):=by
  classical
  intro ν
  rw [coeff_polynomial_average]
  split
  · exact integral_nonneg (fun t=>hP t ν)
  · exact le_rfl

/-- Radial coefficient positivity follows from a positive directional average.
The evaluation identity is precisely the geometric spherical integration step;
no assertion about its coefficients is assumed. -/
theorem coeff_positive_of_directional_average {ι α:Type*}[MeasurableSpace α]
    (μ:Measure α)(E:Finset (ι→₀ℕ))(P:α→MvPolynomial ι ℝ)
    (R:MvPolynomial ι ℝ){c:ℝ}(hc:0≤c)
    (hsupp:∀t,(P t).support⊆E)
    (hint:∀ν∈E,Integrable (fun t=>(P t).coeff ν) μ)
    (hP:∀t,CoeffPositive (P t))
    (heval:∀ x:ι→ℝ,(∀i,0≤x i)→MvPolynomial.eval x R=c*∫ t,MvPolynomial.eval x (P t) ∂μ):
    CoeffPositive R:=by
  have h:R=C c*polynomialAverage μ E P:=polynomial_ext_nonnegative (by
    intro x hx
    rw [heval x hx,map_mul,eval_C,eval_polynomial_average μ E P hsupp hint x])
  rw [h]
  exact coeff_positive_mul_const _ (polynomial_average_positive μ E P hP) hc

#print axioms polynomial_ext_nonnegative
#print axioms interval_moment_positive
#print axioms coeff_positive_of_directional_average
end
end AleskerMoment

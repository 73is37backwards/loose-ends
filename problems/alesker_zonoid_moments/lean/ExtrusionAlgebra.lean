module
public import problems.alesker_zonoid_moments.lean.MomentAlgebra
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
@[expose] public section
open scoped BigOperators
open MvPolynomial Finset Finsupp MeasureTheory
namespace AleskerMoment
noncomputable section

/-- The Fubini/binomial expression for an extruded fiber.
U i and V i are the integrals of the ith powers of the upper and lower
original fiber endpoints. The new endpoints are b+s and a-s. -/
def extrusionSlice (q:ℕ)(U V:ℕ→ℝ):Polynomial ℝ:=
  ∑ j∈range (2*q+2),Polynomial.monomial j
    (((2*q+1).choose j:ℝ)/(2*(q:ℝ)+1)*
      (U (2*q+1-j)-(-1:ℝ)^j*V (2*q+1-j)))

def extrusionFactor (q:ℕ):ℝ :=
  5*((2*q+1).choose (2*q-4):ℝ)/(2*(q:ℝ)+1)

theorem extrusion_factor_pos {q:ℕ}(hq:2≤q):0<extrusionFactor q:=by
  unfold extrusionFactor
  have H:0<(2*q+1).choose (2*q-4):=Nat.choose_pos (by omega)
  positivity

theorem extrusion_slice_coeff {q:ℕ}(hq:2≤q)(U V:ℕ→ℝ):
    (extrusionSlice q U V).coeff (2*q-4)=extrusionFactor q*((U 5-V 5)/5):=by
  classical
  have hidx:2*q-4∈range (2*q+2):=mem_range.mpr (by omega)
  have he:2*q-4=2*(q-2):=by omega
  have hs:(-1:ℝ)^(2*q-4)=1:=by rw [he,pow_mul];norm_num
  have hsub:2*q+1-(2*q-4)=5:=by omega
  unfold extrusionSlice
  rw [Polynomial.finsetSum_coeff,Finset.sum_eq_single (2*q-4)]
  · rw [Polynomial.coeff_monomial_same,hs,hsub]
    unfold extrusionFactor
    ring
  · intro j hj hne
    simp [Polynomial.coeff_monomial,Ne.symm hne]
  · intro hn; exact False.elim (hn hidx)

theorem eval_extrusion_slice (q:ℕ)(U V:ℕ→ℝ)(s:ℝ):
    (extrusionSlice q U V).eval s =
      ∑ j∈range (2*q+2),(((2*q+1).choose j:ℝ)/(2*(q:ℝ)+1)*
       (U (2*q+1-j)-(-1:ℝ)^j*V (2*q+1-j)))*s^j:=by
  simp [extrusionSlice,Polynomial.eval_finsetSum,Polynomial.eval_monomial]

/-- From the explicit Fubini endpoint identity, extraction of the indicated
new variable exponent yields a positive multiple of the original fourth
directional-moment polynomial. U,V may depend arbitrarily on the old
Minkowski scales; only their exact evaluated integral identities are used. -/
theorem extrusion_coefficient_transfer {m q:ℕ}(hq:2≤q)
    (P:MvPolynomial (Fin m) ℝ)(R:MvPolynomial (Fin (m+1)) ℝ)
    (hF:∀x:Fin m→ℝ,(∀i,0≤x i)→∃U V:ℕ→ℝ,
      MvPolynomial.eval x P=(U 5-V 5)/5 ∧
      ∀s:ℝ,0≤s→MvPolynomial.eval (Fin.cons s x) R =
        ∑ j∈range (2*q+2),(((2*q+1).choose j:ℝ)/(2*(q:ℝ)+1)*
          (U (2*q+1-j)-(-1:ℝ)^j*V (2*q+1-j)))*s^j):
    (MvPolynomial.finSuccEquiv ℝ m R).coeff (2*q-4)=C (extrusionFactor q)*P:=by
  apply polynomial_ext_nonnegative
  intro x hx
  obtain ⟨U,V,hP,hR⟩:=hF x hx
  let Q:=Polynomial.map (MvPolynomial.eval x) (MvPolynomial.finSuccEquiv ℝ m R)
  have he:Q=extrusionSlice q U V:=by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.Ici_infinite (0:ℝ)).mono ?_
    intro s hs
    change Polynomial.eval s Q=(extrusionSlice q U V).eval s
    rw [←eval_eq_eval_mv_eval' x s R,eval_extrusion_slice]
    exact hR s hs
  have hcoeff:=congrArg (fun p:Polynomial ℝ=>p.coeff (2*q-4)) he
  rw [extrusion_slice_coeff hq] at hcoeff
  change (Polynomial.map (MvPolynomial.eval x) (MvPolynomial.finSuccEquiv ℝ m R)).coeff (2*q-4)=_ at hcoeff
  rw [coeff_eval_eq_eval_coeff] at hcoeff
  rw [map_mul,eval_C,hP]
  exact hcoeff

theorem extrusion_negative {m q:ℕ}(hq:2≤q)
    (P:MvPolynomial (Fin m) ℝ)(R:MvPolynomial (Fin (m+1)) ℝ)
    (ν:Fin m→₀ℕ)(hneg:P.coeff ν<0)
    (hF:∀x:Fin m→ℝ,(∀i,0≤x i)→∃U V:ℕ→ℝ,
      MvPolynomial.eval x P=(U 5-V 5)/5 ∧
      ∀s:ℝ,0≤s→MvPolynomial.eval (Fin.cons s x) R =
        ∑ j∈range (2*q+2),(((2*q+1).choose j:ℝ)/(2*(q:ℝ)+1)*
          (U (2*q+1-j)-(-1:ℝ)^j*V (2*q+1-j)))*s^j):
    R.coeff (ν.cons (2*q-4))<0:=by
  rw [←finSuccEquiv_coeff_coeff ν R (2*q-4),extrusion_coefficient_transfer hq P R hF,coeff_C_mul]
  exact mul_neg_of_pos_of_neg (extrusion_factor_pos hq) hneg

/-- Expand the endpoint Fubini integrand using the binomial theorem. -/
theorem extrusion_binomial_integrand (q:ℕ)(a b s:ℝ):
    ((b+s)^(2*q+1)-(a-s)^(2*q+1))/(2*(q:ℝ)+1)=
      ∑ j∈range (2*q+2),(((2*q+1).choose j:ℝ)/(2*(q:ℝ)+1)*
        (b^(2*q+1-j)-(-1:ℝ)^j*a^(2*q+1-j)))*s^j:=by
  rw [show b+s=s+b by ring,show a-s=(-s)+a by ring,add_pow,add_pow]
  rw [←sum_sub_distrib,div_eq_mul_inv,Finset.sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [show -s=(-1:ℝ)*s by ring,mul_pow]
  ring

theorem extrusion_fubini_expansion {β:Type*}[MeasurableSpace β](μ:Measure β)
    (a b:β→ℝ)(q:ℕ)
    (ha:∀k≤2*q+1,Integrable (fun y=>a y^k) μ)
    (hb:∀k≤2*q+1,Integrable (fun y=>b y^k) μ)
    (s:ℝ):
    (∫ y,((b y+s)^(2*q+1)-(a y-s)^(2*q+1))/(2*(q:ℝ)+1) ∂μ)=
      ∑ j∈range (2*q+2),(((2*q+1).choose j:ℝ)/(2*(q:ℝ)+1)*
        ((∫ y,b y^(2*q+1-j) ∂μ)-(-1:ℝ)^j*(∫ y,a y^(2*q+1-j) ∂μ)))*s^j:=by
  simp_rw [extrusion_binomial_integrand]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro j hj
    rw [integral_mul_const,integral_const_mul,integral_sub,integral_const_mul]
    · exact hb _ (Nat.sub_le _ _)
    · exact (ha _ (Nat.sub_le _ _)).const_mul _
  · intro j hj
    exact (((hb _ (Nat.sub_le _ _)).sub ((ha _ (Nat.sub_le _ _)).const_mul _)).const_mul _).mul_const _

/-- Only geometric input: the actual Fubini endpoint integral identity
for the original and extended bodies. The binomial expansion, comparison
of polynomials and extraction of the negative coefficient are verified. -/
theorem extrusion_negative_of_fibers {β:Type*}[MeasurableSpace β] {m q:ℕ}(hq:2≤q)
    (P:MvPolynomial (Fin m) ℝ)(R:MvPolynomial (Fin (m+1)) ℝ)
    (ν:Fin m→₀ℕ)(hneg:P.coeff ν<0)
    (hF:∀x:Fin m→ℝ,(∀i,0≤x i)→∃(μ:Measure β)(a b:β→ℝ),
      (∀k≤2*q+1,Integrable (fun y=>a y^k) μ) ∧
      (∀k≤2*q+1,Integrable (fun y=>b y^k) μ) ∧
      MvPolynomial.eval x P=(∫ y,(b y^5-a y^5)/5 ∂μ) ∧
      ∀s:ℝ,0≤s→MvPolynomial.eval (Fin.cons s x) R =
        ∫ y,((b y+s)^(2*q+1)-(a y-s)^(2*q+1))/(2*(q:ℝ)+1) ∂μ):
    R.coeff (ν.cons (2*q-4))<0:=by
  apply extrusion_negative hq P R ν hneg
  intro x hx
  obtain ⟨μ,a,b,ha,hb,hP,hR⟩:=hF x hx
  refine ⟨fun k=>∫ y,b y^k ∂μ,fun k=>∫ y,a y^k ∂μ,?_ ,?_⟩
  · rw [hP,integral_div,integral_sub (hb 5 (by omega)) (ha 5 (by omega))]
  · intro s hs
    rw [hR s hs,extrusion_fubini_expansion μ a b q ha hb s]


#print axioms extrusion_negative
end
end AleskerMoment

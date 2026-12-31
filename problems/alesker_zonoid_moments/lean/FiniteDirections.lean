module
public import problems.alesker_zonoid_moments.lean.GeometryCore
public import problems.alesker_zonoid_moments.lean.MomentAlgebra
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.Algebra.Ring.GeomSum
@[expose] public section
open scoped BigOperators ComplexConjugate Classical
open Finset MvPolynomial
namespace AleskerMoment
noncomputable section

/-- Root-of-unity cancellation on a mixed complex monomial. -/
theorem mixed_root_sum {N:ℕ}{ζ:ℂ}(hζ:IsPrimitiveRoot ζ N)(hN:0<N)
    {a b:ℕ}(ha:a<N)(hb:b<N):
    (∑k∈range N,(ζ^k)^a * (conj (ζ^k))^b)=if a=b then (N:ℂ) else 0:=by
  let w:=ζ^a*(conj ζ)^b
  have hunit:ζ*conj ζ=1:=by rw [Complex.mul_conj',hζ.norm'_eq_one hN.ne'];simp
  have hrep: (∑k∈range N,(ζ^k)^a*(conj (ζ^k))^b)=∑k∈range N,w^k:=by
    apply sum_congr rfl
    intro k hk
    dsimp [w]
    simp only [map_pow,mul_pow, ←pow_mul]
    rw [Nat.mul_comm k a,Nat.mul_comm k b]
  rw [hrep]
  by_cases hab:a=b
  · subst b
    have hw:w=1:=by
      dsimp [w]
      rw [←mul_pow,hunit,one_pow]
    simp [hw]
  · rw [ite_eq_right hab]
    have hw:w≠1:=by
      intro hw
      have hh:ζ^a=ζ^b:=by
        calc
          _=ζ^a*((conj ζ)^b*ζ^b):=by
            rw [←mul_pow, mul_comm (conj ζ),hunit,one_pow,mul_one]
          _=w*ζ^b:=by dsimp [w];ring
          _=_:=by rw [hw,one_mul]
      exact hab (hζ.pow_inj ha hb hh)
    have hpow:w^N=1:=by
      have hconj:(conj ζ)^N=1:=by rw [←map_pow,hζ.pow_eq_one,map_one]
      dsimp [w]
      rw [mul_pow, ←pow_mul, ←pow_mul, Nat.mul_comm a N, Nat.mul_comm b N,pow_mul,pow_mul,hζ.pow_eq_one,hconj,one_pow,one_pow,mul_one]
    have H:=geom_sum_mul w N
    rw [hpow,sub_self] at H
    exact (mul_eq_zero.mp H).resolve_right (sub_ne_zero.mpr hw)

theorem finite_direction_sum_complex (q:ℕ)(x y:ℝ)
    {ζ:ℂ}(hζ:IsPrimitiveRoot ζ (2*q+1)):
    (∑k∈range (2*q+1),((2:ℂ)*((x*(ζ^k).re+y*(ζ^k).im:ℝ):ℂ))^(2*q))
      =(2*q+1:ℕ)*(Nat.choose (2*q) q:ℂ)*((x:ℂ)^2+(y:ℂ)^2)^q:=by
  let z:ℂ:=(x:ℂ)+(y:ℂ)*Complex.I
  let w:ℂ:=(x:ℂ)-(y:ℂ)*Complex.I
  have hdot:∀r:ℂ,(2:ℂ)*((x*r.re+y*r.im:ℝ):ℂ)=w*r+z*conj r:=by
    intro r
    apply Complex.ext <;> simp [z,w,Complex.mul_re,Complex.mul_im] <;> ring
  have hprod:w*z=(x:ℂ)^2+(y:ℂ)^2:=by
    dsimp [w,z]
    rw [show ((x:ℂ)-(y:ℂ)*Complex.I)*((x:ℂ)+(y:ℂ)*Complex.I) =
      (x:ℂ)^2-(y:ℂ)^2*Complex.I^2 by ring,Complex.I_sq]
    ring
  have hexp:∀k:ℕ,(w*ζ^k+z*conj (ζ^k))^(2*q)=
      ∑ j∈range (2*q+1),((2*q).choose j:ℂ)*w^j*z^(2*q-j)*
        ((ζ^k)^j*(conj (ζ^k))^(2*q-j)):=by
    intro k
    rw [add_pow]
    apply sum_congr rfl
    intro j hj
    rw [mul_pow,mul_pow]
    ring
  simp_rw [hdot,hexp]
  rw [sum_comm]
  simp_rw [←mul_sum]
  have hsum:∀j∈range (2*q+1),
     (∑ k∈range (2*q+1),(ζ^k)^j*(conj (ζ^k))^(2*q-j))=
      if j=q then ((2*q+1:ℕ):ℂ) else (0:ℂ):=by
    intro j hj
    have hj':j<2*q+1:=mem_range.mp hj
    rw [mixed_root_sum hζ (by omega) hj' (by omega : 2*q-j<2*q+1)]
    by_cases h:j=q
    · subst j; simp [show 2*q-q=q by omega]
    · have h':j≠2*q-j:=by omega
      simp [h,h']
  have hsub : (∑ j∈range (2*q+1),((2*q).choose j:ℂ)*w^j*z^(2*q-j)*
       (∑ k∈range (2*q+1),(ζ^k)^j*(conj (ζ^k))^(2*q-j))) =
      ∑ j∈range (2*q+1),((2*q).choose j:ℂ)*w^j*z^(2*q-j)*
        (if j=q then ((2*q+1:ℕ):ℂ) else (0:ℂ)):=by
    apply sum_congr rfl
    intro j hj
    rw [hsum j hj]
  rw [hsub]
  rw [Finset.sum_eq_single q]
  · simp [show 2*q-q=q by omega]
    calc
      _ = (2*q+1:ℕ)*((2*q).choose q:ℂ)*(w^q*z^q):=by push_cast; ring
      _ = _ := by rw [←mul_pow,hprod]; push_cast; ring
  · intro j hj hne
    simp [hne]
  · intro hh
    exact False.elim (hh (mem_range.mpr (by omega)))

/-- Finite exact quadrature on the plane. No spherical integration
or continuity in the direction is needed. There are 2q+1 unit directions
and a strictly positive radial coefficient. -/
theorem planar_finite_directions (q:ℕ):
    ∃ (e:Fin (2*q+1)→Vec 2)(c:ℝ),0<c ∧
      (∀k,∑i,(e k i)^2=1) ∧
      ∀x:Vec 2,(∑k,directionalWeight (e k) q x)=c*radialWeight q x:=by
  let ζ:ℂ:=Complex.exp (2*Real.pi*Complex.I/(2*q+1:ℕ))
  have hζ:IsPrimitiveRoot ζ (2*q+1):=Complex.isPrimitiveRoot_exp _ (by omega)
  let e:Fin (2*q+1)→Vec 2:=fun k i=>if i=0 then (ζ^k.val).re else (ζ^k.val).im
  let c:ℝ:=(2*q+1:ℕ)*((2*q).choose q:ℝ)/(2:ℝ)^(2*q)
  have hc:0<c:=by
    dsimp [c]
    have H:0<(2*q).choose q:=Nat.choose_pos (by omega)
    positivity
  refine ⟨e,c,hc,?_ ,?_⟩
  · intro k
    have hnorm:‖ζ^k.val‖=1:=by rw [norm_pow,hζ.norm'_eq_one (by omega),one_pow]
    simp [e,Fin.sum_univ_two]
    have H:=Complex.normSq_eq_norm_sq (ζ^k.val)
    rw [hnorm,one_pow,Complex.normSq_apply] at H
    nlinarith
  · intro x
    have H:=finite_direction_sum_complex q (x 0) (x 1) hζ
    have H' : (∑k∈range (2*q+1),((2:ℝ)*(x 0*(ζ^k).re+x 1*(ζ^k).im))^(2*q))=
      (2*q+1:ℕ)*((2*q).choose q:ℝ)*((x 0)^2+(x 1)^2)^q:=by
      exact_mod_cast H
    simp_rw [mul_pow] at H'
    rw [←mul_sum] at H'
    have h2:0<(2:ℝ)^(2*q):=by positivity
    have H'' : (∑k∈range (2*q+1),(x 0*(ζ^k).re+x 1*(ζ^k).im)^(2*q)) =
        ((2*q+1:ℕ)*((2*q).choose q:ℝ)*((x 0)^2+(x 1)^2)^q)/(2:ℝ)^(2*q) :=
      (eq_div_iff h2.ne').mpr (by rw [mul_comm]; exact H')
    unfold directionalWeight radialWeight
    simp [e,Fin.sum_univ_two,c]
    rw [Fin.sum_univ_eq_sum_range (fun k:ℕ=>((ζ^k).re*x 0+(ζ^k).im*x 1)^(2*q))]
    simpa [div_mul_eq_mul_div,mul_comm,mul_left_comm,mul_assoc] using H''

/-- Finite radial directional averaging at polynomial evaluation level. -/
theorem coeff_positive_of_finite_directions {ι I:Type*}[Fintype I]
    (P:I→MvPolynomial ι ℝ)(R:MvPolynomial ι ℝ){c:ℝ}(hc:0<c)
    (hP:∀i,CoeffPositive (P i))
    (heval:∀x:ι→ℝ,(∀i,0≤x i)→c*MvPolynomial.eval x R=∑i,MvPolynomial.eval x (P i)):
    CoeffPositive R:=by
  have he:R=C c⁻¹*(∑i,P i):=polynomial_ext_nonnegative (by
    intro x hx
    simp only [map_mul,eval_C,map_sum,←heval x hx]
    field_simp [hc.ne'])
  rw [he]
  exact coeff_positive_mul_const _ (coeff_positive_sum univ P (fun i _=>hP i)) (inv_nonneg.mpr hc.le)

#print axioms planar_finite_directions
end
end AleskerMoment

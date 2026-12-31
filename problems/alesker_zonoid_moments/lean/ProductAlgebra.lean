module
public import problems.alesker_zonoid_moments.lean.MomentAlgebra
public import Mathlib.Algebra.MvPolynomial.Rename
@[expose] public section
open scoped BigOperators
open MvPolynomial Finset Finsupp
namespace AleskerMoment
noncomputable section

/-- Add one orthogonal interval. This is the binomial/Fubini polynomial;
P k is the kth radial moment polynomial before adjoining the interval. -/
def orthogonalExtension {m:ℕ}(q:ℕ)(P:ℕ→MvPolynomial (Fin m) ℝ):
    MvPolynomial (Fin (m+1)) ℝ :=
  ∑ j∈range (q+1),monomial (Finsupp.single (0:Fin (m+1)) (2*j+1))
    (2*(q.choose j:ℝ)/(2*(j:ℝ)+1)) * rename Fin.succ (P (q-j))

def orthogonalExponent {m:ℕ}(ν:Fin m→₀ℕ):Fin (m+1)→₀ℕ :=
  Finsupp.single 0 1+ν.mapDomain Fin.succ

theorem orthogonal_exponent_zero {m:ℕ}(ν:Fin m→₀ℕ):
    orthogonalExponent ν 0=1:=by
  unfold orthogonalExponent
  rw [Finsupp.add_apply,Finsupp.single_eq_same,Finsupp.mapDomain_of_notMem_range]
  · simp
  · intro h
    obtain ⟨i,hi⟩:=h
    exact Fin.succ_ne_zero i hi

theorem orthogonal_coeff {m:ℕ}(q:ℕ)(P:ℕ→MvPolynomial (Fin m) ℝ)
    (ν:Fin m→₀ℕ):
    (orthogonalExtension q P).coeff (orthogonalExponent ν)=2*(P q).coeff ν:=by
  classical
  unfold orthogonalExtension
  rw [coeff_sum]
  have h0:0∈range (q+1):=by simp
  rw [Finset.sum_eq_single 0]
  · simp only [zero_add,Nat.choose_zero_right,Nat.cast_one,mul_one,
      Nat.cast_zero,mul_zero,Nat.sub_zero,div_one]
    rw [orthogonalExponent,coeff_monomial_mul,coeff_rename_mapDomain Fin.succ (Fin.succ_injective m)]
  · intro j hj hj0
    rw [coeff_monomial_mul',ite_eq_right]
    intro h
    have H:=h (0:Fin (m+1))
    rw [Finsupp.single_eq_same,orthogonal_exponent_zero] at H
    omega
  · intro h; exact False.elim (h h0)

theorem eval_orthogonal_extension {m:ℕ}(q:ℕ)(P:ℕ→MvPolynomial (Fin m) ℝ)
    (s:ℝ)(x:Fin m→ℝ):
    MvPolynomial.eval (Fin.cons s x) (orthogonalExtension q P)=
      ∑ j∈range (q+1),(2*(q.choose j:ℝ)/(2*(j:ℝ)+1))*
        s^(2*j+1)*MvPolynomial.eval x (P (q-j)):=by
  classical
  unfold orthogonalExtension
  simp only [map_sum,map_mul,eval_monomial,Finsupp.prod_single_index,
    Fin.cons_zero,pow_zero,eval_rename,Function.comp_def,Fin.cons_succ]

/-- Exact evaluation identity from Fubini implies a negative coefficient
under one orthogonal dimension extension. -/
theorem orthogonal_extension_negative {m:ℕ}(q:ℕ)
    (P:ℕ→MvPolynomial (Fin m) ℝ)(R:MvPolynomial (Fin (m+1)) ℝ)
    (ν:Fin m→₀ℕ)(hneg:(P q).coeff ν<0)
    (heval:∀ (s:ℝ)(x:Fin m→ℝ),0≤s→(∀i,0≤x i)→
      MvPolynomial.eval (Fin.cons s x) R=
      ∑ j∈range (q+1),(2*(q.choose j:ℝ)/(2*(j:ℝ)+1))*
        s^(2*j+1)*MvPolynomial.eval x (P (q-j))):
    R.coeff (orthogonalExponent ν)<0:=by
  have he:R=orthogonalExtension q P:=polynomial_ext_nonnegative (by
    intro x hx
    have ex:Fin.cons (x 0) (fun i=>x i.succ)=x:=by
      funext i
      exact Fin.cases (by simp) (fun j=>by simp) i
    rw [←ex,heval _ _ (hx _) (fun i=>hx i.succ),eval_orthogonal_extension])
  rw [he,orthogonal_coeff]
  linarith

end
end AleskerMoment

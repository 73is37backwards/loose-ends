module
public import problems.erdos_erdelyi_markov_gap.lean.Definitions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section
namespace MarkovGap
open Polynomial Finset Filter Topology
open scoped BigOperators
noncomputable section

theorem lift_eval {n : ℕ} {p : ℂ[X]} (hdeg : p.natDegree≤n) {w : ℂ} (hw : w≠0) :
    (liftPoly n p).eval w=w^n*p.eval (joukowski w) := by
  rw [liftPoly,Polynomial.eval_finsetSum,Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg),mul_sum]
  apply sum_congr rfl
  intro k hk
  have hkn : k≤n := Nat.le_of_lt_succ (mem_range.mp hk)
  simp only [eval_mul,eval_C,eval_pow,eval_X,eval_add,eval_one]
  rw [show joukowski w=(w^2+1)/(2*w) by unfold joukowski; field_simp [hw]]
  rw [div_pow,mul_pow,show w^n=w^(n-k)*w^k by rw [←pow_add,Nat.sub_add_cancel hkn]]
  field_simp [hw]

theorem lift_norm_eval {n : ℕ} {p : ℂ[X]} (hdeg : p.natDegree≤n) {w : ℂ} (hw : w≠0) :
    ‖(liftPoly n p).eval w‖=‖w‖^n*‖p.eval (joukowski w)‖ := by
  rw [lift_eval hdeg hw,norm_mul,norm_pow]

theorem lift_unit_bound {p : ℂ[X]} {n : ℕ} (hdeg : p.natDegree≤n) (hb : Bounded p) :
    ∀ w : ℂ, ‖w‖=1 → ‖(liftPoly n p).eval w‖≤1 := by
  intro w hw
  have hn : w≠0 := by intro h; simp [h] at hw
  rw [lift_norm_eval hdeg hn,hw,one_pow,one_mul]
  have hJ : joukowski w=(w.re:ℂ) := by
    unfold joukowski
    rw [Complex.inv_eq_conj hw]
    apply Complex.ext <;> simp
  rw [hJ]
  have hr : |w.re|≤1 := (Complex.abs_re_le_norm w).trans_eq hw
  exact hb _ (abs_le.mp hr)

theorem cheb_bounded (j : ℕ) : Bounded (cheb j) := by
  intro x hx
  have hh : |x|≤1 := abs_le.mpr hx
  have he := Polynomial.Chebyshev.abs_eval_T_real_le_one (j:ℤ) hh
  rw [←Polynomial.Chebyshev.complex_ofReal_eval_T]
  simpa only [Complex.norm_real,Real.norm_eq_abs] using he

theorem cheb_joukowski (j : ℕ) {w : ℂ} (hw : w≠0) :
    (cheb j).eval (joukowski w)=(w^j+(w⁻¹)^j)/2 := by
  induction j using Nat.twoStepInduction with
  | zero => simp [cheb]
  | one => simp [cheb,joukowski]
  | more n h0 h1 =>
    have he : cheb (n+2)=2*X*cheb (n+1)-cheb n := by
      exact_mod_cast Polynomial.Chebyshev.T_add_two ℂ (n:ℤ)
    rw [he]
    simp only [eval_sub,eval_mul,eval_X,eval_ofNat,h0,h1]
    unfold joukowski
    rw [pow_succ,pow_succ,pow_succ,pow_succ]
    have hwi : w*w⁻¹=1 := mul_inv_cancel₀ hw
    linear_combination ((w^n+(w⁻¹)^n)/2)*hwi

theorem exists_cheb_expansion (n : ℕ) (p : ℂ[X]) (hdeg : p.natDegree≤n) :
    ∃ a : ℕ→ℂ, p=∑ j∈range (n+1), C (a j)*cheb j := by
  induction n generalizing p with
  | zero =>
    refine ⟨fun _=>p.coeff 0,?_⟩
    rw [eq_C_of_natDegree_le_zero hdeg]
    simp [cheb]
  | succ n ih =>
    let t := cheb (n+1)
    have ht : t.natDegree=n+1 := cheb_natDegree _
    have ht0 : t≠0 := by intro h; rw [h,natDegree_zero] at ht; omega
    let c := p.coeff (n+1)/t.leadingCoeff
    let q := p-C c*t
    have hq : q.natDegree≤n := by
      apply natDegree_le_iff_coeff_eq_zero.2
      intro k hk
      unfold q
      rw [coeff_sub,coeff_C_mul]
      by_cases he : k=n+1
      · subst k
        have htc : t.coeff (n+1)=t.leadingCoeff := by rw [leadingCoeff,ht]
        rw [htc]
        unfold c
        field_simp [leadingCoeff_ne_zero.mpr ht0]
        ring
      · have hk' : n+1<k := by omega
        rw [natDegree_le_iff_coeff_eq_zero.mp hdeg k hk',natDegree_le_iff_coeff_eq_zero.mp ht.le k hk',mul_zero,sub_zero]
    obtain ⟨a,ha⟩ := ih q hq
    refine ⟨fun j=>if j=n+1 then c else a j,?_⟩
    rw [sum_range_succ]
    have hs : (∑ j∈range (n+1),C (if j=n+1 then c else a j)*cheb j)=
      ∑ j∈range (n+1),C (a j)*cheb j := by
      apply sum_congr rfl
      intro j hj
      rw [ite_eq_right (by have := mem_range.mp hj; omega)]
    rw [hs,←ha]
    simp only
    change p=q+C c*t
    unfold q
    ring

end
end MarkovGap

module
public import problems.erdos_sarkozy_divisor_constant.lean.RoughSquarefree
public import problems.erdos_sarkozy_divisor_constant.lean.Mertens
@[expose] public section
namespace ErdosSarkozySharp
open Finset Real
open scoped BigOperators Classical

theorem roughProduct_pos (y:ℕ) : 0<roughProduct y := by
  unfold roughProduct
  apply prod_pos
  intro p hp
  have hpr : (1:ℝ)<p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
  have hpos : (0:ℝ)<p:=by linarith
  exact sub_pos.mpr ((div_lt_one hpos).mpr hpr)

theorem roughProduct_log_lower (y:ℕ) : -primeHarmonic y-2≤log (roughProduct y) := by
  unfold roughProduct
  rw [Real.log_prod (fun p hp=>by
    have H:(1:ℝ)<p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    exact (sub_pos.mpr ((div_lt_one (by linarith : 0<(p:ℝ))).mpr H)).ne')]
  have H := shifted_harmonic_le y.primesLE (N:=y) (fun p hp=>⟨(Nat.mem_primesLE.mp hp).2.two_le,(Nat.mem_primesLE.mp hp).1⟩)
  change _≤primeHarmonic y+2 at H
  have hh : -(∑p∈y.primesLE,1/((p:ℝ)-1))≤∑p∈y.primesLE,log (1-1/(p:ℝ)) := by
    rw [←sum_neg_distrib]
    apply sum_le_sum
    intro p hp
    have hp1:(1:ℝ)<p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt
    have hp0:(0:ℝ)<p:=by linarith
    have hp':0<(p:ℝ)-1:=by linarith
    have h:=one_sub_inv_le_log_of_pos (sub_pos.mpr ((div_lt_one hp0).mpr hp1))
    have he:1-(1-1/(p:ℝ))⁻¹= -(1/((p:ℝ)-1)):=by field_simp; ring
    rwa [he] at h
  linarith

theorem rough_product_uniform_lower : ∃ c:ℝ,0<c ∧ ∀ y:ℕ,2≤y→c/log (y:ℝ)≤roughProduct y := by
  obtain ⟨C,hC,hM⟩:=publishedMertens_proved.1
  refine ⟨exp (-C-2),exp_pos _,?_⟩
  intro y hy
  have hlog:0<log (y:ℝ):=log_pos (by exact_mod_cast (show 1<y by omega))
  have hH := (abs_le.mp (hM y hy)).2
  have h := roughProduct_log_lower y
  have hh : -C-2-ell y≤log (roughProduct y) := by linarith
  have E := exp_le_exp.mpr hh
  rw [exp_log (roughProduct_pos y),exp_sub,ell,exp_log hlog] at E
  exact E

theorem rough_tail_scalar {M L:ℝ} {m:ℕ} (_hM:0≤M) (hML:M≤L) (hm:10*L≤(m:ℝ)) :
    exp (4*M)/4^m≤exp (-6*L) := by
  have h4 : 1≤log (4:ℝ) := by
    have h:=one_sub_inv_le_log_of_pos (show 0<(2:ℝ) by norm_num)
    have he:log (4:ℝ)=2*log (2:ℝ):=by rw [show (4:ℝ)=2^2 by norm_num,log_pow]; norm_num
    rw [he]
    norm_num at h
    linarith
  have hm0:(0:ℝ)≤m:=Nat.cast_nonneg _
  have H := mul_le_mul_of_nonneg_left h4 hm0
  have he:exp (4*M)/4^m=exp (4*M-(m:ℝ)*log 4) := by
    rw [exp_sub,exp_nat_mul,exp_log (by norm_num : (0:ℝ)<4)]
  rw [he]
  apply exp_le_exp.mpr
  linarith

#print axioms rough_product_uniform_lower
#print axioms rough_tail_scalar
end ErdosSarkozySharp

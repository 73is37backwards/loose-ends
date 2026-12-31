module
public import problems.erdos_0983.lean.growth.UnionSupport
@[expose] public section
namespace Erdos983Intermediate.Growth
open Finset Real
open scoped BigOperators

noncomputable def unionLoss (n B P Q d:ℕ) : ℝ :=
  if Q=0 then 0 else min (2*(log (n:ℝ)-log (B:ℝ))-log (P:ℝ)-log (Q:ℝ))
    ((d:ℝ)*log (2*(Q:ℝ)))
noncomputable def unionPairWeight (n B P Q d:ℕ) (K:ℝ) : ℝ :=
  K^d*exp (-unionLoss n B P Q d)

theorem unionRest_prod_bound {n B y P Q:ℕ}{e:ℕ×ℕ}
    (h₁:e.1∈Icc 1 n) (h₂:e.2∈Icc 1 n) (hB:0<B)
    (hp₁:B<e.1.maxPrimeFac) (hp₂:B<e.2.maxPrimeFac)
    (hQ:0<Q) (hP:P≤unionFirst y e) (hQle:Q≤unionSecond y e) :
    B^2*P*Q*(∏ p∈unionRest y e,p)≤n^2 := by
  let f:=unionFirst y e
  let s:=unionSecond y e
  let F:=unionRest y e
  have hs:0<s:=hQ.trans_le hQle
  have hf:0<f:=hs.trans_le (unionSecond_le_first y e)
  have hsm:=unionSecond_mem hs
  have hfm:=unionFirst_mem hf
  have hneq:s≠f:=(mem_erase.mp hsm).1
  have hsf:s∉F:=notMem_erase _ _
  have hff:f∉F:=fun h=>(mem_erase.mp (mem_erase.mp h).2).1 rfl
  have hff':f∉insert s F:=by
    intro h
    rcases mem_insert.mp h with H|H
    · exact hneq H.symm
    · exact hff H
  have hEq : insert f (insert s F)=unionRough y e := by
    change insert f (insert s (((unionRough y e).erase f).erase s))=unionRough y e
    rw [insert_erase hsm,insert_erase hfm]
  have hprod := unionRough_prod_bound (y:=y) h₁ h₂ hB hp₁ hp₂
  rw [←hEq,prod_insert hff',prod_insert hsf] at hprod
  calc
    _≤ B^2*f*s*(∏ p∈F,p) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ hP) hQle)
    _= B^2*(f*(s*(∏ p∈F,p))) := by ring
    _≤n^2 := hprod

theorem unionRest_log_bound {n B y P Q:ℕ}{e:ℕ×ℕ}
    (h₁:e.1∈Icc 1 n) (h₂:e.2∈Icc 1 n) (hB:0<B)
    (hp₁:B<e.1.maxPrimeFac) (hp₂:B<e.2.maxPrimeFac)
    (hP0:0<P) (hQ0:0<Q) (hP:P≤unionFirst y e) (hQle:Q≤unionSecond y e) :
    ∑ p∈unionRest y e,log (p:ℝ)≤2*(log (n:ℝ)-log (B:ℝ))-log (P:ℝ)-log (Q:ℝ) := by
  have hprod:=unionRest_prod_bound h₁ h₂ hB hp₁ hp₂ hQ0 hP hQle
  have hpos : 0<∏ p∈unionRest y e,(p:ℝ) :=
    prod_pos (fun p hp=>by exact_mod_cast (unionRough_prime (unionRest_subset hp)).1.pos)
  have hR : (B:ℝ)^2*(P:ℝ)*(Q:ℝ)*(∏ p∈unionRest y e,(p:ℝ))≤(n:ℝ)^2 := by
    have H : ((B^2*P*Q*(∏ p∈unionRest y e,p):ℕ):ℝ)≤((n^2:ℕ):ℝ) := by exact_mod_cast hprod
    push_cast at H
    exact H
  have hB' : (0:ℝ)<B := by exact_mod_cast hB
  have hP' : (0:ℝ)<P := by exact_mod_cast hP0
  have hQ' : (0:ℝ)<Q := by exact_mod_cast hQ0
  have h := log_le_log (show 0<(B:ℝ)^2*(P:ℝ)*(Q:ℝ)*(∏p∈unionRest y e,(p:ℝ)) by positivity) hR
  rw [log_mul (by positivity) hpos.ne',log_mul (by positivity) hQ'.ne',
    log_mul (by positivity) hP'.ne',log_pow,log_pow,log_prod (fun p hp=>
      by exact_mod_cast (unionRough_prime (unionRest_subset hp)).1.ne_zero)] at h
  norm_num at h
  linarith

theorem union_pair_weight_lower {n B y P Q d:ℕ}{e:ℕ×ℕ}{K:ℝ}
    (h₁:e.1∈Icc 1 n) (h₂:e.2∈Icc 1 n) (hB:0<B)
    (hp₁:B<e.1.maxPrimeFac) (hp₂:B<e.2.maxPrimeFac)
    (hK:1≤K) (hd:(unionRest y e).card=d)
    (hP0:0<P) (hQ0:0<Q) (hP:P≤unionFirst y e) (hQle:Q≤unionSecond y e)
    (hQgt:unionSecond y e<2*Q) :
    unionPairWeight n B P Q d K≤∏ p∈unionRest y e,K/(p:ℝ) := by
  have H := unionRest_log_bound h₁ h₂ hB hp₁ hp₂ hP0 hQ0 hP hQle
  have J : ∑ p∈unionRest y e,log (p:ℝ)≤(d:ℝ)*log (2*(Q:ℝ)) := by
    calc
      _≤∑ p∈unionRest y e,log (2*(Q:ℝ)) := by
        apply sum_le_sum
        intro p hp
        apply log_le_log (by exact_mod_cast (unionRough_prime (unionRest_subset hp)).1.pos)
        exact_mod_cast ((unionRest_le_second hp).trans hQgt.le)
      _=(d:ℝ)*log (2*(Q:ℝ)) := by simp [hd,nsmul_eq_mul]
  have hL : ∑ p∈unionRest y e,log (p:ℝ)≤unionLoss n B P Q d := by
    simp only [unionLoss,hQ0.ne',ite_false]
    exact le_min H J
  have hpos : 0<∏ p∈unionRest y e,(p:ℝ) :=
    prod_pos (fun p hp=>by exact_mod_cast (unionRough_prime (unionRest_subset hp)).1.pos)
  rw [←log_prod (fun p hp=>by exact_mod_cast (unionRough_prime (unionRest_subset hp)).1.ne_zero)] at hL
  unfold unionPairWeight
  rw [prod_div_distrib,prod_const,hd,exp_neg,←div_eq_mul_inv]
  apply div_le_div_of_nonneg_left (by positivity) hpos
  rw [←exp_log hpos]
  exact exp_le_exp.mpr hL

#print axioms unionRest_prod_bound
#print axioms union_pair_weight_lower
end Erdos983Intermediate.Growth

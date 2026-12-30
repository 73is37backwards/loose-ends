module
public import problems.erdos_0983.lean.growth.MiddleScalar
public import problems.erdos_0983.lean.growth.MiddleRowSupport
public import problems.erdos_0983.lean.growth.UnionWeight
@[expose] public section
namespace Erdos983Intermediate.Growth
open Finset Real
open scoped BigOperators

theorem row_weight_from_budget {s:Finset ℕ} {y P Q d:ℕ} {K budget:ℝ}
    (hprime:∀ p∈s,p.Prime)
    (hK:0<K) (hP:0<P) (hQ:0<Q)
    (hPle:P≤rowFirst y s) (hQle:Q≤rowSecond y s) (hQgt:rowSecond y s<2*Q)
    (hd:(rowRest y s).card=d)
    (hbudget:log (∏ p∈rowRough y s,(p:ℝ))≤budget) :
    K^d * exp (-min (budget-log (P:ℝ)-log (Q:ℝ)) ((d:ℝ)*log (2*(Q:ℝ)))) ≤
      ∏ p∈rowRest y s,K/(p:ℝ) := by
  have hs : 0<rowSecond y s := hQ.trans_le hQle
  have hf : 0<rowFirst y s := hs.trans_le (rowSecond_le_first y s)
  have hpos : 0<∏ p∈rowRest y s,(p:ℝ) := prod_pos (fun p hp=>by exact_mod_cast
      (hprime p (mem_filter.mp (rowRest_subset hp)).1).pos)
  have hprodR : (∏ p∈rowRough y s,(p:ℝ))=
      (rowFirst y s:ℝ)*(rowSecond y s:ℝ)*(∏ p∈rowRest y s,(p:ℝ)) := by
    have H := congrArg (fun x:ℕ=>(x:ℝ)) (rowRough_product hs)
    push_cast at H
    exact H
  rw [hprodR,Real.log_mul (by positivity) hpos.ne',Real.log_mul (by positivity) (by positivity),
    Real.log_prod (fun p hp=>by exact_mod_cast (hprime p (mem_filter.mp (rowRest_subset hp)).1).ne_zero)] at hbudget
  have hLP : log (P:ℝ)≤log (rowFirst y s:ℝ) := Real.log_le_log (by exact_mod_cast hP) (by exact_mod_cast hPle)
  have hLQ : log (Q:ℝ)≤log (rowSecond y s:ℝ) := Real.log_le_log (by exact_mod_cast hQ) (by exact_mod_cast hQle)
  have H : ∑ p∈rowRest y s,log (p:ℝ)≤budget-log (P:ℝ)-log (Q:ℝ) := by linarith
  have J : ∑ p∈rowRest y s,log (p:ℝ)≤(d:ℝ)*log (2*(Q:ℝ)) := by
    calc
      _≤∑ p∈rowRest y s,log (2*(Q:ℝ)) := by
        apply sum_le_sum
        intro p hp
        exact Real.log_le_log (by exact_mod_cast (hprime p (mem_filter.mp (rowRest_subset hp)).1).pos)
          (by exact_mod_cast (rowRest_le_second hp).trans hQgt.le)
      _=(d:ℝ)*log (2*(Q:ℝ)) := by simp [hd,nsmul_eq_mul]
  have hL := le_min H J
  rw [←Real.log_prod (fun p hp=>by exact_mod_cast
      (hprime p (mem_filter.mp (rowRest_subset hp)).1).ne_zero)] at hL
  rw [prod_div_distrib,prod_const,hd,Real.exp_neg,←div_eq_mul_inv]
  apply div_le_div_of_nonneg_left (by positivity) hpos
  rw [←Real.exp_log hpos]
  exact Real.exp_le_exp.mpr hL

theorem row_smooth_weight {s:Finset ℕ} {n y P Q d:ℕ} {K:ℝ}
    (hprime:∀ p∈s,p.Prime) (hprod:∏ p∈s,p≤n)
    (hK:0<K) (hP:0<P) (hQ:0<Q)
    (hPle:P≤rowFirst y s) (hQle:Q≤rowSecond y s) (hQgt:rowSecond y s<2*Q)
    (hd:(rowRest y s).card=d) :
    polyWeight n P Q d K≤∏ p∈rowRest y s,K/(p:ℝ) := by
  unfold polyWeight
  apply row_weight_from_budget hprime hK hP hQ hPle hQle hQgt hd
  have hR : ∏ p∈rowRough y s,p≤n :=
    (prod_le_prod_of_subset_of_one_le (filter_subset _ _) (fun p hp _=>(hprime p hp).one_lt.le)).trans hprod
  apply Real.log_le_log
  · exact prod_pos (fun p hp=>by exact_mod_cast (hprime p (mem_filter.mp hp).1).pos)
  · have H : ((∏ p∈rowRough y s,p:ℕ):ℝ)≤(n:ℝ) := by exact_mod_cast hR
    push_cast at H
    exact H

theorem row_union_products {s t:Finset ℕ} {n B:ℕ}
    (hs:∀ p∈s,p.Prime) (_ht:∀ p∈t,p.Prime)
    (h₁:B*(∏ p∈s,p)≤n) (h₂:B*(∏ p∈t,p)≤n) :
    B^2*(∏ p∈s∪t,p)≤n^2 := by
  have hi : 0<∏ p∈s∩t,p := prod_pos (fun p hp=>(hs p (mem_inter.mp hp).1).pos)
  have H := Finset.prod_union_inter (f:=fun p:ℕ=>p) (s₁:=s) (s₂:=t)
  have J : (∏ p∈s∪t,p)≤(∏ p∈s,p)*(∏ p∈t,p) := by rw [←H]; exact Nat.le_mul_of_pos_right _ hi
  calc
    _≤B^2*((∏ p∈s,p)*(∏ p∈t,p)) := Nat.mul_le_mul_left _ J
    _=(B*(∏ p∈s,p))*(B*(∏ p∈t,p)) := by ring
    _≤n^2 := by simpa [pow_two] using Nat.mul_le_mul h₁ h₂

theorem row_union_weight {s t:Finset ℕ} {n B y P Q d:ℕ} {K:ℝ}
    (hs:∀ p∈s,p.Prime) (ht:∀ p∈t,p.Prime) (hB:0<B)
    (h₁:B*(∏ p∈s,p)≤n) (h₂:B*(∏ p∈t,p)≤n)
    (hK:0<K) (hP:0<P) (hQ:0<Q)
    (hPle:P≤rowFirst y (s∪t)) (hQle:Q≤rowSecond y (s∪t)) (hQgt:rowSecond y (s∪t)<2*Q)
    (hd:(rowRest y (s∪t)).card=d) :
    unionPairWeight n B P Q d K≤∏ p∈rowRest y (s∪t),K/(p:ℝ) := by
  have hprime : ∀ p∈s∪t,p.Prime := fun p hp=>(mem_union.mp hp).elim (hs p) (ht p)
  unfold unionPairWeight unionLoss
  rw [ite_eq_right hQ.ne']
  apply row_weight_from_budget hprime hK hP hQ hPle hQle hQgt hd
  have hprod := row_union_products hs ht h₁ h₂
  have hR := Nat.mul_le_mul_left (B^2) (prod_le_prod_of_subset_of_one_le
    (filter_subset (fun p=>y<p) (s∪t)) (fun p hp _=>(hprime p hp).one_lt.le))
  have J : (B:ℝ)^2*(∏ p∈rowRough y (s∪t),(p:ℝ))≤(n:ℝ)^2 := by
    have hN : B^2*(∏ p∈rowRough y (s∪t),p)≤n^2 := hR.trans hprod
    have H : ((B^2*(∏ p∈rowRough y (s∪t),p):ℕ):ℝ)≤((n^2:ℕ):ℝ) := by exact_mod_cast hN
    push_cast at H
    exact H
  have hpos : 0<∏ p∈rowRough y (s∪t),(p:ℝ) := prod_pos
    (fun p hp=>by exact_mod_cast (hprime p (mem_filter.mp hp).1).pos)
  have h := Real.log_le_log (show 0<(B:ℝ)^2*(∏ p∈rowRough y (s∪t),(p:ℝ)) by positivity) J
  rw [Real.log_mul (by positivity) hpos.ne',Real.log_pow,Real.log_pow] at h
  norm_num at h
  linarith

theorem row_two_product_le {s:Finset ℕ} {B n p q:ℕ}
    (hprime:∀ x∈s,x.Prime) (hprod:B*(∏ p∈s,p)≤n)
    (hp:p∈s) (hq:q∈s) (hne:p≠q) : B*p*q≤n := by
  have H : ({p,q}:Finset ℕ)⊆s := insert_subset hp (singleton_subset_iff.mpr hq)
  have J := prod_le_prod_of_subset_of_one_le H (fun x hx _=>(hprime x hx).one_lt.le)
  rw [prod_insert (by simpa using hne),prod_singleton] at J
  simpa [Nat.mul_assoc] using (Nat.mul_le_mul_left B J).trans hprod

theorem row_three_union_pair_bound {s t:Finset ℕ} {B n p q z:ℕ}
    (hs:∀ x∈s,x.Prime) (ht:∀ x∈t,x.Prime)
    (h₁:B*(∏ p∈s,p)≤n) (h₂:B*(∏ p∈t,p)≤n)
    (hp:p∈s∪t) (hq:q∈s∪t) (hz:z∈s∪t)
    (hpq:p≠q) (hpz:p≠z) (hqz:q≠z) (hqp:q≤p) (hzq:z≤q) :
    B*q*z≤n := by
  have hchoice : (p∈s ∧ q∈s)∨(p∈s ∧ z∈s)∨(q∈s ∧ z∈s)∨
      (p∈t ∧ q∈t)∨(p∈t ∧ z∈t)∨(q∈t ∧ z∈t) := by
    have H:=mem_union.mp hp
    have J:=mem_union.mp hq
    have K:=mem_union.mp hz
    tauto
  rcases hchoice with h|h|h|h|h|h
  · exact (Nat.mul_le_mul (Nat.mul_le_mul_left B hqp) hzq).trans (row_two_product_le hs h₁ h.1 h.2 hpq)
  · exact (Nat.mul_le_mul_right z (Nat.mul_le_mul_left B hqp)).trans (row_two_product_le hs h₁ h.1 h.2 hpz)
  · exact row_two_product_le hs h₁ h.1 h.2 hqz
  · exact (Nat.mul_le_mul (Nat.mul_le_mul_left B hqp) hzq).trans (row_two_product_le ht h₂ h.1 h.2 hpq)
  · exact (Nat.mul_le_mul_right z (Nat.mul_le_mul_left B hqp)).trans (row_two_product_le ht h₂ h.1 h.2 hpz)
  · exact row_two_product_le ht h₂ h.1 h.2 hqz

theorem row_union_triple_weight {s t:Finset ℕ} {n B y P Q:ℕ} {K:ℝ}
    (hs:∀ p∈s,p.Prime ∧ p≤B) (ht:∀ p∈t,p.Prime ∧ p≤B) (hB:0<B)
    (h₁:B*(∏ p∈s,p)≤n) (h₂:B*(∏ p∈t,p)≤n)
    (hK:0<K) (hP:0<P) (hQ:0<Q)
    (hPle:P≤rowFirst y (s∪t)) (hQle:Q≤rowSecond y (s∪t))
    (hd:(rowRest y (s∪t)).card=1) :
    middleTripleWeight n B P Q K≤∏ p∈rowRest y (s∪t),K/(p:ℝ) := by
  let p:=rowFirst y (s∪t)
  let q:=rowSecond y (s∪t)
  obtain ⟨z,hz⟩:=card_eq_one.mp hd
  have hzm : z∈rowRest y (s∪t) := by rw [hz]; simp
  have hqpos : 0<q := hQ.trans_le hQle
  have hppos : 0<p := hqpos.trans_le (rowSecond_le_first y (s∪t))
  have hpR := rowFirst_mem hppos
  have hqR := rowSecond_mem hqpos
  have hprime : ∀ p∈s∪t,p.Prime ∧ p≤B := fun p hp=>(mem_union.mp hp).elim (hs p) (ht p)
  have hpM : p∈s∪t := (mem_filter.mp hpR).1
  have hqM : q∈s∪t := (mem_filter.mp (mem_erase.mp hqR).2).1
  have hzM : z∈s∪t := (mem_filter.mp (rowRest_subset hzm)).1
  have hpq : p≠q := (mem_erase.mp hqR).1.symm
  have hpz : p≠z := (mem_erase.mp (mem_erase.mp hzm).2).1.symm
  have hqz : q≠z := (mem_erase.mp hzm).1.symm
  have hqp : q≤p := rowSecond_le_first y (s∪t)
  have hzq : z≤q := rowRest_le_second hzm
  have H := row_three_union_pair_bound (fun x hx=>(hs x hx).1) (fun x hx=>(ht x hx).1)
    h₁ h₂ hpM hqM hzM hpq hpz hqz hqp hzq
  have hzpos : 0<z := (hprime z hzM).1.pos
  have Hlog := Real.log_le_log (show 0<(B:ℝ)*(q:ℝ)*(z:ℝ) by positivity) (show (B:ℝ)*(q:ℝ)*(z:ℝ)≤n by exact_mod_cast H)
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)] at Hlog
  have hpB : log (p:ℝ)≤log (B:ℝ) := Real.log_le_log (by exact_mod_cast hppos) (by exact_mod_cast (hprime p hpM).2)
  have hLz : log (z:ℝ)≤log (q:ℝ) := Real.log_le_log (by exact_mod_cast hzpos) (by exact_mod_cast hzq)
  have hLP : log (P:ℝ)≤log (p:ℝ) := Real.log_le_log (by exact_mod_cast hP) (by exact_mod_cast hPle)
  have hLQ : log (Q:ℝ)≤log (q:ℝ) := Real.log_le_log (by exact_mod_cast hQ) (by exact_mod_cast hQle)
  have hbound : log (z:ℝ)+(log (P:ℝ)+log (Q:ℝ))/2≤(3*log (n:ℝ)-log (B:ℝ))/4 := by linarith
  rw [hz,prod_singleton]
  unfold middleTripleWeight
  rw [show K/(z:ℝ)=K*exp (-log (z:ℝ)) by rw [Real.exp_neg,Real.exp_log (by exact_mod_cast hzpos : (0:ℝ)<z),div_eq_mul_inv]]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hK.le

#print axioms row_smooth_weight
#print axioms row_union_weight
#print axioms row_union_triple_weight
end Erdos983Intermediate.Growth

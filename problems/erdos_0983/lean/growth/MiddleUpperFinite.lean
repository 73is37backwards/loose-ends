module
public import problems.erdos_0983.lean.growth.MiddleForestGate
public import problems.erdos_0983.lean.growth.MiddleSupportBridge
public import problems.erdos_0983.lean.growth.MiddleApplications
public import problems.erdos_0983.lean.growth.MiddleCross
@[expose] public section
namespace Erdos983Intermediate.Growth
open Finset Real
open scoped BigOperators

/-- All three finite selection engines of the middle forest partition,
now discharged by the corresponding weighted row and graph lemmas. -/
theorem middle_upper_finite {n k t B Y0 Y1 L R0 R1 Mbound u m D l:ℕ} {K0 K1:ℝ}
    (hn:0<n) (hB:0<B) (hBn:B≤n) (hpow:n<B^3)
    (hY:n/B^2≤Y1) (hYB:Y1≤B)
    (hsize:n.primeCounting+t≤k)
    (hloBudget:2*R0+2≤Mbound)
    (hhiBudget:(2*(L+1)+1)*(2*(2*R1+2))≤Mbound)
    (hrn:Mbound≤n.primeCounting)
    (hU:2*Nat.log 2 n≤u) (hm:0<m) (hD:0<D)
    (hcell:8*m*(Nat.log 2 n+2)^2*(u+1)≤t)
    (hL:4≤L) (hcut:8*(n.sqrt+1)<B*L)
    (hy0:2≤Y0) (hy1:2≤Y1)
    (hcap0:4*u≤Y0/2) (hcap1:4*u≤Y1/2)
    (hK0:0<K0) (hK1:0<K1) (hKy0:K0≤Y0) (hKy1:K1≤Y1)
    (hsmall0:∑ p∈roughPool n Y0,K0/(p:ℝ)≤((Y0/2:ℕ):ℝ)/4)
    (hsmall1:∑ p∈roughPool n Y1,K1/(p:ℝ)≤((Y1/2:ℕ):ℝ)/4)
    (hmP:4*B≤m) (hpaths:4*(B+1)<(D/2)^l)
    (hDirect0:D*(B+1)+R0+(4*l+2)<m)
    (hDirect1:D*(B+1)+R1+(4*l+2)<m)
    (hpay0:8*(4*l+2)*Y0≤R0) (hpay1:8*(4*l+2)*Y1≤R1)
    (hyM0:4*l+2≤Y0) (hyM1:4*l+2≤Y1)
    (hR0:R0+(4*l+2)≤2*D*Y0) (hR1:R1+(4*l+2)≤2*D*Y1)
    (hmargin0:∀ d:ℕ,1≤d→log 4096+log (D:ℝ)<
      log (m:ℝ)+(d:ℝ)*log K0-X n+X n/((d:ℝ)+2)-(d:ℝ)*log 2)
    (hmarg3:log 4096+log (D:ℝ)<log (m:ℝ)+log K1-(3*X n-log (B:ℝ))/4)
    (hmargin1:∀ d:ℕ,2≤d→log 4096+log (D:ℝ)<
      log (m:ℝ)-2*(X n-log (B:ℝ))+2*(X n-log (B:ℝ))/((d:ℝ)+2)+(d:ℝ)*(log K1-log 2)) :
    ∀ A:Finset ℕ,A⊆Icc 1 n→A.card=k→BoundedWitness A Mbound := by
  have hm8 : 8*m≤t := by
    have hpos : 0<(Nat.log 2 n+2)^2 := by positivity
    have H := Nat.mul_le_mul_left (8*m) (show 1≤(Nat.log 2 n+2)^2 by omega)
    have J := Nat.mul_le_mul_left (8*m*(Nat.log 2 n+2)^2) (show 1≤u+1 by omega)
    simp only [Nat.mul_one] at H J
    exact (H.trans J).trans hcell
  have hcell8 : m*(Nat.log 2 n+2)^2*(u+1)≤t/8 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0<8)).mpr
    calc
      _=8*m*(Nat.log 2 n+2)^2*(u+1) := by ring
      _≤_ := hcell
  apply middle_forest_gate (Y0:=Y0) (Y1:=Y1) (L:=L) (R0:=R0) (R1:=R1) hB hpow hY hYB hsize hloBudget hhiBudget hrn
  · intro C hC hCsize hCB
    apply middle_smooth_select C Nat.primeFactors (n:=n) (B:=B) (m:=m) (u:=u) (D:=D) (l:=l) (y:=Y0) (R:=R0) (K:=K0) hn hBn hm hy0 hD
    · exact fun a ha=>middle_smooth_primes (hC ha) (hCB a ha)
    · exact fun a ha=>middle_smooth_prod (hC ha)
    · exact fun a ha=>(middle_factor_card (hC ha)).trans (by omega)
    · exact hcell8.trans (by omega)
    · exact hcap0
    · exact hK0
    · exact hKy0
    · exact hsmall0
    · exact hmP
    · exact hpaths
    · exact hDirect0
    · exact hpay0
    · exact hyM0
    · exact hR0
    · exact hmargin0
  · intro C V g h hC hpack hlabels _
    exact middle_cross_for_forest C V g h hC hpack hL hcut hlabels hpaths hDirect1 hm8 hpay1 hyM1
  · intro E hE hEall
    apply middle_pair_select E (fun e=>middleSmall B e.1) (fun e=>middleSmall B e.2)
      (n:=n) (B:=B) (m:=m) (u:=u) (D:=D) (l:=l) (y:=Y1) (R:=R1) (K:=K1) hB hBn hm hy1 hD
    · exact fun _ _ _ hp=>middle_small_mem hp
    · exact fun _ _ _ hp=>middle_small_mem hp
    · intro e he
      exact middle_small_product (hEall e he).1 hB (hEall e he).2.2.1
    · intro e he
      exact middle_small_product (hEall e he).2.1 hB (hEall e he).2.2.2
    · intro e he
      exact (middle_small_union_card (hEall e he).1 (hEall e he).2.1).trans hU
    · exact hcell8.trans hE
    · exact hcap1
    · exact hK1
    · exact hKy1
    · exact hsmall1
    · exact hmP
    · exact hpaths
    · exact hDirect1
    · exact hpay1
    · exact hyM1
    · exact hR1
    · exact hmarg3
    · exact hmargin1

#print axioms middle_upper_finite
end Erdos983Intermediate.Growth

module
public import problems.erdos_0983.lean.growth.MiddleSelect
public import problems.erdos_0983.lean.growth.MiddleWeight
public import problems.erdos_0983.lean.growth.WideUnionGate
@[expose] public section
namespace Erdos983Intermediate.Growth
open Finset Real
open scoped BigOperators

theorem middle_density_T_bound {D Q R y l:ℕ} (hyQ:y<2*Q) (hR:R+(4*l+2)≤2*D*y) :
    2*(2*D*(2*Q)+R+(4*l+2))≤16*D*Q := by
  have H := Nat.mul_le_mul_left (2*D) hyQ.le
  nlinarith only [H,hR]

theorem middle_smooth_select {ι:Type*} [DecidableEq ι] (C:Finset ι) (s:ι→Finset ℕ)
    {n B m u D l y R:ℕ} {K:ℝ}
    (hn:0<n) (hB:B≤n) (hm:0<m) (hy:2≤y) (hD:0<D)
    (hprime:∀ e∈C,∀ p∈s e,p.Prime ∧ p≤B)
    (hprod:∀ e∈C,∏ p∈s e,p≤n)
    (hcard:∀ e∈C,(s e).card≤u)
    (hsize:m*(Nat.log 2 n+2)^2*(u+1)≤C.card) (hcap:4*u≤y/2)
    (hK:0<K) (hKy:K≤y)
    (hsmall:∑ p∈roughPool n y,K/(p:ℝ)≤((y/2:ℕ):ℝ)/4)
    (hmP:4*B≤m) (hpaths:4*(B+1)<(D/2)^l)
    (hDirect:D*(B+1)+R+(4*l+2)<m)
    (hpay:8*(4*l+2)*y≤R) (hyM:4*l+2≤y) (hR:R+(4*l+2)≤2*D*y)
    (hmargin:∀ d:ℕ,1≤d→log 4096+log (D:ℝ)<
      log (m:ℝ)+(d:ℝ)*log K-X n+X n/((d:ℝ)+2)-(d:ℝ)*log 2) :
    ∃ E⊆C,E.card≤2*R+2 ∧ (y.primesLE∪E.biUnion s).card<E.card := by
  apply middle_select_rows C s (roughPool n y) (fun p=>K/(p:ℝ))
    (fun P Q d=>polyWeight n P Q d K) hB hm hy hprime hcard
  · intro e he p hp
    have H := mem_filter.mp (rowRest_subset hp)
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(hprime e he p H.1).2.trans hB,(hprime e he p H.1).1⟩,H.2⟩
  · intro p hp
    have hpY: y<p := (mem_filter.mp hp).2
    have hpos : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
    exact ⟨div_nonneg hK.le hpos.le,(div_le_one hpos).mpr (hKy.trans (by exact_mod_cast hpY.le))⟩
  · exact hsize
  · exact hcap
  · exact hsmall
  · exact hmP
  · exact hpaths
  · exact hDirect
  · exact hpay
  · exact hyM
  · intro P Q d hP hQ hd
    unfold polyWeight
    positivity
  · intro P Q d hP hQ hd e he hPle hPgt hQle hQgt hdc
    exact row_smooth_weight (fun p hp=>(hprime e he p hp).1) (hprod e he) hK hP hQ hPle hQle hQgt hdc
  · intro P Q d hP hQ hQP hPB hyQ hd hdu
    apply poly_low_scalar_gate hn hP hQ hQP (show 4*P≤m by omega) hD hK (middle_density_T_bound hyQ hR)
    have H := hmargin d hd
    unfold X at H
    linarith

noncomputable def middleUnionWeight (n B P Q d:ℕ) (K:ℝ) : ℝ :=
  if d=1 then middleTripleWeight n B P Q K else unionPairWeight n B P Q d K

theorem middle_pair_select {ι:Type*} [DecidableEq ι] (C:Finset ι) (s t:ι→Finset ℕ)
    {n B m u D l y R:ℕ} {K:ℝ}
    (hB0:0<B) (hB:B≤n) (hm:0<m) (hy:2≤y) (hD:0<D)
    (hprimeS:∀ e∈C,∀ p∈s e,p.Prime ∧ p≤B)
    (hprimeT:∀ e∈C,∀ p∈t e,p.Prime ∧ p≤B)
    (hprodS:∀ e∈C,B*(∏ p∈s e,p)≤n)
    (hprodT:∀ e∈C,B*(∏ p∈t e,p)≤n)
    (hcard:∀ e∈C,(s e∪t e).card≤u)
    (hsize:m*(Nat.log 2 n+2)^2*(u+1)≤C.card) (hcap:4*u≤y/2)
    (hK:0<K) (hKy:K≤y)
    (hsmall:∑ p∈roughPool n y,K/(p:ℝ)≤((y/2:ℕ):ℝ)/4)
    (hmP:4*B≤m) (hpaths:4*(B+1)<(D/2)^l)
    (hDirect:D*(B+1)+R+(4*l+2)<m)
    (hpay:8*(4*l+2)*y≤R) (hyM:4*l+2≤y) (hR:R+(4*l+2)≤2*D*y)
    (hmarg3:log 4096+log (D:ℝ)<log (m:ℝ)+log K-(3*X n-log (B:ℝ))/4)
    (hmargin:∀ d:ℕ,2≤d→log 4096+log (D:ℝ)<
      log (m:ℝ)-2*(X n-log (B:ℝ))+2*(X n-log (B:ℝ))/((d:ℝ)+2)+(d:ℝ)*(log K-log 2)) :
    ∃ E⊆C,E.card≤2*R+2 ∧ (y.primesLE∪E.biUnion (fun e=>s e∪t e)).card<E.card := by
  let S:=fun e=>s e∪t e
  have hprime : ∀ e∈C,∀ p∈S e,p.Prime ∧ p≤B := by
    intro e he p hp
    exact (mem_union.mp hp).elim (hprimeS e he p) (hprimeT e he p)
  apply middle_select_rows C S (roughPool n y) (fun p=>K/(p:ℝ))
    (fun P Q d=>middleUnionWeight n B P Q d K) hB hm hy hprime hcard
  · intro e he p hp
    have H := mem_filter.mp (rowRest_subset hp)
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨(hprime e he p H.1).2.trans hB,(hprime e he p H.1).1⟩,H.2⟩
  · intro p hp
    have hpY: y<p := (mem_filter.mp hp).2
    have hpos : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
    exact ⟨div_nonneg hK.le hpos.le,(div_le_one hpos).mpr (hKy.trans (by exact_mod_cast hpY.le))⟩
  · exact hsize
  · exact hcap
  · exact hsmall
  · exact hmP
  · exact hpaths
  · exact hDirect
  · exact hpay
  · exact hyM
  · intro P Q d hP hQ hd
    unfold middleUnionWeight
    split
    · unfold middleTripleWeight
      positivity
    · unfold unionPairWeight
      positivity
  · intro P Q d hP hQ hd e he hPle hPgt hQle hQgt hdc
    unfold middleUnionWeight
    split
    · rename_i H
      exact row_union_triple_weight (hprimeS e he) (hprimeT e he) hB0 (hprodS e he) (hprodT e he)
        hK hP hQ hPle hQle (hdc.trans H)
    · exact row_union_weight (fun p hp=>(hprimeS e he p hp).1) (fun p hp=>(hprimeT e he p hp).1)
        hB0 (hprodS e he) (hprodT e he) hK hP hQ hPle hQle hQgt hdc
  · intro P Q d hP hQ hQP hPB hyQ hd hdu
    unfold middleUnionWeight
    split
    · exact middle_triple_density_gate (show 4*P≤m by omega) hP hQ hQP hD hK (middle_density_T_bound hyQ hR) hmarg3
    · rename_i H
      apply wide_union_density_gate hP hQ hQP (show 4*P≤m by omega) hD hK (middle_density_T_bound hyQ hR)
      have J := hmargin d (by omega)
      exact J

#print axioms middle_smooth_select
#print axioms middle_pair_select
end Erdos983Intermediate.Growth

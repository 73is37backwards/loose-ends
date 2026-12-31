module
public import problems.erdos_sarkozy_divisor_constant.lean.RoughBonferroni
public import problems.erdos_sarkozy_divisor_constant.lean.TiltedMass
public import problems.erdos_sarkozy_divisor_constant.lean.WeightUpper
@[expose] public section
namespace ErdosSarkozySharp
open Finset Real
open scoped BigOperators Classical

noncomputable def roughSet (N y:ℕ) : Finset ℕ :=
  (Icc 1 N).filter (fun n=>∀ p∈y.primesLE,¬p∣n)
noncomputable def roughSquarefreeSet (N y:ℕ) : Finset ℕ := (roughSet N y).filter Squarefree
noncomputable def roughProduct (y:ℕ) : ℝ := ∏p∈y.primesLE,(1-1/(p:ℝ))

theorem rough_floor_lower (N y:ℕ) {k:ℕ} (hk:Odd k) :
  truncInclusion y.primesLE k (fun S=>(N/primeProduct S:ℕ)) ≤ (roughSet N y).card := by
  let P:=y.primesLE
  let U:=fun n=>P.filter (·∣n)
  have H:=trunc_weighted_lower P (Icc 1 N) U (fun _=>1) hk (fun n _=>filter_subset _ _) (fun _ _=>zero_le_one)
  have hleft : (Icc 1 N).filter (fun n=>U n=∅)=roughSet N y := by
    ext n; simp [roughSet,U,P,Finset.filter_eq_empty_iff]
  rw [hleft] at H
  have hEq:truncInclusion P k (fun S=>∑n∈Icc 1 N,if S⊆U n then (1:ℝ) else 0)=
      truncInclusion P k (fun S=>(N/primeProduct S:ℕ)) := by
    apply trunc_congr
    intro S hS
    rw [←sum_filter]
    have he : (Icc 1 N).filter (fun n=>S⊆U n)=(Ioc 0 N).filter (fun n=>primeProduct S∣n) := by
      ext n; simp only [mem_filter,mem_Icc,mem_Ioc]
      have eq : 1≤n↔0<n:=by omega
      rw [eq]
      constructor
      · rintro ⟨⟨hn1,hn2⟩,h⟩
        refine ⟨⟨hn1,hn2⟩,?_⟩
        have hp:∀p∈S,Nat.Prime p:=fun p hp=>(Nat.mem_primesLE.mp (hS hp)).2
        have hs:=primeProduct_factors hp
        have hd : (primeProduct S).primeFactors⊆n.primeFactors := by
          rw [hs]; intro p hpS
          exact Nat.mem_primeFactors.mpr ⟨hp p hpS,(mem_filter.mp (h hpS)).2,by omega⟩
        exact (Nat.prod_primeFactors_of_squarefree (primeProduct_squarefree hp)) ▸
          ((Nat.prod_primeFactors_dvd_iff (by omega : n≠0)).mpr hd)
      · rintro ⟨⟨hn1,hn2⟩,h⟩
        refine ⟨⟨hn1,hn2⟩,?_⟩
        intro p hp
        exact mem_filter.mpr ⟨hS hp,(dvd_prod_of_mem _ hp).trans h⟩
    rw [he,sum_const,nsmul_eq_mul,mul_one,Nat.Ioc_filter_dvd_card_eq_div]
  rw [hEq] at H
  simpa [P] using H

theorem floor_div_error (N d:ℕ) (hd:0<d) : |(N:ℝ)/(d:ℝ)-(N/d:ℕ)|≤1 := by
  have hdR : 0<(d:ℝ):=by exact_mod_cast hd
  have h1 : (N/d:ℕ)≤(N:ℝ)/(d:ℝ) := Nat.cast_div_le
  have h2 : (N:ℝ)/(d:ℝ)≤(N/d:ℕ)+1 := by
    apply (div_le_iff₀ hdR).mpr
    have H:=Nat.mod_add_div N d
    have J:=Nat.mod_lt N hd
    have HH : N≤(N/d+1)*d:=by rw [Nat.add_mul,one_mul,Nat.mul_comm (N/d) d]; omega
    exact_mod_cast HH
  rw [abs_of_nonneg (sub_nonneg.mpr h1)]
  linarith

theorem trunc_floor_error (N y:ℕ) (k:ℕ) :
    (N:ℝ)*truncInclusion y.primesLE k (fun S=>∏p∈S,1/(p:ℝ)) ≤
      truncInclusion y.primesLE k (fun S=>(N/primeProduct S:ℕ))+
        ∑j∈range (k+1),((y.primesLE.powersetCard j).card:ℝ) := by
  unfold truncInclusion
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro j hj
  let T:=y.primesLE.powersetCard j
  change (N:ℝ)*((-1:ℝ)^j*∑S∈T,∏p∈S,1/(p:ℝ)) ≤ (-1:ℝ)^j*(∑S∈T,(N/primeProduct S:ℕ):ℝ)+(T.card:ℝ)
  calc
    _ = ∑S∈T,(-1:ℝ)^j*((N:ℝ)*(∏p∈S,1/(p:ℝ))) := by
      rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro S hS
      ring
    _ ≤ ∑S∈T,((-1:ℝ)^j*(N/primeProduct S:ℕ)+1) := by
      apply sum_le_sum
      intro S hS
      have hP:∀p∈S,Nat.Prime p:=fun p hp=>(Nat.mem_primesLE.mp ((mem_powersetCard.mp hS).1 hp)).2
      have hp:=primeProduct_pos hP
      have heq : ∏p∈S,1/(p:ℝ)=1/(primeProduct S:ℝ) := by simp [primeProduct]
      rw [heq]
      have he:=floor_div_error N (primeProduct S) hp
      have hb : |(-1:ℝ)^j|=1:=by simp [abs_pow]
      have H : |(-1:ℝ)^j*((N:ℝ)/(primeProduct S:ℝ)-(N/primeProduct S:ℕ))|≤1 := by rw [abs_mul,hb,one_mul]; exact he
      have HH := le_abs_self ((-1:ℝ)^j*((N:ℝ)/(primeProduct S:ℝ)-(N/primeProduct S:ℕ)))
      have J:=HH.trans H
      rw [mul_sub] at J
      rw [mul_one_div]
      linarith
    _ = _ := by simp [sum_add_distrib,mul_sum]

theorem rough_trunc_card_budget (y k:ℕ) (hy:1≤y) :
    (∑j∈range (k+1),((y.primesLE.powersetCard j).card:ℝ)) ≤ (y+1:ℝ)^(k+1) := by
  have hP:y.primesLE.card≤y:=by
    calc
      _≤(Icc 1 y).card:=card_le_card (fun p hp=>mem_Icc.mpr ⟨(Nat.mem_primesLE.mp hp).2.pos,(Nat.mem_primesLE.mp hp).1⟩)
      _=y:=by simp
  have hc : ∀j∈range (k+1),((y.primesLE.powersetCard j).card:ℝ)≤(y:ℝ)^j := by
    intro j hj
    rw [card_powersetCard]
    exact_mod_cast (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hP j)
  have H : ∀i:ℕ, (∑j∈range (i+1),(y:ℝ)^j)≤(y+1:ℝ)^(i+1) := by
    intro i
    induction i with
    | zero=>simp
    | succ i ih=>
      rw [sum_range_succ,show (↑y+1:ℝ)^(i+1+1)=(↑y+1:ℝ)^(i+1)*(↑y+1) by rw [pow_succ]]
      have hyR:(1:ℝ)≤y:=by exact_mod_cast hy
      have H:=pow_le_pow_left₀ (by positivity : 0<(y:ℝ)).le (by linarith : (y:ℝ)≤y+1) (i+1)
      have J:=mul_le_mul_of_nonneg_right (by linarith : (2:ℝ)≤y+1) (pow_nonneg (by positivity : 0≤(y:ℝ)+1) (i+1))
      nlinarith
  exact (sum_le_sum hc).trans (H k)

theorem subset_weight_tail {I:Type*} [DecidableEq I] (P:Finset I) (w:I→ℝ) (hw:∀p∈P,0≤w p) (j:ℕ) :
    (∑S∈P.powersetCard j,∏p∈S,w p) ≤ exp (4*∑p∈P,w p)/4^j := by
  apply (le_div_iff₀ (by positivity : 0<(4:ℝ)^j)).mpr
  rw [mul_comm, mul_sum]
  calc
    _ = ∑S∈P.powersetCard j,∏p∈S,4*w p := by
      apply sum_congr rfl
      intro S hS
      rw [prod_mul_distrib,prod_const,(mem_powersetCard.mp hS).2]
    _ ≤ ∑S∈P.powerset,∏p∈S,4*w p := sum_le_sum_of_subset_of_nonneg
      (fun S hS=>mem_powerset.mpr (mem_powersetCard.mp hS).1)
      (fun S hS _=>prod_nonneg (fun p hp=>mul_nonneg (by norm_num) (hw p (mem_powerset.mp hS hp))))
    _ = (∏ p ∈ P, (1+4*w p)) := (prod_one_add P).symm
    _ ≤ (∏ p ∈ P, exp (4*w p)) := prod_le_prod₀ (fun p hp=>by linarith [hw p hp]) (fun p hp=>by linarith [add_one_le_exp (4*w p)])
    _ = _ := by rw [←exp_sum,←mul_sum]

theorem rough_count_lower (N y:ℕ) (hy:1≤y) {k:ℕ} (hk:Odd k) :
    (N:ℝ)*(roughProduct y-exp (4*primeHarmonic y)/4^(k+1))-(y+1:ℝ)^(k+1) ≤ (roughSet N y).card := by
  have hw:∀p∈y.primesLE,0≤1/(p:ℝ) ∧ 1/(p:ℝ)≤1:=by
    intro p hp
    have H:(1:ℝ)≤p:=by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos
    exact ⟨by positivity,(div_le_one (by positivity)).mpr H⟩
  have H:=rough_product_truncated y.primesLE (fun p=>1/(p:ℝ)) hk hw
  have T:=subset_weight_tail y.primesLE (fun p=>1/(p:ℝ)) (fun p h=>(hw p h).1) (k+1)
  change _≤exp (4*primeHarmonic y)/4^(k+1) at T
  have F:=rough_floor_lower N y hk
  have E:=trunc_floor_error N y k
  have B:=rough_trunc_card_budget y k hy
  have h:=mul_le_mul_of_nonneg_left (show roughProduct y-exp (4*primeHarmonic y)/4^(k+1)≤truncInclusion y.primesLE k (fun S=>∏p∈S,1/(p:ℝ)) by unfold roughProduct; linarith) (Nat.cast_nonneg (α:=ℝ) N)
  linarith

#print axioms rough_count_lower
end ErdosSarkozySharp

module
public import problems.erdos_0983.lean.growth.SecondPrime
public import problems.erdos_0983.lean.growth.GrowthScalar
@[expose] public section

namespace Erdos983Intermediate.Growth
open Finset Real
open scoped BigOperators

noncomputable def singleWeight (n P Q:ℕ) (K:ℝ) : ℝ :=
  exp (-(1-log K/log (2*(Q:ℝ)))*(log (n:ℝ)-log (P:ℝ)-log (Q:ℝ)))

/-- The two largest distinct prime factors are not among the sampled
cofactor support, so their two lower bounds can both be divided out. -/
theorem two_support_product_bound {n a y P Q : ℕ}
    (ha : a∈Icc 1 n) (hy : 2≤y) (hq : y<secondPrime a)
    (hP : P≤a.maxPrimeFac) (hQ : Q≤secondPrime a) :
    P*Q*(∏ p∈twoSupport y a,p)≤n := by
  let p := a.maxPrimeFac
  let q := secondPrime a
  let F := twoSupport y a
  have ha0 := (mem_Icc.mp ha).1
  have hqmem := mem_erase.mp (secondPrime_mem (show 0<secondPrime a by omega))
  have hpq : q≠p := hqmem.1
  have hp' : Nat.Prime p := Nat.prime_maxPrimeFac_of_one_lt
    (by have H := secondPrime_le_max ha0; have J := Nat.maxPrimeFac_le (n:=a); omega)
  have hpMem : p∈a.primeFactors := Nat.mem_primeFactors.mpr ⟨hp',Nat.maxPrimeFac_dvd,by omega⟩
  have hF : F⊆a.primeFactors := (erase_subset _ _).trans (filter_subset _ _)
  have hqF : q∉F := notMem_erase _ _
  have hpF : p∉F := fun h => (mem_filter.mp (mem_erase.mp h).2).2.2 rfl
  have hpF' : p∉insert q F := by
    intro h
    rcases mem_insert.mp h with h|h
    · exact hpq h.symm
    · exact hpF h
  have hset : insert p (insert q F)⊆a.primeFactors :=
    insert_subset_iff.mpr ⟨hpMem,insert_subset_iff.mpr ⟨hqmem.2,hF⟩⟩
  have hprod : p*q*(∏ v∈F,v)≤a := by
    rw [mul_assoc, ←prod_insert (f:=fun v:ℕ=>v) hqF, ←prod_insert (f:=fun v:ℕ=>v) hpF']
    refine (prod_le_prod_of_subset_of_one_le hset ?_).trans (Nat.le_of_dvd ha0 (Nat.prod_primeFactors_dvd a))
    intro v hv _
    exact (Nat.prime_of_mem_primeFactors hv).one_lt.le
  calc
    _≤p*q*(∏ v∈F,v) := Nat.mul_le_mul_right _ (Nat.mul_le_mul hP hQ)
    _≤a := hprod
    _≤n := (mem_Icc.mp ha).2

theorem two_support_log_bound {n a y P Q : ℕ}
    (ha : a∈Icc 1 n) (hy : 2≤y) (hq : y<secondPrime a)
    (hP0:0<P) (hQ0:0<Q) (hP : P≤a.maxPrimeFac) (hQ : Q≤secondPrime a) :
    ∑ p∈twoSupport y a,log (p:ℝ)≤log (n:ℝ)-log (P:ℝ)-log (Q:ℝ) := by
  have hprod := two_support_product_bound ha hy hq hP hQ
  have hP' : (0:ℝ)<P := by exact_mod_cast hP0
  have hQ' : (0:ℝ)<Q := by exact_mod_cast hQ0
  have hF : twoSupport y a⊆a.primeFactors := (erase_subset _ _).trans (filter_subset _ _)
  have hR : (P:ℝ)*(Q:ℝ)*(∏ p∈twoSupport y a,(p:ℝ))≤n := by
    have H : ((P*Q*(∏ p∈twoSupport y a,p):ℕ):ℝ)≤(n:ℝ) := by exact_mod_cast hprod
    push_cast at H
    exact H
  have hprodPos : 0<∏ p∈twoSupport y a,(p:ℝ) := Finset.prod_pos
    (fun p hp=>by exact_mod_cast (Nat.prime_of_mem_primeFactors (hF hp)).pos)
  have H := Real.log_le_log (show 0<(P:ℝ)*(Q:ℝ)*(∏ p∈twoSupport y a,(p:ℝ)) by positivity) hR
  rw [Real.log_mul (by positivity) hprodPos.ne',Real.log_mul hP'.ne' hQ'.ne',
    Real.log_prod (fun p hp=>by exact_mod_cast (Nat.prime_of_mem_primeFactors (hF hp)).ne_zero)] at H
  linarith

theorem two_weight_lower {n a y P Q : ℕ} {K : ℝ}
    (ha : a∈Icc 1 n) (hy:2≤y) (hK:1≤K) (hKy:K≤y)
    (hP0:0<P) (hQ0:0<Q) (hrough:y<secondPrime a)
    (hP:P≤a.maxPrimeFac) (hQ:Q≤secondPrime a) (hq:secondPrime a<2*Q) :
    singleWeight n P Q K≤∏ p∈twoSupport y a,K/(p:ℝ) := by
  have h2Q : (1:ℝ)<2*(Q:ℝ) := by exact_mod_cast (show 1<2*Q by omega)
  have hK2Q : K≤2*(Q:ℝ) := hKy.trans (by exact_mod_cast (show y≤2*Q by omega))
  have hlogK : log K≤log (2*(Q:ℝ)) := Real.log_le_log (by linarith) hK2Q
  apply weighted_product_lower (twoSupport y a) hK (Real.log_pos h2Q) hlogK _
    (two_support_log_bound ha hy hrough hP0 hQ0 hP hQ)
  intro p hp
  obtain ⟨hneq,hp'⟩ := mem_erase.mp hp
  obtain ⟨hpf,hy',hne⟩ := mem_filter.mp hp'
  have hpr := Nat.prime_of_mem_primeFactors hpf
  exact ⟨hpr.pos,Real.log_le_log (by exact_mod_cast hpr.pos)
    (by exact_mod_cast (factor_le_secondPrime hpf hne).trans hq.le)⟩

#print axioms two_support_product_bound
#print axioms two_weight_lower
end Erdos983Intermediate.Growth

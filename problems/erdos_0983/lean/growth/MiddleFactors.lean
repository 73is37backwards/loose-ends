module
public import problems.erdos_0983.lean.growth.SecondPrime
public import problems.erdos_0983.lean.growth.TwoWeight
@[expose] public section
namespace Erdos983Intermediate.Growth
open Finset
open scoped BigOperators

def middleSmall (B a:ℕ) : Finset ℕ := a.primeFactors.filter (fun p=>p≤B)
def middleEnd (B a:ℕ) : ℕ := if B<secondPrime a then secondPrime a else a.maxPrimeFac
def middleVertices (n B:ℕ) : Finset ℕ := n.primesLE.filter (fun p=>B<p)

theorem middle_small_mem {B a p:ℕ} (h:p∈middleSmall B a) :
    p.Prime ∧ p≤B := ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp h).1,(mem_filter.mp h).2⟩

theorem middle_max_mem {n B a:ℕ} (ha:a∈Icc 1 n) (hB:0<B) (h:B<a.maxPrimeFac) :
    a.maxPrimeFac∈middleVertices n B := by
  refine mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.maxPrimeFac_le.trans (mem_Icc.mp ha).2,?_⟩,h⟩
  exact Nat.prime_maxPrimeFac_of_one_lt ((show 1<a.maxPrimeFac by omega).trans_le Nat.maxPrimeFac_le)

theorem middle_end_mem {n B a:ℕ} (ha:a∈Icc 1 n) (hB:0<B) (h:B<a.maxPrimeFac) :
    middleEnd B a∈middleVertices n B := by
  unfold middleEnd
  split
  · have H := secondPrime_mem (show 0<secondPrime a by omega)
    exact mem_filter.mpr ⟨primeFactors_subset ha (mem_erase.mp H).2,by omega⟩
  · exact middle_max_mem ha hB h

theorem middle_max_factor {a B:ℕ} (hB:0<B) (h:B<a.maxPrimeFac) (ha:0<a) :
    a.maxPrimeFac∈a.primeFactors := by
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_maxPrimeFac_of_one_lt ((show 1<a.maxPrimeFac by omega).trans_le Nat.maxPrimeFac_le),Nat.maxPrimeFac_dvd,ha.ne'⟩

theorem middle_support {n B a:ℕ} (ha:a∈Icc 1 n) (hB:0<B) (h:B<a.maxPrimeFac)
    (hpow:n<B^3) :
    a.primeFactors⊆middleSmall B a∪{a.maxPrimeFac,middleEnd B a} := by
  classical
  intro p hp
  by_cases hpB:p≤B
  · exact mem_union_left _ (mem_filter.mpr ⟨hp,hpB⟩)
  by_cases hpM:p=a.maxPrimeFac
  · exact mem_union_right _ (mem_insert.mpr (Or.inl hpM))
  have hpQ : p≤secondPrime a := factor_le_secondPrime hp hpM
  have hQ : B<secondPrime a := by omega
  by_cases hep:p=secondPrime a
  · exact mem_union_right _ (mem_insert.mpr (Or.inr (mem_singleton.mpr (by simp [middleEnd,hQ,hep]))))
  have hM := middle_max_factor hB h (mem_Icc.mp ha).1
  have hQm := mem_erase.mp (secondPrime_mem (show 0<secondPrime a by omega))
  let T : Finset ℕ := {p,a.maxPrimeFac,secondPrime a}
  have hT : T⊆a.primeFactors := by
    dsimp [T]
    exact insert_subset_iff.mpr ⟨hp,insert_subset_iff.mpr ⟨hM,singleton_subset_iff.mpr hQm.2⟩⟩
  have hTprod : ∏ q∈T,q≤a := by
    exact (prod_le_prod_of_subset_of_one_le hT (fun q hq _=>(Nat.prime_of_mem_primeFactors hq).one_lt.le)).trans
      (Nat.le_of_dvd (mem_Icc.mp ha).1 (Nat.prod_primeFactors_dvd a))
  have hne : p∉({a.maxPrimeFac,secondPrime a}:Finset ℕ) := by simp [hpM,hep]
  change ∏ q∈insert p {a.maxPrimeFac,secondPrime a},q≤a at hTprod
  rw [prod_insert hne,prod_insert (by simpa using hQm.1.symm : a.maxPrimeFac∉({secondPrime a}:Finset ℕ)),prod_singleton] at hTprod
  have H := Nat.mul_le_mul (Nat.mul_le_mul (show B≤p by omega) h.le) hQ.le
  have H' : B^3≤n := by
    rw [pow_succ,pow_two]
    exact H.trans (by nlinarith only [hTprod,(mem_Icc.mp ha).2])
  omega

theorem middle_ordinary_small {n B a q:ℕ} (ha:a∈Icc 1 n) (hB:0<B)
    (hQ:B<secondPrime a) (hq:q∈middleSmall B a) :
    q≤n/B^2 := by
  have hM : B<a.maxPrimeFac := hQ.trans_le (secondPrime_le_max (mem_Icc.mp ha).1)
  have hMmem := middle_max_factor hB hM (mem_Icc.mp ha).1
  have hQmem := mem_erase.mp (secondPrime_mem (show 0<secondPrime a by omega))
  have hq' := mem_filter.mp hq
  have hqM : q≠a.maxPrimeFac := by omega
  have hqQ : q≠secondPrime a := by omega
  let T:Finset ℕ := {q,a.maxPrimeFac,secondPrime a}
  have hT:T⊆a.primeFactors := by
    dsimp [T]
    exact insert_subset_iff.mpr ⟨hq'.1,insert_subset_iff.mpr ⟨hMmem,singleton_subset_iff.mpr hQmem.2⟩⟩
  have H : ∏ p∈T,p≤n := (prod_le_prod_of_subset_of_one_le hT (fun p hp _=>(Nat.prime_of_mem_primeFactors hp).one_lt.le)).trans
    ((Nat.le_of_dvd (mem_Icc.mp ha).1 (Nat.prod_primeFactors_dvd a)).trans (mem_Icc.mp ha).2)
  change ∏ p∈insert q {a.maxPrimeFac,secondPrime a},p≤n at H
  rw [prod_insert (by simp [hqM,hqQ]),prod_insert (by simpa using hQmem.1.symm : a.maxPrimeFac∉({secondPrime a}:Finset ℕ)),prod_singleton] at H
  apply (Nat.le_div_iff_mul_le (by positivity : 0<B^2)).mpr
  rw [pow_two]
  exact (Nat.mul_le_mul_left q (Nat.mul_le_mul hM.le hQ.le)).trans H

theorem middle_small_product {n B a:ℕ} (ha:a∈Icc 1 n) (hB:0<B)
    (hM:B<a.maxPrimeFac) :
    B*(∏ p∈middleSmall B a,p)≤n := by
  have hMmem:=middle_max_factor hB hM (mem_Icc.mp ha).1
  have hne : a.maxPrimeFac∉middleSmall B a := fun h=>not_le_of_gt hM (mem_filter.mp h).2
  have hT : insert a.maxPrimeFac (middleSmall B a)⊆a.primeFactors :=
    insert_subset_iff.mpr ⟨hMmem,filter_subset _ _⟩
  have H := (prod_le_prod_of_subset_of_one_le hT (fun p hp _=>(Nat.prime_of_mem_primeFactors hp).one_lt.le)).trans
    ((Nat.le_of_dvd (mem_Icc.mp ha).1 (Nat.prod_primeFactors_dvd a)).trans (mem_Icc.mp ha).2)
  rw [prod_insert hne] at H
  exact (Nat.mul_le_mul_right _ hM.le).trans H

theorem middle_ordinary_has_small_endpoint {n B a:ℕ} (ha:a∈Icc 1 n) (hB:0<B)
    (hQ:B<secondPrime a) : secondPrime a≤n.sqrt := by
  have hM : B<a.maxPrimeFac := hQ.trans_le (secondPrime_le_max (mem_Icc.mp ha).1)
  -- More directly, the product of the two distinct largest factors divides a.
  have hMmem:=middle_max_factor hB hM (mem_Icc.mp ha).1
  have hQmem := mem_erase.mp (secondPrime_mem (show 0<secondPrime a by omega))
  have hdiv := (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hMmem)
    (Nat.prime_of_mem_primeFactors hQmem.2)).mpr hQmem.1.symm
  have H := Nat.le_of_dvd (mem_Icc.mp ha).1
    (hdiv.mul_dvd_of_dvd_of_dvd (Nat.dvd_of_mem_primeFactors hMmem) (Nat.dvd_of_mem_primeFactors hQmem.2))
  apply Nat.le_sqrt.mpr
  exact (Nat.mul_le_mul_right _ (secondPrime_le_max (mem_Icc.mp ha).1)).trans
    (H.trans (mem_Icc.mp ha).2)

#print axioms middle_support
#print axioms middle_ordinary_small
#print axioms middle_small_product
#print axioms middle_ordinary_has_small_endpoint
end Erdos983Intermediate.Growth

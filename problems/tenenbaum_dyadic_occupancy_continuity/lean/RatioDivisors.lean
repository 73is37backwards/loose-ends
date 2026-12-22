module


public import problems.tenenbaum_dyadic_occupancy_continuity.lean.RatioSigns
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.RingTheory.Coprime.Lemmas

@[expose] public section
open scoped BigOperators
namespace Occupancy
noncomputable section
def selectedProduct (P:Finset ℕ) (ω:PrimeBits P) : ℕ :=
  ∏ i∈selectedIndices ω,i.val
def positiveSigns (P:Finset ℕ) (ω:PrimeBits P) (σ:P→Fin 3) : Finset P :=
  (selectedIndices ω).filter (fun i=>(σ i).val=2)
def negativeSigns (P:Finset ℕ) (ω:PrimeBits P) (σ:P→Fin 3) : Finset P :=
  (selectedIndices ω).filter (fun i=>(σ i).val=0)
def positiveDivisor (P:Finset ℕ) (ω:PrimeBits P) (σ:P→Fin 3) : ℕ :=
  ∏ i∈positiveSigns P ω σ,i.val
def negativeDivisor (P:Finset ℕ) (ω:PrimeBits P) (σ:P→Fin 3) : ℕ :=
  ∏ i∈negativeSigns P ω σ,i.val
theorem selectedProduct_pos (P:Finset ℕ) (ω:PrimeBits P) (hp:∀i:P,0 < i.val) :
    0 < selectedProduct P ω := Finset.prod_pos (fun i _=>hp i)
theorem signed_divisor_pos (P:Finset ℕ) (ω:PrimeBits P) (σ:P→Fin 3) (hp:∀i:P,0 < i.val) :
    0 < positiveDivisor P ω σ ∧ 0 < negativeDivisor P ω σ :=
  ⟨Finset.prod_pos (fun i _=>hp i),Finset.prod_pos (fun i _=>hp i)⟩
theorem signed_divisors_product_dvd (P:Finset ℕ) (ω:PrimeBits P) (σ:P→Fin 3) :
    positiveDivisor P ω σ * negativeDivisor P ω σ ∣ selectedProduct P ω := by
  have hd : Disjoint (positiveSigns P ω σ) (negativeSigns P ω σ) := by
    rw [Finset.disjoint_left]
    intro i hi hj
    have H := (Finset.mem_filter.mp hi).2
    have H' := (Finset.mem_filter.mp hj).2
    omega
  unfold positiveDivisor negativeDivisor selectedProduct
  rw [← Finset.prod_union hd]
  apply Finset.prod_dvd_prod_of_subset
  exact Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
theorem selectedProduct_log (P:Finset ℕ) (ω:PrimeBits P) (hp:∀i:P,0 < i.val) :
    Real.log (selectedProduct P ω) = selectedLogMass P ω := by
  unfold selectedProduct selectedLogMass
  push_cast
  rw [Real.log_prod (fun i _=>by exact_mod_cast (hp i).ne')]
  simp [selectedIndices,Finset.sum_filter]
theorem triSign_indicator (j:Fin 3) (u:ℝ) :
    triSign j*u = (if j.val=2 then u else 0)-(if j.val=0 then u else 0) := by
  fin_cases j <;> norm_num [triSign]
theorem signedShift_log_divisors (P:Finset ℕ) (ω:PrimeBits P) (σ:P→Fin 3)
    (hp:∀i:P,0 < i.val) :
    signedShift P ω σ=Real.log (positiveDivisor P ω σ)-Real.log (negativeDivisor P ω σ) := by
  unfold positiveDivisor negativeDivisor signedShift
  push_cast
  rw [Real.log_prod (fun i _=>by exact_mod_cast (hp i).ne'),
    Real.log_prod (fun i _=>by exact_mod_cast (hp i).ne')]
  unfold positiveSigns negativeSigns selectedIndices
  simp only [Finset.sum_filter,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h:chosen ω i <;> simp [h,triSign_indicator]
theorem signedShift_divisor_pair (P:Finset ℕ) (ω:PrimeBits P) (x:ℝ)
    (hp:∀i:P,0 < i.val) (hx:x∈ratioCenters P ω) :
    ∃ d d':ℕ, 0<d ∧ 0<d' ∧ d*d'∣selectedProduct P ω ∧ x=Real.log d'-Real.log d := by
  obtain ⟨σ,_,rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨hp',hn'⟩ := signed_divisor_pos P ω σ hp
  exact ⟨negativeDivisor P ω σ,positiveDivisor P ω σ,hn',hp',
    by simpa [mul_comm] using signed_divisors_product_dvd P ω σ,
    signedShift_log_divisors P ω σ hp⟩

theorem selectedProduct_squarefree (P:Finset ℕ) (ω:PrimeBits P)
    (hp:∀ i:P,Nat.Prime i.val) : Squarefree (selectedProduct P ω) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro i _ j _ hne
    change IsRelPrime i.val j.val
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hp i) (hp j)).mpr (fun h=>hne (Subtype.ext h))
  · intro i _
    exact (hp i).squarefree
theorem selectedProduct_dvd (P:Finset ℕ) (ω:PrimeBits P) (n:ℕ)
    (hp:∀ i:P,Nat.Prime i.val) (hn:∀i∈selectedIndices ω,i.val∣n) :
    selectedProduct P ω∣n := by
  apply Finset.prod_dvd_of_isRelPrime
  · intro i _ j _ hne
    change IsRelPrime i.val j.val
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hp i) (hp j)).mpr (fun h=>hne (Subtype.ext h))
  · exact hn
theorem signedShift_squarefree_pair (P:Finset ℕ) (ω:PrimeBits P) (x:ℝ)
    (hp:∀i:P,Nat.Prime i.val) (hx:x∈ratioCenters P ω) :
    ∃ d d':ℕ, 0<d ∧ 0<d' ∧ Squarefree (d*d') ∧ d*d'∣selectedProduct P ω ∧
      x=Real.log d'-Real.log d := by
  obtain ⟨d,d',hd,hd',hdiv,heq⟩ := signedShift_divisor_pair P ω x (fun i=>(hp i).pos) hx
  exact ⟨d,d',hd,hd',(selectedProduct_squarefree P ω hp).squarefree_of_dvd hdiv,hdiv,heq⟩

end
end Occupancy


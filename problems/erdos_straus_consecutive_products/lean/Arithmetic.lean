module
public import problems.erdos_straus_consecutive_products.lean.Defs
@[expose] public section

namespace ErdosStrausProducts

open Finset
open scoped BigOperators Nat

lemma prod_erase_range {M : Type*} [CommMonoid M] (f : ℕ → M) {j k : ℕ}
    (hj : j < k) :
    ∏ i ∈ (range k).erase j, f i =
      (∏ i ∈ range j, f i) * ∏ i ∈ range (k-j-1), f (j+1+i) := by
  let e : ℕ ↪ ℕ := ⟨fun i => j+1+i, by intro x y h; change j+1+x=j+1+y at h; omega⟩
  have he : (range k).erase j = range j ∪ (range (k-j-1)).map e := by
    ext x
    simp only [mem_erase, mem_range, mem_union, mem_map]
    change x ≠ j ∧ x < k ↔ x < j ∨ ∃ a, a < k-j-1 ∧ j+1+a = x
    constructor
    · intro hx
      by_cases h : x < j
      · exact Or.inl h
      · exact Or.inr ⟨x-j-1, by omega, by omega⟩
    · rintro (h|⟨a,ha,he⟩) <;> omega
  have hd : Disjoint (range j) ((range (k-j-1)).map e) := by
    rw [disjoint_left]
    intro x hx hy
    simp only [mem_range] at hx
    obtain ⟨a, _, ha⟩ := mem_map.mp hy
    change j+1+a=x at ha
    omega
  rw [he, prod_union hd, prod_map]
  rfl

lemma prod_distance {j k : ℕ} (hj : j < k) :
    ∏ i ∈ (range k).erase j, (i-j + (j-i)) = j ! * (k-j-1)! := by
  rw [prod_erase_range _ hj]
  congr 1
  · rw [Nat.factorial_eq_prod_range_add_one]
    rw [← prod_range_reflect (fun i : ℕ => i+1) j]
    apply prod_congr rfl
    intro i hi
    have := mem_range.mp hi
    omega
  · rw [Nat.factorial_eq_prod_range_add_one]
    apply prod_congr rfl
    intro i _
    omega

lemma smallPart_mul_largePart (k x : ℕ) (hx : x ≠ 0) :
    smallPart k x * largePart k x = x := by
  unfold smallPart largePart
  have he : x.primeFactors.filter (k ≤ ·) =
      x.primeFactors.filter (fun p => ¬ p < k) := by
    ext p
    simp [not_lt]
  rw [he, prod_filter_mul_prod_filter_not]
  exact (Nat.prod_primeFactors_pow_factorization hx).symm

lemma smallPart_pos (k x : ℕ) : 0 < smallPart k x := by
  unfold smallPart
  apply prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _

lemma largePart_pos (k x : ℕ) : 0 < largePart k x := by
  unfold largePart
  apply prod_pos
  intro p hp
  exact pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _

lemma smallPart_dvd (k x : ℕ) (hx : x ≠ 0) : smallPart k x ∣ x :=
  ⟨largePart k x, (smallPart_mul_largePart k x hx).symm⟩

lemma largePart_dvd (k x : ℕ) (hx : x ≠ 0) : largePart k x ∣ x :=
  ⟨smallPart k x, by rw [mul_comm, smallPart_mul_largePart k x hx]⟩

lemma factorization_smallPart (k x p : ℕ) :
    (smallPart k x).factorization p = if p < k then x.factorization p else 0 := by
  classical
  unfold smallPart
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).ne_zero)]
  by_cases hp : p ∈ x.primeFactors.filter (· < k)
  · rw [sum_eq_single p]
    · have hp' := (mem_filter.mp hp).2
      rw [ite_eq_left hp', Nat.factorization_pow_self (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)]
    · intro q hq hne
      rw [Nat.factorization_pow, (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).factorization]
      simp [hne]
    · exact fun h => False.elim (h hp)
  · have hz : p < k → x.factorization p = 0 := by
      intro hlt
      by_contra hb
      exact hp (mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hb, hlt⟩)
    rw [sum_eq_zero]
    · split_ifs with h
      · exact (hz h).symm
      · rfl
    · intro q hq
      have hne : q ≠ p := fun h => hp (h ▸ hq)
      rw [Nat.factorization_pow, (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).factorization]
      simp [hne]

lemma factorization_largePart (k x p : ℕ) :
    (largePart k x).factorization p = if k ≤ p then x.factorization p else 0 := by
  classical
  unfold largePart
  rw [Nat.factorization_prod_apply (fun q hq => pow_ne_zero _
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).ne_zero)]
  by_cases hp : p ∈ x.primeFactors.filter (k ≤ ·)
  · rw [sum_eq_single p]
    · have hp' := (mem_filter.mp hp).2
      rw [ite_eq_left hp', Nat.factorization_pow_self (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1)]
    · intro q hq hne
      rw [Nat.factorization_pow, (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).factorization]
      simp [hne]
    · exact fun h => False.elim (h hp)
  · have hz : k ≤ p → x.factorization p = 0 := by
      intro hlt
      by_contra hb
      exact hp (mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hb, hlt⟩)
    rw [sum_eq_zero]
    · split_ifs with h
      · exact (hz h).symm
      · rfl
    · intro q hq
      have hne : q ≠ p := fun h => hp (h ▸ hq)
      rw [Nat.factorization_pow, (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).factorization]
      simp [hne]

lemma largePart_coprime_factorial (k x : ℕ) (hk : k > 0) :
    Nat.Coprime (largePart k x) (k-1)! := by
  apply Nat.coprime_of_dvd
  intro p hprime hp hfac
  have hple : p ≤ k-1 := hprime.dvd_factorial.mp hfac
  have hzero : (largePart k x).factorization p = 0 := by
    rw [factorization_largePart, ite_eq_right (by omega)]
  exact (hprime.factorization_pos_of_dvd (largePart_pos k x).ne' hp).ne' hzero

lemma dvd_distance {n i j d : ℕ} (hdi : d ∣ n+i+1) (hdj : d ∣ n+j+1) :
    d ∣ i-j + (j-i) := by
  by_cases hij : i ≤ j
  · have h := Nat.dvd_sub hdj hdi
    convert h using 1; omega
  · have h := Nat.dvd_sub hdi hdj
    convert h using 1; omega

end ErdosStrausProducts

module
public import problems.erdos_straus_consecutive_products.lean.Arithmetic
@[expose] public section

namespace ErdosStrausProducts

open Finset
open scoped BigOperators Nat

lemma factorization_remaining_le_factorial (n k p j : ℕ) (hp : p.Prime)
    (hj : j < k) (hm : ∀ i < k, (n+i+1).factorization p ≤ (n+j+1).factorization p)
    (T : Finset ℕ) (hT : T ⊆ (range k).erase j) :
    (∏ i ∈ T, (n+i+1)).factorization p ≤ (k-1)!.factorization p := by
  have hn : ∀ i ∈ T, n+i+1 ≠ 0 := by omega
  rw [Nat.factorization_prod_apply hn]
  have hpos : ∀ i ∈ (range k).erase j, i-j+(j-i) ≠ 0 := by
    intro i hi
    have := (mem_erase.mp hi).1
    omega
  calc
    ∑ i ∈ T, (n + i + 1).factorization p ≤
        ∑ i ∈ T, (i-j+(j-i)).factorization p := by
      apply sum_le_sum
      intro i hi
      have h := mem_erase.mp (hT hi)
      have hd : p ^ (n+i+1).factorization p ∣ n+i+1 :=
        (hp.pow_dvd_iff_le_factorization (by omega)).2 le_rfl
      have hd' : p ^ (n+i+1).factorization p ∣ n+j+1 :=
        (hp.pow_dvd_iff_le_factorization (by omega)).2 (hm i (mem_range.mp h.2))
      exact (hp.pow_dvd_iff_le_factorization (hpos i (hT hi))).1
        (dvd_distance hd hd')
    _ ≤ ∑ i ∈ (range k).erase j, (i-j+(j-i)).factorization p :=
      sum_le_sum_of_subset_of_nonneg hT (by intros; omega)
    _ = (j ! * (k-j-1)!).factorization p := by
      rw [← Nat.factorization_prod_apply hpos, prod_distance hj]
    _ ≤ (k-1)!.factorization p := by
      have hd : j ! * (k-j-1)! ∣ (k-1)! := by
        have he : k - 1 - j = k-j-1 := by omega
        rw [← he]
        exact Nat.factorial_mul_factorial_dvd_factorial (by omega)
      exact ((Nat.factorization_le_iff_dvd (by positivity) (by positivity)).2 hd) p

lemma smooth_product_of_remaining (n k : ℕ) (hk : k > 0) :
    ∃ T : Finset ℕ, T ⊆ range k ∧
      k-((range k).filter Nat.Prime).card ≤ T.card ∧
      (∏ i ∈ T, smallPart k (n+i+1)) ∣ (k-1)! := by
  classical
  have hne : (range k).Nonempty := ⟨0,mem_range.mpr hk⟩
  have hex : ∀ p : ℕ, ∃ j ∈ range k, ∀ i ∈ range k,
      (n+i+1).factorization p ≤ (n+j+1).factorization p :=
    fun p => exists_max_image _ (fun i => (n+i+1).factorization p) hne
  choose pivot hpivot hmax using hex
  let P := (range k).filter Nat.Prime
  let D := P.image pivot
  let T := range k \ D
  have hD : D ⊆ range k := by
    intro j hj
    obtain ⟨p,_,rfl⟩ := mem_image.mp hj
    exact hpivot p
  have hT : T ⊆ range k := sdiff_subset
  have hcard : k-P.card ≤ T.card := by
    have hh : D.card ≤ P.card := card_image_le
    have h := card_sdiff_of_subset hD
    change T.card = (range k).card - D.card at h
    rw [card_range] at h
    rw [h]
    exact Nat.sub_le_sub_left hh k
  refine ⟨T,hT,hcard,?_⟩
  apply (Nat.factorization_le_iff_dvd
    (prod_ne_zero_iff.mpr fun i _ => (smallPart_pos k (n+i+1)).ne')
    (Nat.factorial_ne_zero _)).1
  intro p
  change (∏ i ∈ T, smallPart k (n+i+1)).factorization p ≤ (k-1)!.factorization p
  rw [Nat.factorization_prod_apply (fun i _ => (smallPart_pos k (n+i+1)).ne')]
  simp_rw [factorization_smallPart]
  by_cases hp : p.Prime ∧ p < k
  · have hpD : pivot p ∈ D := mem_image.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr hp.2,hp.1⟩,rfl⟩
    have hsub : T ⊆ (range k).erase (pivot p) := by
      intro i hi
      obtain ⟨hir,hin⟩ := mem_sdiff.mp hi
      exact mem_erase.mpr ⟨fun h => hin (h.symm ▸ hpD),hir⟩
    simp_rw [ite_eq_left hp.2]
    rw [← Nat.factorization_prod_apply (fun i _ => by omega)]
    exact factorization_remaining_le_factorial n k p (pivot p) hp.1
      (mem_range.mp (hpivot p)) (fun i hi => hmax p i (mem_range.mpr hi)) T hsub
  · have hz : ∀ i ∈ T, (if p < k then (n+i+1).factorization p else 0) = 0 := by
      intro i hi
      by_cases hlt : p < k
      · rw [ite_eq_left hlt]
        exact Nat.factorization_eq_zero_of_not_prime _ (fun h => hp ⟨h,hlt⟩)
      · rw [ite_eq_right hlt]
    rw [sum_eq_zero hz]
    exact Nat.zero_le _

lemma smallPart_inj_of_large (n k : ℕ) (T : Finset ℕ) (hT : T ⊆ range k)
    (hlarge : ∀ i ∈ T, k ≤ smallPart k (n+i+1)) :
    Set.InjOn (fun i => smallPart k (n+i+1)) T := by
  intro i hi j hj he
  have hi' := mem_range.mp (hT hi)
  have hj' := mem_range.mp (hT hj)
  have hdi := smallPart_dvd k (n+i+1) (by omega)
  have hdj := smallPart_dvd k (n+j+1) (by omega)
  change smallPart k (n+i+1) = smallPart k (n+j+1) at he
  rw [← he] at hdj
  have hd := dvd_distance hdi hdj
  by_contra hne
  have hpos : 0 < i-j+(j-i) := by omega
  have hle := Nat.le_of_dvd hpos hd
  have hki := hlarge i hi
  omega

end ErdosStrausProducts

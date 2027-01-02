module
public import problems.erdos_straus_consecutive_products.lean.SmoothCore
public import problems.erdos_straus_consecutive_products.lean.Analytic
public import problems.erdos_straus_consecutive_products.lean.Finite
@[expose] public section

namespace ErdosStrausProducts

open Finset
open scoped BigOperators Nat

/-- At least one of k consecutive integers has its p<k part at most k-1. -/
theorem exists_small_part (hRS : RosserSchoenfeld) (n k : ℕ) (hk : 6 ≤ k) :
    ∃ j < k, smallPart k (n+j+1) < k := by
  classical
  by_contra h
  push Not at h
  obtain ⟨T,hT,hcard,hdiv⟩ := smooth_product_of_remaining n k (by omega)
  let S := T.image (fun i => smallPart k (n+i+1))
  have hLarge : ∀ i ∈ T, k ≤ smallPart k (n+i+1) :=
    fun i hi => h i (mem_range.mp (hT hi))
  have hinj := smallPart_inj_of_large n k T hT hLarge
  have hc : S.card = T.card := card_image_of_injOn hinj
  have hge : ∀ a ∈ S, k ≤ a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact hLarge i hi
  have hdS : (∏ a ∈ S,a) ∣ (k-1)! := by
    dsimp [S]
    rw [prod_image hinj]
    exact hdiv
  have hcard' : k-((range k).filter Nat.Prime).card ≤ S.card := by omega
  by_cases hk' : k < 2048
  · exact finite_product_excludes k hk hk' S hcard' hge hdS
  · exact (not_lt_of_ge (Nat.le_of_dvd (Nat.factorial_pos _) hdS))
      (factorial_lt_distinct_prod_large hRS (by omega) S hcard' hge)

end ErdosStrausProducts

module

public import problems.erdos_hall_separable_density.lean.Blocks

@[expose] public section
open scoped BigOperators

namespace ErdosHall
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable (X : ι → Type*) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
theorem eventProb_univ {A : Type*} [Fintype A] [Nonempty A] :
    eventProb (Finset.univ : Finset A) = 1 := by
  simp [eventProb, Fintype.card_ne_zero]
theorem selected_probability_local (zero one : ∀ i, Finset (X i)) (p : ι → ℝ)
    (j : ι) (h : eventProb (one j) = eventProb (zero j) / p j) :
    eventProb (selectedBox X zero one j) =
      (∏ i, eventProb (zero i)) / p j := by
  classical
  rw [selectedBox, box_probability]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [ite_true, h]
  rw [← div_mul_eq_mul_div]
  congr 1
  apply Finset.prod_congr rfl
  intro i hi
  simp [Finset.ne_of_mem_erase hi]
theorem selected_disjoint_local (zero one : ∀ i, Finset (X i))
    {j k : ι} (h : Disjoint (zero j) (one j)) (hjk : j ≠ k) :
    Disjoint (selectedBox X zero one j) (selectedBox X zero one k) := by
  classical
  rw [Finset.disjoint_left]
  intro x hx hy
  have hxj := (Finset.mem_filter.mp hx).2 j
  have hyj := (Finset.mem_filter.mp hy).2 j
  have hxj' : x j ∈ one j := by simpa using hxj
  have hyj' : x j ∈ zero j := by simpa [hjk] using hyj
  exact Finset.disjoint_left.mp h hyj' hxj'
theorem single_one_probability_on (zero one : ∀ i, Finset (X i)) (p : ι → ℝ)
    (J : Finset ι) (h : ∀ i ∈ J, eventProb (one i) = eventProb (zero i) / p i)
    (hd : ∀ i ∈ J, Disjoint (zero i) (one i)) :
    eventProb (J.biUnion (selectedBox X zero one)) =
      (∏ i, eventProb (zero i)) * ∑ j ∈ J, (p j)⁻¹ := by
  classical
  calc
    eventProb (J.biUnion (selectedBox X zero one)) = ∑ j ∈ J, eventProb (selectedBox X zero one j) := by
      unfold eventProb
      rw [Finset.card_biUnion (fun j hj k _ hjk => selected_disjoint_local X zero one (hd j hj) hjk)]
      push_cast
      rw [Finset.sum_div]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [selected_probability_local X zero one p j (h j hj), div_eq_mul_inv]
theorem single_one_block_probability [∀ i, Nonempty (X i)]
    (zero one : ∀ i, Finset (X i)) (p : ι → ℝ) (S J : Finset ι) (hJS : J ⊆ S)
    (h : ∀ i ∈ J, eventProb (one i) = eventProb (zero i) / p i)
    (hd : ∀ i ∈ J, Disjoint (zero i) (one i)) :
    eventProb (J.biUnion (selectedBox X (fun i => if i∈S then zero i else Finset.univ) one)) =
      (∏ i ∈ S, eventProb (zero i)) * ∑ j ∈ J, (p j)⁻¹ := by
  classical
  rw [single_one_probability_on X _ _ p J]
  · congr 1
    have hh : ∏ i : ι, eventProb (if i∈S then zero i else Finset.univ) =
      ∏ i : ι, (if i∈S then eventProb (zero i) else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hi : i∈S <;> simp [hi,eventProb_univ]
    rw [hh]
    simp
  · intro j hj
    simpa [hJS hj] using h j hj
  · intro j hj
    simpa [hJS hj] using hd j hj
end
end ErdosHall


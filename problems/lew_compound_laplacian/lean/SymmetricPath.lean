module

public import problems.lew_compound_laplacian.lean.Energy
public import problems.lew_compound_laplacian.lean.Orientation
public import problems.lew_compound_laplacian.lean.Moments

@[expose] public section

namespace LewEnergy

open scoped BigOperators

/-- Pathwise bound directly in the symmetric, ordered-pair convention. The factor `2`
in front of the budget exactly accounts for counting both directions. All row hypotheses
refer to the full off-diagonal rows, not to an a priori chosen favorable orientation. -/
theorem symmetric_path {ι : Type*} [LinearOrder ι] (U : Finset ι) (A : ι → ι → Prop)
    [DecidableRel A] (τ k D : ℝ) (p : ι → ℝ) (q z : ι → ι → ℝ)
    (hirr : ∀ i, ¬A i i) (hsym : ∀ i j, A i j ↔ A j i)
    (hqs : ∀ i j, q i j=q j i) (hzs : ∀ i j, z i j=z j i)
    (ht : 0 < τ) (hT : τ ≤ 1/4) (hk : 0 ≤ k)
    (hp : ∀ i ∈ U, 0 ≤ p i) (hp1 : ∀ i ∈ U, p i ≤ 1)
    (hq : ∀ i ∈ U, ∀ j ∈ U.erase i, 0 ≤ q i j)
    (hqp : ∀ i ∈ U, ∀ j ∈ U.erase i, q i j ≤ p i)
    (hqr : ∀ i ∈ U, ∀ j ∈ U.erase i, q i j ≤ p j)
    (hl : ∀ i ∈ U, ∀ j ∈ U.erase i, p i+p j-1 ≤ q i j)
    (hcar : ∀ i ∈ U, (∑ j ∈ U.erase i, (z i j)^2) ≤ p i*(1-p i))
    (hcount : ∀ i ∈ U, (∑ j ∈ U.erase i, (p i-q i j)) ≤ k*p i)
    (hholes : (∑ i ∈ U, (1-p i)) ≤ k)
    (hD : (∑ i ∈ U, ∑ j ∈ U.erase i, (q i j-p i*p j)^2/(p i*(1-p i))) ≤ D) :
    τ * (∑ i ∈ U, ∑ j ∈ U, if A i j then (2*z i j-q i j) else 0) ≤
      2*(k+D+8*τ^3*k^2) := by
  classical
  let N := fun i ↦ U.filter (fun j => A i j ∧ before p i j)
  let d := fun i j ↦ (q i j-p i*p j)^2/(p i*(1-p i))
  have sub (i : ι) : N i ⊆ U.erase i := by
    intro j hj
    obtain ⟨hj,ha,_⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_erase.mpr ⟨fun h => hirr i (h ▸ ha),hj⟩
  have hd (i) (hi : i ∈ U) (j) : 0 ≤ d i j :=
    div_nonneg (sq_nonneg _) (mul_nonneg (hp i hi) (sub_nonneg.mpr (hp1 i hi)))
  have hc (i) (hi : i ∈ U) (j) (hj : j ∈ N i) : (q i j-p i*p j)^2 ≤ p i*d i j := by
    have H := sub i hj
    apply covariance_majorant _ _ (hp i hi) (hp1 i hi)
    · intro h; exact endpoint_covariance _ _ _ (hq i hi j H) (hqp i hi j H) (hqr i hi j H) (hl i hi j H) (Or.inl h)
    · intro h; exact endpoint_covariance _ _ _ (hq i hi j H) (hqp i hi j H) (hqr i hi j H) (hl i hi j H) (Or.inr h)
  have h := path_bound U N τ k D p q z d ht hT hk hp hp1
    (fun i _ j hj ↦ before_le ((Finset.mem_filter.mp hj).2.2))
    (fun i _ j hj ↦ hp1 j (Finset.mem_filter.mp hj).1)
    (fun i hi j hj ↦ hq i hi j (sub i hj)) (fun i hi j hj ↦ hqp i hi j (sub i hj))
    (fun i hi j _ ↦ hd i hi j) hc
    (fun i hi ↦ (Finset.sum_le_sum_of_subset_of_nonneg (sub i) (fun j _ _ ↦ sq_nonneg (z i j))).trans (hcar i hi))
    (fun i hi ↦ (Finset.sum_le_sum_of_subset_of_nonneg (sub i) (fun j hj _ ↦ sub_nonneg.mpr (hqp i hi j hj))).trans (hcount i hi))
    hholes ((Finset.sum_le_sum (s := U) (fun i hi ↦ Finset.sum_le_sum_of_subset_of_nonneg (sub i) (fun j _ _ ↦ hd i hi j))).trans hD)
  have he := sum_oriented U p A (fun i j ↦ 2*z i j-q i j) hirr hsym (fun i j ↦ by rw [hzs i j, hqs i j])
  rw [← he]
  change τ*(2*(∑ i ∈ U, ∑ j ∈ N i, (2*z i j-q i j))) ≤ _
  linarith only [h]

end LewEnergy

#print axioms LewEnergy.symmetric_path

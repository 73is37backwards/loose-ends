module

public import problems.lew_compound_laplacian.lean.SymmetricPath

@[expose] public section

namespace LewEnergy

open scoped BigOperators

def firstMoment {α ι : Type*} (Ω : Finset α) (μ : α → ℝ) (X : α → ι → ℝ) (i : ι) : ℝ :=
  ∑ a ∈ Ω, μ a*X a i

def jointMoment {α ι : Type*} (Ω : Finset α) (μ : α → ℝ) (X : α → ι → ℝ) (i j : ι) : ℝ :=
  ∑ a ∈ Ω, μ a*X a i*X a j

/-- All classical occupancy premises of the pathwise spectral estimate follow from a
single support-wise electron-count bound and normalized nonnegative weights. The values
of the occupation variables on zero-weight configurations do not affect that budget. -/
theorem occupation_path {α ι : Type*} [LinearOrder ι] (Ω : Finset α) (U : Finset ι)
    (μ : α → ℝ) (X : α → ι → ℝ) (A : ι → ι → Prop) [DecidableRel A]
    (τ k : ℝ) (z : ι → ι → ℝ) (hirr : ∀ i, ¬A i i) (hsym : ∀ i j, A i j ↔ A j i)
    (hzs : ∀ i j, z i j=z j i) (ht : 0 < τ) (hT : τ ≤ 1/4) (hk : 0 ≤ k)
    (hμ : ∀ a ∈ Ω, 0 ≤ μ a) (h1 : ∑ a ∈ Ω, μ a = 1)
    (hX : ∀ a ∈ Ω, ∀ i, 0 ≤ X a i ∧ X a i ≤ 1)
    (hbudget : ∀ a ∈ Ω, μ a ≠ 0 → (∑ i ∈ U, (1-X a i)) ≤ k)
    (hcar : ∀ i ∈ U, (∑ j ∈ U.erase i, (z i j)^2) ≤ firstMoment Ω μ X i*(1-firstMoment Ω μ X i)) :
    let p := firstMoment Ω μ X
    let q := jointMoment Ω μ X
    let D := ∑ i ∈ U, ∑ j ∈ U.erase i, (q i j-p i*p j)^2/(p i*(1-p i))
    τ * (∑ i ∈ U, ∑ j ∈ U, if A i j then (2*z i j-q i j) else 0) ≤ 2*(k+D+8*τ^3*k^2) := by
  classical
  dsimp only
  let p := firstMoment Ω μ X
  let q := jointMoment Ω μ X
  have Hp (i : ι) : 0 ≤ p i ∧ p i ≤ 1 := by
    change 0 ≤ ∑ a ∈ Ω, μ a*X a i ∧ _
    refine ⟨Finset.sum_nonneg (fun a ha ↦ mul_nonneg (hμ a ha) (hX a ha i).1),?_⟩
    change (∑ a ∈ Ω, μ a*X a i) ≤ 1
    rw [← h1]
    exact Finset.sum_le_sum (fun a ha ↦ mul_le_of_le_one_right (hμ a ha) (hX a ha i).2)
  have HQ (i j : ι) : 0 ≤ q i j ∧ q i j ≤ p i ∧ q i j ≤ p j ∧ p i+p j-1 ≤ q i j :=
    frechet Ω μ (fun a ↦ X a i) (fun a ↦ X a j) hμ h1 (fun a ha ↦ hX a ha i) (fun a ha ↦ hX a ha j)
  have hqs (i j : ι) : q i j=q j i :=
    Finset.sum_congr rfl (fun a _ => mul_right_comm (μ a) (X a i) (X a j))
  have hb (i : ι) : (∑ j ∈ U.erase i, (p i-q i j)) ≤ k*p i := by
    change (∑ j ∈ U.erase i, ((∑ a ∈ Ω, μ a*X a i)-∑ a ∈ Ω, μ a*X a i*X a j)) ≤ k * ∑ a ∈ Ω, μ a*X a i
    simp only [← Finset.sum_sub_distrib]
    rw [Finset.sum_comm]
    simp_rw [show ∀ u v : ℝ, u-u*v=u*(1-v) by intro u v; rw [mul_sub,mul_one], ← Finset.mul_sum]
    rw [mul_comm k, Finset.sum_mul]
    apply Finset.sum_le_sum
    intro a ha
    by_cases hz : μ a = 0
    · simp [hz]
    · have hsub := Finset.sum_le_sum_of_subset_of_nonneg (s := U.erase i) (t := U) (f := fun j ↦ 1-X a j) (Finset.erase_subset _ _) (fun j _ _ ↦ sub_nonneg.mpr (hX a ha j).2)
      exact mul_le_mul_of_nonneg_left (hsub.trans (hbudget a ha hz)) (mul_nonneg (hμ a ha) (hX a ha i).1)
  have hholes : (∑ i ∈ U, (1-p i)) ≤ k := by
    have H (i : ι) : 1-p i = ∑ a ∈ Ω, μ a*(1-X a i) := by
      change 1-(∑ a ∈ Ω, μ a*X a i) = _
      simp only [mul_sub,mul_one,Finset.sum_sub_distrib,h1]
    simp_rw [H]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    calc
      _ ≤ ∑ a ∈ Ω, μ a*k := by
        apply Finset.sum_le_sum
        intro a ha
        by_cases hz : μ a=0
        · simp [hz]
        · exact mul_le_mul_of_nonneg_left (hbudget a ha hz) (hμ a ha)
      _ = k := by rw [← Finset.sum_mul,h1,one_mul]
  exact symmetric_path U A τ k _ p q z hirr hsym hqs hzs ht hT hk
    (fun i _ ↦ (Hp i).1) (fun i _ ↦ (Hp i).2) (fun i _ j _ ↦ (HQ i j).1)
    (fun i _ j _ ↦ (HQ i j).2.1) (fun i _ j _ ↦ (HQ i j).2.2.1) (fun i _ j _ ↦ (HQ i j).2.2.2)
    hcar (fun i _ ↦ hb i) hholes le_rfl

end LewEnergy

#print axioms LewEnergy.occupation_path

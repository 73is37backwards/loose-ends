module
public import problems.balanced_beta_designs.lean.Projector
@[expose] public section
namespace BalancedBeta
open Finset Matrix Polynomial
open scoped BigOperators
theorem johnson_theta_eq_rootVal {k j : ℕ} (hj : j≤k) :
    ((k:ℚ)-j)^2-j=rootVal k (k-j) := by
  simp [rootVal,Nat.cast_sub hj]
  ring
theorem nonprincipal_eval_ne_zero {k r b : ℕ} {a : Fin r→ℕ}
    (hb : b<k) (ha : ∀ i, a i≤b) {j : ℕ} (hj : j≤k-b-1) :
    (nonprincipal k r a).eval (((k:ℚ)-j)^2-j) ≠ 0 := by
  have hjk : j≤k := by omega
  rw [johnson_theta_eq_rootVal hjk]
  unfold nonprincipal
  simp only [eval_mul,eval_sub,eval_X,eval_C,eval_prod]
  apply mul_ne_zero
  · rw [←rootVal_zero]
    apply sub_ne_zero.mpr
    exact ne_of_gt (rootVal_strictMono k (show 0<k-j by omega))
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply sub_ne_zero.mpr
    exact ne_of_gt (rootVal_strictMono k (show a i<k-j by have := ha i; omega))
theorem johnson_spectrum_image (k : ℕ) :
    (Finset.range (k+1)).image (fun j : ℕ => ((k:ℚ)-j)^2-j) =
      (Finset.range (k+1)).image (rootVal k) := by
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj,hx⟩ := mem_image.mp hx
    have H : j≤k := by simpa using hj
    exact mem_image.mpr ⟨k-j,Finset.mem_range.mpr (by omega),(johnson_theta_eq_rootVal H).symm.trans hx⟩
  · intro hx
    obtain ⟨a,ha,hx⟩ := mem_image.mp hx
    have H : a≤k := by simpa using ha
    refine mem_image.mpr ⟨k-a,Finset.mem_range.mpr (by omega),?_⟩
    rw [johnson_theta_eq_rootVal (by omega),show k-(k-a)=a by omega]
    exact hx
theorem johnson_annihilator_product (k : ℕ) :
    (∏ j ∈ Finset.range (k+1), (X-C (((k:ℚ)-j)^2-j))) =
      ∏ x ∈ (Finset.range (k+1)).image (rootVal k), (X-C x) := by
  rw [←johnson_spectrum_image k,Finset.prod_image]
  intro a ha b hb he
  have H1 : a≤k := by simpa using ha
  have H2 : b≤k := by simpa using hb
  change ((k:ℚ)-a)^2-a=((k:ℚ)-b)^2-b at he
  rw [johnson_theta_eq_rootVal H1,johnson_theta_eq_rootVal H2] at he
  have H := (rootVal_strictMono k).injective he
  omega
end BalancedBeta

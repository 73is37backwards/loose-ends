module

public import problems.erdos_0610.lean.LocalCover
public import problems.erdos_0610.lean.LocalMass

@[expose] public section


noncomputable section
open Finset
open scoped BigOperators
namespace Clique610
variable {V : Type*} [DecidableEq V]

/-- The parameterized local partition ratio under low mean neighborhood occupancy. -/
theorem local_weight_bound (G : SimpleGraph V) (R : Finset V) (F : Finset (Finset V))
    (hF : CliqueConstraint G R F) (t L : ℕ) (ht : 0 < t) (hR : R.card ≤ 2^L)
    (f : V → ℝ) (hf : ∀ x, 0 < f x ∧ f x ≤ 1)
    (hsmall : ∑ A∈F, (A.card:ℝ)*weight G ((2*t+1:ℕ):ℝ) f A <
      (t:ℝ)*(∑ A∈F, weight G ((2*t+1:ℕ):ℝ) f A)) :
    (∑ A∈F, weight G ((2*t+1:ℕ):ℝ) f A) ≤ (paramC t L:ℝ)*
      (∑ S ∈ safeFamily G R F, weight G ((2*t+1:ℕ):ℝ) f S * (1/((2*t+1:ℕ):ℝ))^(2*S.card)) := by
  obtain ⟨hmass,hZ⟩ := small_mass_bound G R F hF.2.1 t L ht hR f hf hsmall
  have hcov := small_cover_bound G R F hF t (1+2*t*(L+1)) f hf hZ
  have h := hmass.trans (mul_le_mul_of_nonneg_left hcov (by norm_num : (0:ℝ)≤2))
  convert h using 1
  push_cast [paramC]
  ring

end Clique610
#print axioms Clique610.local_weight_bound

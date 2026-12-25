module

public import problems.steinerberger_sphere_sequence.lean.FiniteDifference
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section


noncomputable section
namespace SphereSequence
open Set Metric
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def powerNorm (α : ℝ) (x:E) := ‖x‖ ^ α

def compactAnnulus : Set E := {x | (1/2:ℝ)≤‖x‖ ∧ ‖x‖≤3/2}

omit [FiniteDimensional ℝ E] in
lemma powerNorm_contDiff (α : ℝ) (n : ℕ∞ω) {x:E} (hx:x≠0) :
    ContDiffAt ℝ n (powerNorm α) x := by
  exact (contDiffAt_norm ℝ hx).rpow_const_of_ne (norm_ne_zero_iff.mpr hx)

lemma annulus_compact : IsCompact (compactAnnulus (E:=E)) := by
  apply (isCompact_closedBall (0:E) (3/2)).of_isClosed_subset
  · exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  · intro x hx
    simpa [mem_closedBall,dist_eq_norm] using hx.2

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma annulus_ne_zero {x:E} (hx:x∈compactAnnulus) : x≠0 := by
  intro h; rw [h] at hx
  simp [compactAnnulus] at hx; norm_num at hx

lemma power_derivative_bound_one (α:ℝ) (n:ℕ) : ∃ B:ℝ, 0≤B ∧
    ∀ x∈compactAnnulus (E:=E), ‖iteratedFDeriv ℝ n (powerNorm α) x‖≤B := by
  have hc : ContinuousOn (iteratedFDeriv ℝ n (powerNorm α : E→ℝ)) compactAnnulus := by
    intro x hx
    exact ((powerNorm_contDiff α n (annulus_ne_zero hx)).continuousAt_iteratedFDeriv le_rfl).continuousWithinAt
  obtain ⟨C,hC⟩ := (annulus_compact (E:=E)).exists_bound_of_continuousOn hc
  exact ⟨max C 0,le_max_right _ _,fun x hx=>le_trans (hC x hx) (le_max_left _ _)⟩

lemma power_derivative_bound (α:ℝ) : ∃ B:ℝ, 0≤B ∧ ∀ (n:ℕ) (_hn:n≤4),
    ∀ x∈compactAnnulus (E:=E), ‖iteratedFDeriv ℝ n (powerNorm α) x‖≤B := by
  choose B hB hbound using fun n=>power_derivative_bound_one (E:=E) α n
  refine ⟨∑ n∈Finset.range 5,B n,Finset.sum_nonneg fun n _=>hB n,?_⟩
  intro n hn x hx
  exact (hbound n x hx).trans (Finset.single_le_sum (f:=B) (fun n _=>hB n) (Finset.mem_range.mpr (by omega)))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
lemma compactAnnulus_member {z x:E} (hz:‖z‖=1) (hx:‖x-z‖≤1/2) : x∈compactAnnulus := by
  have h₂:=norm_le_norm_sub_add x z
  have h₃:=norm_le_norm_sub_add z x
  rw [norm_sub_rev] at h₃
  exact ⟨by linarith, by linarith⟩

omit [FiniteDimensional ℝ E] in
lemma fdList_power_on_annulus (α:ℝ) {B:ℝ}
    (hB:∀ (n:ℕ) (_hn:n≤4),∀ x∈compactAnnulus (E:=E), ‖iteratedFDeriv ℝ n (powerNorm α) x‖≤B)
    {z x:E} (hz:‖z‖=1) (L:List E) (hn:L.length≤4) (hx:‖x-z‖+stepSum L≤1/2) :
    ‖fdList L (powerNorm α) x‖≤B*stepProd L := by
  have hmem (y:E) (hy:y∈closedBall x (stepSum L)) : y∈compactAnnulus := by
    apply compactAnnulus_member hz
    rw [mem_closedBall,dist_eq_norm] at hy
    have H := norm_sub_le_norm_sub_add_norm_sub y x z
    linarith
  apply fdList_bound
  · intro y hy
    exact powerNorm_contDiff α L.length (annulus_ne_zero (hmem y hy))
  · intro y hy
    exact hB L.length hn y (hmem y hy)

end SphereSequence
#print axioms SphereSequence.fdList_power_on_annulus

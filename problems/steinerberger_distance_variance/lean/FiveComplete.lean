module

public import problems.steinerberger_distance_variance.lean.FiveMeanActual
public import problems.steinerberger_distance_variance.lean.FiveUniqueness

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory Metric Function DistanceVariance.AnnulusMoments FiveRatio
open scoped ENNReal Pointwise

/-- At every prescribed positive volume in five dimensions the minimizing domain is
unique up to translations and null sets. Its inner/outer radius ratio is the
unique interior root of the explicit degree-16 polynomial `FiveRatio.D`, with the
displayed exact rational isolating interval. All admissible domains are Lebesgue
measurable (completed measure), all pair variances use the true normalized i.i.d. law. -/
theorem steinerberger_five :
    (∀ v:ℝ,0<v → ∃ S:Set FiveRatio.E, volume S=ENNReal.ofReal v ∧ IsLebesgueMinimizer S) ∧
    (∃ r:ℝ, 2293197770759/10000000000000<r ∧ r<2293197770760/10000000000000 ∧ FiveRatio.D r=0 ∧
      (∀ q:ℝ,0<q → q<1 → FiveRatio.D q=0 → q=r) ∧
      ∀ S:Set FiveRatio.E, IsLebesgueMinimizer S → ∃ z:FiveRatio.E,∃ R:ℝ,0<R ∧
        translateDomain S z =ᵐ[volume] band (R*r) R) ∧
    (∀ S T:Set FiveRatio.E,IsLebesgueMinimizer S → IsLebesgueMinimizer T →
      volume S=volume T → ∃ z:FiveRatio.E,translateDomain S z =ᵐ[volume] T) := by
  have ident (q:ℝ) (hq:0<q) (h1:q<1) : normalizedDistanceVariance (band (E:=FiveRatio.E) q 1)=baseVar q := by
    rw [FiveMeanActual.actual_five_variance finrank_euclideanSpace_fin hq h1]
    exact baseVar_identity hq.le h1
  obtain ⟨r,rl,rh,H,shape⟩:=global_of_base ident
  have r0:0<r := (by norm_num : (0:ℝ)<2293197770759/10000000000000).trans rl
  have r1:r<1 := rh.trans (by norm_num)
  obtain ⟨s,_,_,_,sl,sr⟩:=unique_root
  have allroot (q:ℝ) (hq:0<q) (h1:q<1) (hz:D q=0): q=s := by
    rcases lt_trichotomy q s with h|h|h
    · exact False.elim ((sl q hq h).ne' hz)
    · exact h
    · exact False.elim ((sr q h h1).ne hz)
  exact ⟨fun v hv=>(steinerberger_annulus_unconditional 5 (by decide) v hv).1,
    ⟨r,rl,rh,H,fun q hq h1 hz=>(allroot q hq h1 hz).trans (allroot r r0 r1 H).symm,shape⟩,
    fun _ _ hS hT hST=>uniqueness_of_ratio r0 r1 shape hS hT hST⟩

end DistanceVariance
#print axioms DistanceVariance.steinerberger_five

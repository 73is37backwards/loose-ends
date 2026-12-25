module

public import problems.fu_li_reverse_rogozin.lean.SplitPeak
public import problems.fu_li_reverse_rogozin.lean.DensityDomination
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

noncomputable section
namespace ReverseRogozin
open MeasureTheory Set Real Filter
open scoped ENNReal Topology

theorem gamma_continuous {m:ℕ} (hm:0<m) : Continuous (gamma m) := by
  have E : gamma m = fun x=>(max x 0)^m * Real.exp (-x)/(m.factorial:ℝ) := by
    funext x
    by_cases hx:0≤x
    · simp [gamma,hx]
    · simp [gamma,hx,max_eq_right (le_of_not_ge hx),zero_pow hm.ne']
  rw [E]
  fun_prop

theorem signedGamma_continuous {m:ℕ} (hm:0<m) (c:ℝ) : Continuous (signedGamma m c) :=
  ((gamma_continuous hm).comp (continuous_id.div_const c)).div_const _

theorem continuous_kernel_of_bounded {h:ℝ→ℝ} {μ:Measure ℝ} [IsFiniteMeasure μ]
    (hh:Continuous h) {B:ℝ} (hB:∀x, ‖h x‖≤B) : Continuous (kernel h μ) := by
  rw [continuous_iff_continuousAt]
  intro x
  unfold ContinuousAt kernel
  apply tendsto_integral_filter_of_dominated_convergence (fun _=>B)
  · exact Eventually.of_forall (fun u=>(hh.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  · exact Eventually.of_forall (fun u=>ae_of_all _ fun y=>hB (u-y))
  · exact integrable_const _
  · exact ae_of_all _ fun y=>(hh.comp (continuous_id.sub continuous_const)).continuousAt

theorem splitDensity_continuous {m:ℕ} (hm:0<m) (a b:ℝ) :
    Continuous (splitDensity m a b) := by
  let _ := signedGammaLaw_probability m a
  let _ := signedGammaLaw_probability m (-b)
  unfold splitDensity
  split_ifs
  · exact continuous_kernel_of_bounded (signedGamma_continuous hm a) (fun x=>by
      rw [Real.norm_of_nonneg (signedGamma_nonneg _ _ _)]
      exact signedGamma_bound _ _ _)
  · exact continuous_kernel_of_bounded (signedGamma_continuous hm (-b)) (fun x=>by
      rw [Real.norm_of_nonneg (signedGamma_nonneg _ _ _)]
      exact signedGamma_bound _ _ _)

theorem split_peak_domination {m:ℕ} (hm:0<m) {a b C:ℝ}
    (ha:0≤a) (hb:0≤b) (hab:0<a+b) (hC:0≤C)
    (hdom:convCopies (alLaw a b) m≤ENNReal.ofReal C • volume) :
    gammaPeak m/(a+b)≤C := by
  obtain ⟨hlaw,hpk⟩:=convCopies_al_peak m ha hb hab
  rw [hlaw] at hdom
  exact hpk.trans (density_domination_continuous hC (splitDensity_continuous hm a b) hdom _)

end ReverseRogozin
#print axioms ReverseRogozin.split_peak_domination

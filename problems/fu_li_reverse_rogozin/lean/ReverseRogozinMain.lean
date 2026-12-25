module

public import problems.fu_li_reverse_rogozin.lean.CommonRatio
public import problems.fu_li_reverse_rogozin.lean.Closure

@[expose] public section


noncomputable section
namespace ReverseRogozin
open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory

/-- Genuine LC closure with no external mathematical premise. -/
theorem closureHyp : ClosureHyp := fun d e=>⟨d.conv e,funext (d.conv_kernel e)⟩

/-- All independent inputs admit a simultaneous matched asymmetric-Laplace
    reduction for their minimal dominating Lebesgue-density constant. -/
theorem reverse_rogozin_asymmetric_reduction (L:List ModeDensity) (hn:2≤L.length)
    {C:ℝ} (hC:0≤C) (hbound : sumLaw L≤ENNReal.ofReal C • volume) :
    sumLaw (L.map laplaceRef)≤ENNReal.ofReal C • volume :=
  arbitrary_AL_reduction closureHyp L hn hC hbound

/-- Reverse Rogozin for arbitrary positive scales and independent LC inputs
    whose modes have a common quantile, including all positive-weight iid sums. -/
theorem reverse_rogozin_common_mode (L:List ModeDensity) (hn:2≤L.length)
    (p:ℝ) (hp:∀d∈L,d.p=p) {C:ℝ} (hC:0≤C)
    (hbound : sumLaw L≤ENNReal.ofReal C • volume) :
    sumLaw (L.map expRef)≤ENNReal.ofReal C • volume :=
  common_mode_quantile closureHyp L hn p hp hC hbound

/-- For n=m+1 iid log-concave real variables, any dominating density bound C
    is at least M times the peak of the standard gamma of shape n. -/
theorem reverse_rogozin_iid (d:ModeDensity) (m:ℕ) {C:ℝ} (hC:0≤C)
    (hbound : convCopies (densityMeasure d.f) m≤ENNReal.ofReal C • volume) :
    d.M*gammaPeak m≤C := iid_peak_lower closureHyp d m hC hbound

/-- Sharpness, by the one-sided exponential of mode-zero peak M. -/
theorem reverse_rogozin_iid_sharp (d:ModeDensity) (m:ℕ) :
    convCopies (signedGammaLaw 0 (1/d.M)) m≤ENNReal.ofReal (d.M*gammaPeak m) • volume :=
  iid_peak_sharp d m

end ReverseRogozin
#print axioms ReverseRogozin.reverse_rogozin_asymmetric_reduction
#print axioms ReverseRogozin.reverse_rogozin_common_mode
#print axioms ReverseRogozin.reverse_rogozin_iid
#print axioms ReverseRogozin.reverse_rogozin_iid_sharp

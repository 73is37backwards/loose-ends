module

public import problems.fu_li_reverse_rogozin.lean.Assembly

@[expose] public section


noncomputable section
namespace ReverseRogozin
open MeasureTheory MeasureTheory.Measure Set ProbabilityTheory
open scoped ENNReal MeasureTheory

/-- Convolution of an explicit list of independent probability laws. -/
def sumLaw : List ModeDensity → Measure ℝ
  | [] => Measure.dirac 0
  | d::L => densityMeasure d.f ∗ sumLaw L

instance sumLaw_prob (L:List ModeDensity) : IsProbabilityMeasure (sumLaw L) := by
  induction L with
  | nil => unfold sumLaw; infer_instance
  | cons d L ih => have := d.prob; unfold sumLaw; infer_instance

theorem sumLaw_append (L R:List ModeDensity) : sumLaw (L++R)=sumLaw L∗sumLaw R := by
  induction L with
  | nil => simp [sumLaw,dirac_zero_conv]
  | cons d L ih =>
    have := d.prob
    simp only [List.cons_append,sumLaw,ih,conv_assoc]

theorem sumLaw_insert (L R:List ModeDensity) (d:ModeDensity) :
    sumLaw (L++d::R)=sumLaw (L++R)∗densityMeasure d.f := by
  have := d.prob
  rw [sumLaw_append,sumLaw,sumLaw_append,conv_assoc,conv_comm (densityMeasure d.f) (sumLaw R)]

theorem sumLaw_hasDensity (hc:ClosureHyp) {L:List ModeDensity} (hL:L≠[]) : HasModeDensity (sumLaw L) := by
  induction L with
  | nil => contradiction
  | cons d L ih =>
    have := d.prob
    by_cases h : L=[]
    · subst L
      rw [sumLaw,sumLaw,conv_dirac_zero]
      exact ⟨d,rfl⟩
    · exact HasModeDensity.convolution hc ⟨d,rfl⟩ (ih h)

structure RefPair where
  src : ModeDensity
  ref : ModeDensity
  matching : ∀ x,cdf (densityMeasure ref.f) x=src.G x

/-- Arbitrary independent log-concave inputs reduce to their corresponding
    asymmetric Laplace laws, with no restriction on the individual asymmetries. -/
theorem list_replace (hc:ClosureHyp) (hd:DominationHyp) (P:List RefPair) (done:List ModeDensity)
    (hn:2≤done.length+P.length) (C:ℝ) (hC:0≤C)
    (hb:sumLaw (done++P.map RefPair.src)≤ENNReal.ofReal C • volume) :
    sumLaw (done++P.map RefPair.ref)≤ENNReal.ofReal C • volume := by
  induction P generalizing done with
  | nil => exact hb
  | cons pair P ih =>
    let L := done++P.map RefPair.src
    have hL : L≠[] := by
      intro h
      have H := congrArg List.length h
      simp only [L,List.length_append,List.length_map,List.length_nil] at H
      simp only [List.length_cons] at hn
      omega
    have hρ := sumLaw_hasDensity hc hL
    have H : sumLaw L∗densityMeasure pair.src.f≤ENNReal.ofReal C • volume := by
      simpa only [List.map_cons,sumLaw_insert,L] using hb
    have H' := replace_dominance hc hd pair.src pair.ref pair.matching hρ C hC H
    have H'' : sumLaw ((pair.ref::done)++P.map RefPair.src)≤ENNReal.ofReal C • volume := by
      have := pair.ref.prob
      simp only [List.cons_append,sumLaw]
      change densityMeasure pair.ref.f∗sumLaw L≤ENNReal.ofReal C • volume
      rw [conv_comm]
      exact H'
    have HH := ih (pair.ref::done) (by simp at hn ⊢; omega) H''
    have := pair.ref.prob
    simp only [List.map_cons,sumLaw_insert]
    simpa only [List.cons_append,sumLaw,conv_comm] using HH

theorem arbitrary_reference_reduction (hc:ClosureHyp) (hd:DominationHyp) (P:List RefPair)
    (hn:2≤P.length) (C:ℝ) (hC:0≤C) (hb:sumLaw (P.map RefPair.src)≤ENNReal.ofReal C • volume) :
    sumLaw (P.map RefPair.ref)≤ENNReal.ofReal C • volume := by
  exact list_replace hc hd P [] (by simpa) C hC hb

end ReverseRogozin
#print axioms ReverseRogozin.arbitrary_reference_reduction

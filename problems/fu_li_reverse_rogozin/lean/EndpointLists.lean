module

public import problems.fu_li_reverse_rogozin.lean.GeneralLists

@[expose] public section


noncomputable section
namespace ReverseRogozin
open MeasureTheory MeasureTheory.Measure Set ProbabilityTheory
open scoped ENNReal MeasureTheory

/-- The matching one-sided exponential reflected to the negative half-line. -/
def negExpRef (d:ModeDensity) : ModeDensity := alModeDensity
  (a:=0) (b:=1/d.M) le_rfl (one_div_nonneg.mpr d.M_pos.le) (by simpa using one_div_pos.mpr d.M_pos)

theorem negExpRef_law (d:ModeDensity) : densityMeasure (negExpRef d).f=signedGammaLaw 0 (-(1/d.M)) := by
  change densityMeasure (alDensity 0 (1/d.M))=_
  unfold densityMeasure
  rw [← alLaw_density (a:=0) (by norm_num) (one_div_nonneg.mpr d.M_pos.le) (by simpa using one_div_pos.mpr d.M_pos)]
  unfold alLaw
  have := signedGammaLaw_probability 0 (-(1/d.M))
  rw [signedGamma_zero,dirac_zero_conv]

def signedExpRef (d:ModeDensity×Bool) : ModeDensity := if d.2 then expRef d.1 else negExpRef d.1

@[simp] theorem signedExpRef_true (d:ModeDensity) : signedExpRef (d,true)=expRef d := rfl
@[simp] theorem signedExpRef_false (d:ModeDensity) : signedExpRef (d,false)=negExpRef d := rfl

/-- Endpoint replacement property, later proved for actual AL convolutions. -/
def ALEndpoint : Prop := ∀ (g:ModeDensity) {a b C:ℝ}, 0≤a → 0≤b → 0<a+b → 0≤C →
  densityMeasure g.f ∗ alLaw a b≤ENNReal.ofReal C • volume →
  densityMeasure g.f ∗ signedGammaLaw 0 (a+b)≤ENNReal.ofReal C • volume ∨
    densityMeasure g.f ∗ signedGammaLaw 0 (-(a+b))≤ENNReal.ofReal C • volume

lemma replace_AL_endpoints (endpoint:ALEndpoint) (L done:List ModeDensity)
    (hn:2≤done.length+L.length) {C:ℝ} (hC:0≤C)
    (hdom:sumLaw (done++L.map laplaceRef)≤ENNReal.ofReal C • volume) :
    ∃ K:List (ModeDensity×Bool), K.map Prod.fst=L ∧ sumLaw (done++K.map signedExpRef)≤ENNReal.ofReal C • volume := by
  induction L generalizing done with
  | nil=>exact ⟨[],by simp,by simpa using hdom⟩
  | cons d L ih=>
    let R:=done++L.map laplaceRef
    have hR:R≠[] := by
      intro H; have hh:=congrArg List.length H
      simp only [R,List.length_append,List.length_map,List.length_nil] at hh
      simp only [List.length_cons] at hn; omega
    obtain ⟨g,hg⟩:=sumLaw_hasDensity closureHyp hR
    have ha:0≤d.q/d.M:=div_nonneg d.q_nonneg d.M_pos.le
    have hb:0≤d.p/d.M:=div_nonneg d.p_nonneg d.M_pos.le
    have hsum:d.q/d.M+d.p/d.M=1/d.M:=by rw [←add_div,add_comm,d.p_add_q]
    have hp:0<d.q/d.M+d.p/d.M:=hsum.symm ▸ one_div_pos.mpr d.M_pos
    have H: densityMeasure g.f∗alLaw (d.q/d.M) (d.p/d.M)≤ENNReal.ofReal C • volume :=by
      rw [hg,←laplaceRef_law,←sumLaw_insert done (L.map laplaceRef)]
      simpa only [List.map_cons] using hdom
    have H':=endpoint g ha hb hp hC H
    rw [hsum] at H'
    obtain ⟨s,hs⟩ : ∃ s:Bool, sumLaw (done++signedExpRef (d,s)::L.map laplaceRef)≤ENNReal.ofReal C • volume :=by
      rcases H' with h|h
      · refine ⟨true,?_⟩
        rw [signedExpRef_true,sumLaw_insert,expRef_law,←hg]
        exact h
      · refine ⟨false,?_⟩
        rw [signedExpRef_false,sumLaw_insert,negExpRef_law,←hg]
        exact h
    let done' := done++[signedExpRef (d,s)]
    have hn' : 2≤done'.length+L.length := by dsimp [done']; simp at hn ⊢; omega
    have hdom' : sumLaw (done'++L.map laplaceRef)≤ENNReal.ofReal C • volume := by
      simpa [done',List.append_assoc] using hs
    obtain ⟨K,hK,hKdom⟩:=ih done' hn' hdom'
    exact ⟨(d,s)::K,by simp [hK],by simpa [done',List.append_assoc] using hKdom⟩

/-- After AL reduction and choosing one endpoint at a time, the original
    input list dominates a signed exponential sum of its exact matched scales. -/
theorem signed_reference_reduction (endpoint:ALEndpoint) (L:List ModeDensity) (hn:2≤L.length)
    {C:ℝ} (hC:0≤C) (hdom:sumLaw L≤ENNReal.ofReal C • volume) :
    ∃ K:List (ModeDensity×Bool), K.map Prod.fst=L ∧ sumLaw (K.map signedExpRef)≤ENNReal.ofReal C • volume :=by
  have H:=reverse_rogozin_asymmetric_reduction L hn hC hdom
  obtain ⟨K,hK,hKdom⟩:=replace_AL_endpoints endpoint L [] (by simpa) hC (by simpa using H)
  exact ⟨K,hK,by simpa using hKdom⟩

end ReverseRogozin
#print axioms ReverseRogozin.signed_reference_reduction

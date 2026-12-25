module

public import problems.fu_li_reverse_rogozin.lean.AlignmentLaw
public import problems.fu_li_reverse_rogozin.lean.ActualLevelModel
public import problems.fu_li_reverse_rogozin.lean.EndpointTransfer

@[expose] public section


noncomputable section
namespace ReverseRogozin.Heterogeneous
open MeasureTheory MeasureTheory.Measure Set ProbabilityTheory
open scoped ENNReal MeasureTheory

/-- The nonempty positive exponential group sign alignment, with no
hypothesis beyond the positive scales. -/
theorem exponential_alignment : ExponentialAlignment := by
  intro P N hP hN hp hn C hC hdom
  obtain ⟨F⟩:=hypoLevelModel_nonempty P hP hp
  obtain ⟨G⟩:=hypoLevelModel_nonempty N hN hn
  exact alignment_of_levelModels P N hP hN hp hn F G hC hdom

lemma positiveExpMode_peak (a:ℝ) (ha:0<a) : (positiveExpMode a ha).M=1/a := by
  change (positiveExpMode a ha).f 0=_
  rw [positiveExpMode_f]
  simp

lemma expRef_peak (d:ModeDensity) : (expRef d).M=d.M := by
  change (positiveExpMode (1/d.M) (one_div_pos.mpr d.M_pos)).M=_
  rw [positiveExpMode_peak,one_div_one_div]

lemma sumLaw_singleton (d:ModeDensity) : sumLaw [d]=densityMeasure d.f :=by
  have := d.prob
  simp [sumLaw,conv_dirac_zero]

/-- The full scalar reverse Rogozin inequality for finitely many independent
mode-attaining log-concave densities, including the trivial singleton case. -/
theorem reverse_rogozin_heterogeneous_mode (L:List ModeDensity) (hne:L≠[])
    {C:ℝ} (hC:0≤C) (hdom:sumLaw L≤ENNReal.ofReal C • volume) :
    sumLaw (L.map expRef)≤ENNReal.ofReal C • volume :=by
  by_cases hn:2≤L.length
  · exact heterogeneous_mode_of (show ALEndpoint from al_endpoint_transfer) exponential_alignment L hn hC hdom
  · obtain ⟨d,T,rfl⟩:=List.exists_cons_of_ne_nil hne
    cases T with
    | nil =>
      rw [sumLaw_singleton] at hdom
      have H:=d.domination hC hdom d.m
      simp only [List.map_cons,List.map_nil,sumLaw_singleton]
      apply density_domination_of_bound
      intro x
      calc
        (expRef d).f x≤(expRef d).M:=(expRef d).mode x
        _=d.M:=expRef_peak d
        _≤C:=H
    | cons e T => simp at hn

/-- The full arbitrary-independent, one-dimensional comparison, stated on
actual convolution laws and with no mode-attainment assumption. Every
admissible upper bound on the density of the input sum is also an upper
bound on the density of the matched positive exponential sum. -/
theorem reverse_rogozin_heterogeneous (L:List GeneralDensity) (hne:L≠[])
    {C:ℝ} (hC:0≤C) (hdom:generalSumLaw L≤ENNReal.ofReal C • volume) :
    generalExpLaw L≤ENNReal.ofReal C • volume :=by
  rw [←generalExp_mode]
  apply reverse_rogozin_heterogeneous_mode _ (by simpa using hne) hC
  rwa [generalSum_mode]

/-- The two sums in the general formulation possess actual normalized
log-concave densities with attained modes, and the inequality compares
those peaks intrinsically (each equals its least dominating constant). -/
theorem reverse_rogozin_heterogeneous_peaks (L:List GeneralDensity) (hne:L≠[]) :
    ∃ d e:ModeDensity, densityMeasure d.f=generalSumLaw L ∧
      densityMeasure e.f=generalExpLaw L ∧ e.M≤d.M :=by
  obtain ⟨d,hd⟩:=sumLaw_hasDensity closureHyp (L:=L.map GeneralDensity.modeRep) (by simpa using hne)
  obtain ⟨e,he⟩:=sumLaw_hasDensity closureHyp (L:=(L.map GeneralDensity.modeRep).map expRef) (by simpa using hne)
  rw [generalSum_mode] at hd
  rw [generalExp_mode] at he
  have D:generalSumLaw L≤ENNReal.ofReal d.M • volume :=by
    rw [←hd]
    exact density_domination_of_bound d.mode
  have E:=reverse_rogozin_heterogeneous L hne d.M_pos.le D
  rw [←he] at E
  exact ⟨d,e,hd,he,e.domination d.M_pos.le E e.m⟩

/-- Every input's matched exponential law uses exactly the reciprocal of
its intrinsic peak; the entire list is a genuine positive exponential sum. -/
theorem generalExpLaw_eq (L:List GeneralDensity) :
    generalExpLaw L=expScaleLaw (L.map fun d=>1/d.M) :=by
  unfold generalExpLaw expScaleLaw
  rw [List.map_map]
  rfl

/-- A mode-attaining representative is also an admissible general density. -/
def asGeneral (d:ModeDensity) : GeneralDensity where
  f:=d.f
  integrable:=d.integrable
  measurable:=d.measurable
  nonneg:=d.nonneg
  normalized:=d.normalized
  lc:=d.lc

lemma asGeneral_peak (d:ModeDensity) : (asGeneral d).M=d.M :=by
  unfold GeneralDensity.M
  change sSup (Set.range d.f)=d.M
  have hB:BddAbove (range d.f):=⟨d.M,by rintro _ ⟨x,rfl⟩;exact d.mode x⟩
  exact le_antisymm (csSup_le (range_nonempty _) (by rintro _ ⟨x,rfl⟩;exact d.mode x)) (le_csSup hB (mem_range_self d.m))

/-- For every vector of prescribed strictly positive peaks, choosing the
positive exponential inputs makes the input sum and target sum exactly the
same probability law. This asserts sharpness for all heterogeneous peaks. -/
theorem reverse_rogozin_heterogeneous_sharp (P:List ℝ) (hP:∀p∈P,0<p) :
    ∃ L:List GeneralDensity, L.map GeneralDensity.M=P ∧
      generalSumLaw L=expScaleLaw (P.map fun p=>1/p) ∧
      generalSumLaw L=generalExpLaw L :=by
  induction P with
  | nil => exact ⟨[],rfl,rfl,rfl⟩
  | cons p P ih =>
    have hp:=hP p (by simp)
    obtain ⟨L,hL,hSum,_⟩:=ih (fun q hq=>hP q (by simp [hq]))
    let d:=positiveExpMode (1/p) (one_div_pos.mpr hp)
    let g:=asGeneral d
    have hPeak:g.M=p:=by
      rw [show g=asGeneral d from rfl,asGeneral_peak]
      unfold d
      rw [positiveExpMode_peak,one_div_one_div]
    have hLaw:densityMeasure g.f=signedGammaLaw 0 (1/p):=positiveExpMode_law (1/p) (one_div_pos.mpr hp)
    refine ⟨g::L,by simp [hPeak,hL],?_,?_⟩
    · change densityMeasure g.f∗generalSumLaw L=signedGammaLaw 0 (1/p)∗expScaleLaw (P.map fun p=>1/p)
      rw [hLaw,hSum]
    · have hM : (g::L).map GeneralDensity.M=p::P:=by simp [hPeak,hL]
      rw [generalExpLaw_eq]
      change generalSumLaw (g::L)=expScaleLaw (List.map ((fun p:ℝ=>1/p) ∘ GeneralDensity.M) (g::L))
      rw [←List.map_map,hM]
      change densityMeasure g.f∗generalSumLaw L=signedGammaLaw 0 (1/p)∗expScaleLaw (P.map fun p=>1/p)
      rw [hLaw,hSum]

end ReverseRogozin.Heterogeneous
#print axioms ReverseRogozin.Heterogeneous.exponential_alignment
#print axioms ReverseRogozin.Heterogeneous.reverse_rogozin_heterogeneous_mode
#print axioms ReverseRogozin.Heterogeneous.reverse_rogozin_heterogeneous
#print axioms ReverseRogozin.Heterogeneous.reverse_rogozin_heterogeneous_peaks
#print axioms ReverseRogozin.Heterogeneous.reverse_rogozin_heterogeneous_sharp

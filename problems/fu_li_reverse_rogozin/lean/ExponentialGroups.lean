module

public import problems.fu_li_reverse_rogozin.lean.EndpointLists

@[expose] public section


noncomputable section
namespace ReverseRogozin
open MeasureTheory MeasureTheory.Measure Set ProbabilityTheory
open scoped ENNReal MeasureTheory

/-- Actual law of the sum of independent exponentials, each multiplied by the
    given real scale. The positive-scale lists are the hypoexponential groups. -/
def expScaleLaw (L:List ℝ) : Measure ℝ := convolutionList (L.map (signedGammaLaw 0))

@[simp] theorem expScaleLaw_nil : expScaleLaw []=Measure.dirac 0 := rfl
@[simp] theorem expScaleLaw_cons (a:ℝ) (L:List ℝ) : expScaleLaw (a::L)=signedGammaLaw 0 a ∗ expScaleLaw L := rfl

instance expScaleLaw_prob (L:List ℝ) : IsProbabilityMeasure (expScaleLaw L) := by
  apply convolutionList_prob
  intro μ hμ
  obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hμ
  exact signedGammaLaw_probability 0 a

lemma exponentialGroup_law (L:List ModeDensity) :
    sumLaw (L.map expRef)=expScaleLaw (L.map fun d=>1/d.M) := by
  induction L with
  | nil=>rfl
  | cons d L ih=>simp only [List.map_cons,sumLaw,expScaleLaw_cons,expRef_law,ih]

/-- Positive and negative orientation groups, preserving every scale. -/
def posScales (K:List (ModeDensity×Bool)) : List ℝ := (K.filter Prod.snd).map fun d=>1/d.1.M
def negScales (K:List (ModeDensity×Bool)) : List ℝ := (K.filter fun d=>!d.2).map fun d=>1/d.1.M

@[simp] lemma posScales_nil:posScales []=[]:=rfl
@[simp] lemma negScales_nil:negScales []=[]:=rfl
@[simp] lemma posScales_true (d:ModeDensity) (K:List (ModeDensity×Bool)) : posScales ((d,true)::K)=1/d.M::posScales K:=rfl
@[simp] lemma posScales_false (d:ModeDensity) (K:List (ModeDensity×Bool)) : posScales ((d,false)::K)=posScales K:=rfl
@[simp] lemma negScales_true (d:ModeDensity) (K:List (ModeDensity×Bool)) : negScales ((d,true)::K)=negScales K:=rfl
@[simp] lemma negScales_false (d:ModeDensity) (K:List (ModeDensity×Bool)) : negScales ((d,false)::K)=1/d.M::negScales K:=rfl

theorem posScales_pos (K:List (ModeDensity×Bool)) : ∀ a∈posScales K,0<a := by
  intro a ha
  obtain ⟨d,hd,rfl⟩:=List.mem_map.mp ha
  exact one_div_pos.mpr d.1.M_pos

theorem negScales_pos (K:List (ModeDensity×Bool)) : ∀ a∈negScales K,0<a := by
  intro a ha
  obtain ⟨d,hd,rfl⟩:=List.mem_map.mp ha
  exact one_div_pos.mpr d.1.M_pos

theorem expScaleLaw_reflect_cons (a:ℝ) (L:List ℝ) :
    scaleLaw (expScaleLaw (a::L)) (-1)=signedGammaLaw 0 (-a) ∗ scaleLaw (expScaleLaw L) (-1) := by
  let _ := signedGammaLaw_probability 0 a
  rw [expScaleLaw_cons,scaleLaw_conv,scale_signedGammaLaw,neg_one_mul]

lemma signed_groups_law (K:List (ModeDensity×Bool)) :
    sumLaw (K.map signedExpRef)=expScaleLaw (posScales K) ∗ scaleLaw (expScaleLaw (negScales K)) (-1) := by
  induction K with
  | nil=>simp [sumLaw,scaleLaw_dirac_zero]
  | cons db K ih=>
    rcases db with ⟨d,b⟩
    cases b
    · simp only [List.map_cons,sumLaw,signedExpRef_false,negExpRef_law,posScales_false,negScales_false,expScaleLaw_reflect_cons,ih]
      let _ := signedGammaLaw_probability 0 (-(1/d.M))
      let _ := scaleLaw_prob (expScaleLaw (negScales K)) (-1)
      rw [←conv_assoc,conv_comm (signedGammaLaw 0 (-(1/d.M))) (expScaleLaw (posScales K)),conv_assoc]
    · simp only [List.map_cons,sumLaw,signedExpRef_true,expRef_law,posScales_true,negScales_true,expScaleLaw_cons,ih]
      let _ := signedGammaLaw_probability 0 (1/d.M)
      let _ := scaleLaw_prob (expScaleLaw (negScales K)) (-1)
      rw [conv_assoc]

lemma aligned_groups_law (K:List (ModeDensity×Bool)) :
    sumLaw ((K.map Prod.fst).map expRef)=expScaleLaw (posScales K) ∗ expScaleLaw (negScales K) := by
  induction K with
  | nil=>simp [sumLaw]
  | cons db K ih=>
    rcases db with ⟨d,b⟩
    cases b
    · simp only [List.map_cons,sumLaw,expRef_law,posScales_false,negScales_false,expScaleLaw_cons,ih]
      let _ := signedGammaLaw_probability 0 (1/d.M)
      rw [←conv_assoc,conv_comm (signedGammaLaw 0 (1/d.M)) (expScaleLaw (posScales K)),conv_assoc]
    · simp only [List.map_cons,sumLaw,expRef_law,posScales_true,negScales_true,expScaleLaw_cons,ih]
      let _ := signedGammaLaw_probability 0 (1/d.M)
      rw [conv_assoc]

lemma groups_length (K:List (ModeDensity×Bool)) : (posScales K).length+(negScales K).length=K.length :=by
  induction K with
  | nil => rfl
  | cons db K ih => rcases db with ⟨d,b⟩; cases b <;> simp <;> omega

/-- The remaining group sign-alignment comparison, used for the final
    all-independent reverse Rogozin theorem. -/
def ExponentialAlignment : Prop := ∀ (P N:List ℝ), P≠[] → N≠[] →
  (∀ a∈P,0<a) → (∀ b∈N,0<b) → ∀ {C:ℝ},0≤C →
    expScaleLaw P ∗ scaleLaw (expScaleLaw N) (-1) ≤ ENNReal.ofReal C • volume →
    expScaleLaw P ∗ expScaleLaw N ≤ ENNReal.ofReal C • volume

lemma scaleLaw_reflect_domination {μ:Measure ℝ} {C:ℝ} (h:scaleLaw μ (-1)≤ENNReal.ofReal C • volume) :
    μ≤ENNReal.ofReal C • volume :=by
  have H:=Measure.map_mono h (by fun_prop : Measurable (fun x:ℝ=> -x))
  have he:scaleLaw (scaleLaw μ (-1)) (-1)=μ := by rw [scaleLaw_comp]; norm_num [scaleLaw]
  have hv : Measure.map (fun x:ℝ=> -x) (volume:Measure ℝ)=volume := Measure.map_neg_eq_self _
  rw [Measure.map_smul _ (by fun_prop),hv] at H
  rw [show (fun x:ℝ=> -x)=(fun x:ℝ=>(-1:ℝ)*x) by funext x; simp] at H
  change scaleLaw (scaleLaw μ (-1)) (-1)≤ENNReal.ofReal C • volume at H
  rw [he] at H
  exact H

/-- The two hard scalar analytic ingredients, endpoint replacement and sign
    alignment, together imply the full heterogeneous scalar theorem. -/
theorem heterogeneous_mode_of (endpoint:ALEndpoint) (align:ExponentialAlignment)
    (L:List ModeDensity) (hn:2≤L.length) {C:ℝ} (hC:0≤C)
    (hdom:sumLaw L≤ENNReal.ofReal C • volume) : sumLaw (L.map expRef)≤ENNReal.ofReal C • volume := by
  obtain ⟨K,hK,hdomK⟩:=signed_reference_reduction endpoint L hn hC hdom
  rw [signed_groups_law] at hdomK
  let _ := scaleLaw_prob (expScaleLaw (negScales K)) (-1)
  rw [←hK,aligned_groups_law]
  by_cases hp : posScales K=[]
  · rw [hp,expScaleLaw_nil,dirac_zero_conv] at hdomK ⊢
    exact scaleLaw_reflect_domination hdomK
  by_cases hn' : negScales K=[]
  · rw [hn',expScaleLaw_nil,scaleLaw_dirac_zero,conv_dirac_zero] at hdomK
    rw [hn',expScaleLaw_nil,conv_dirac_zero]
    exact hdomK
  exact align _ _ hp hn' (posScales_pos K) (negScales_pos K) hC hdomK

lemma heterogeneous_general_of (endpoint:ALEndpoint) (align:ExponentialAlignment)
    (L:List GeneralDensity) (hn:2≤L.length) {C:ℝ} (hC:0≤C)
    (hdom:generalSumLaw L≤ENNReal.ofReal C • volume) : generalExpLaw L≤ENNReal.ofReal C • volume :=
  lift_all_no_modes (heterogeneous_mode_of endpoint align) L hn hC hdom

end ReverseRogozin
#print axioms ReverseRogozin.signed_groups_law
#print axioms ReverseRogozin.heterogeneous_general_of

module

public import problems.fu_li_reverse_rogozin.lean.ScaledLogConcave
public import problems.fu_li_reverse_rogozin.lean.ALLogConcave
public import problems.fu_li_reverse_rogozin.lean.DensityDominationLC
public import problems.fu_li_reverse_rogozin.lean.SplitContinuity

@[expose] public section


noncomputable section
namespace ReverseRogozin
open MeasureTheory MeasureTheory.Measure Set ProbabilityTheory
open scoped ENNReal MeasureTheory

/-- The matching asymmetric Laplace reference and the matching one-sided
    exponential reference, with mode mass and reciprocal peak derived exactly. -/
def laplaceRef (d:ModeDensity) : ModeDensity := alModeDensity
  (div_nonneg d.q_nonneg d.M_pos.le) (div_nonneg d.p_nonneg d.M_pos.le)
  (by rw [←add_div,add_comm,d.p_add_q]; exact one_div_pos.mpr d.M_pos)

def expRef (d:ModeDensity) : ModeDensity := alModeDensity
  (a:=1/d.M) (b:=0) (one_div_nonneg.mpr d.M_pos.le) le_rfl (by simpa using one_div_pos.mpr d.M_pos)

theorem laplaceRef_law (d:ModeDensity) : densityMeasure (laplaceRef d).f=alLaw (d.q/d.M) (d.p/d.M) := by
  exact (alLaw_density (div_nonneg d.q_nonneg d.M_pos.le) (div_nonneg d.p_nonneg d.M_pos.le)
    (by rw [←add_div,add_comm,d.p_add_q];exact one_div_pos.mpr d.M_pos)).symm

theorem expRef_law (d:ModeDensity) : densityMeasure (expRef d).f=signedGammaLaw 0 (1/d.M) := by
  change densityMeasure (alDensity (1/d.M) 0)=_
  unfold densityMeasure
  rw [← alLaw_density (b:=0) (one_div_nonneg.mpr d.M_pos.le) (by norm_num) (by simpa using one_div_pos.mpr d.M_pos)]
  unfold alLaw
  have := signedGammaLaw_probability 0 (1/d.M)
  rw [neg_zero,signedGamma_zero,conv_dirac_zero]

def matchingPair (d:ModeDensity) : RefPair where
  src:=d
  ref:=laplaceRef d
  matching:=fun x=>by rw [laplaceRef_law]; exact d.al_reference_cdf x

theorem dominationHyp : DominationHyp := fun d _ hC hdom=>d.domination hC hdom

theorem arbitrary_AL_reduction (hc:ClosureHyp) (L:List ModeDensity) (hn:2≤L.length)
    {C:ℝ} (hC:0≤C) (hbound : sumLaw L≤ENNReal.ofReal C • volume) :
    sumLaw (L.map laplaceRef)≤ENNReal.ofReal C • volume := by
  have H := arbitrary_reference_reduction hc (hd:=dominationHyp) (L.map matchingPair) (by simpa) C hC ?_
  · simpa [List.map_map,Function.comp_def,matchingPair] using H
  · simpa [List.map_map,Function.comp_def,matchingPair] using hbound

theorem scale_signedGammaLaw (m:ℕ) (a b:ℝ) :
    scaleLaw (signedGammaLaw m a) b=signedGammaLaw m (b*a) := scaleLaw_comp (gammaLaw m) a b

theorem matching_split (d:ModeDensity) {p:ℝ} (hp:d.p=p) :
    densityMeasure (laplaceRef d).f =
      scaleLaw (densityMeasure (expRef d).f) (1-p)∗scaleLaw (densityMeasure (expRef d).f) (-p) := by
  rw [laplaceRef_law,expRef_law,scale_signedGammaLaw,scale_signedGammaLaw,alLaw]
  congr 1 <;> congr 1 <;> simp [ModeDensity.q,hp,div_eq_mul_inv]

theorem scaleLaw_dirac_zero (c:ℝ) : scaleLaw (Measure.dirac 0) c=Measure.dirac 0 := by
  unfold scaleLaw
  simpa only [mul_zero] using (Measure.map_dirac (f:=fun x : ℝ => c*x) (0:ℝ))

theorem conv_reorder (A B C D:Measure ℝ)
    [IsProbabilityMeasure A] [IsProbabilityMeasure B] [IsProbabilityMeasure C] [IsProbabilityMeasure D] :
    (A∗B)∗(C∗D)=(A∗C)∗(B∗D) := by
  rw [conv_assoc,conv_assoc,← conv_assoc B C D,conv_comm B C,conv_assoc]

theorem common_split_list (L:List ModeDensity) (p:ℝ) (hp:∀d∈L,d.p=p) :
    sumLaw (L.map laplaceRef)=
      scaleLaw (sumLaw (L.map expRef)) (1-p)∗scaleLaw (sumLaw (L.map expRef)) (-p) := by
  induction L with
  | nil => simp [sumLaw,scaleLaw_dirac_zero]
  | cons d L ih =>
    have hp' := hp d (by simp)
    have hd' := (expRef d).prob
    simp only [List.map_cons,sumLaw]
    rw [matching_split d hp',ih (fun e he=>hp e (by simp [he])),scaleLaw_conv,scaleLaw_conv]
    let _ := scaleLaw_prob (densityMeasure (expRef d).f) (1-p)
    let _ := scaleLaw_prob (densityMeasure (expRef d).f) (-p)
    let _ := scaleLaw_prob (sumLaw (L.map expRef)) (1-p)
    let _ := scaleLaw_prob (sumLaw (L.map expRef)) (-p)
    exact conv_reorder _ _ _ _

/-- Sharp reverse Rogozin comparison for every n≥2 and arbitrary independent
    log-concave input densities sharing the same mode quantile. The exponential
    reference uses each input's own reciprocal peak (so scales may all differ). -/
theorem common_mode_quantile (hc:ClosureHyp) (L:List ModeDensity) (hn:2≤L.length)
    (p:ℝ) (hp:∀d∈L,d.p=p) {C:ℝ} (hC:0≤C)
    (hbound:sumLaw L≤ENNReal.ofReal C • volume) :
    sumLaw (L.map expRef)≤ENNReal.ofReal C • volume := by
  have H := arbitrary_AL_reduction hc L hn hC hbound
  rw [common_split_list L p hp] at H
  have hL : L.map expRef ≠ [] := by intro h; have HH := congrArg List.length h; simp only [List.length_map,List.length_nil] at HH; omega
  obtain ⟨d,hd⟩:=sumLaw_hasDensity hc hL
  rw [← hd] at H
  obtain ⟨d0,L0,rfl⟩ := List.exists_cons_of_ne_nil (show L≠[] by intro h; simp [h] at hn)
  have he := hp d0 (by simp)
  have hp0 : 0≤p := he ▸ d0.p_nonneg
  have hp1 : p≤1 := he ▸ d0.p_le_one
  have K := lc_split_peak_from_law hc dominationHyp d (sub_nonneg.mpr hp1) hp0 (by linarith : 0<(1-p)+p) hC H
  rw [show (1-p)+p=1 by ring,div_one] at K
  rw [← hd]
  exact density_bound (fun x=>(d.mode x).trans K)

/-- Sharp iid lower bound in the intrinsic measure-domination formulation.
    Number of summands is m+1, the gamma mode is m and the peak is gammaPeak m. -/
theorem iid_peak_lower (hc:ClosureHyp) (d:ModeDensity) (m:ℕ) {C:ℝ} (hC:0≤C)
    (hbound:convCopies (densityMeasure d.f) m≤ENNReal.ofReal C • volume) :
    d.M*gammaPeak m≤C := by
  by_cases hm:m=0
  · subst m
    have H := d.domination hC hbound d.m
    simp [gammaPeak,gamma] at H ⊢
    exact H
  · have H := copies_replaced hc dominationHyp d (laplaceRef d) (fun x=>by rw [laplaceRef_law]; exact d.al_reference_cdf x)
      m (Nat.pos_of_ne_zero hm) C hC hbound
    rw [laplaceRef_law] at H
    have ha:0≤d.q/d.M:=div_nonneg d.q_nonneg d.M_pos.le
    have hb:0≤d.p/d.M:=div_nonneg d.p_nonneg d.M_pos.le
    have he : d.q/d.M+d.p/d.M=1/d.M := by rw [←add_div,add_comm,d.p_add_q]
    have K := split_peak_domination (Nat.pos_of_ne_zero hm) ha hb (he.symm ▸ one_div_pos.mpr d.M_pos) hC H
    rw [he,div_div_eq_mul_div,div_one,mul_comm] at K
    exact K

/-- The bound is attained by every matching one-sided exponential. -/
theorem iid_peak_sharp (d:ModeDensity) (m:ℕ) :
    convCopies (signedGammaLaw 0 (1/d.M)) m≤ENNReal.ofReal (d.M*gammaPeak m) • volume := by
  obtain ⟨hlaw,hpk,_⟩:=convCopies_exp_peak m (one_div_pos.mpr d.M_pos)
  rw [hlaw]
  apply density_bound
  intro x
  have H := hpk x
  rwa [div_div_eq_mul_div,div_one,mul_comm] at H

end ReverseRogozin
#print axioms ReverseRogozin.common_mode_quantile
#print axioms ReverseRogozin.iid_peak_lower
#print axioms ReverseRogozin.iid_peak_sharp

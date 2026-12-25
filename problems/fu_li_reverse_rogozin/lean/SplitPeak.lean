module

public import problems.fu_li_reverse_rogozin.lean.AsymLaplace

@[expose] public section

noncomputable section
namespace ReverseRogozin
open MeasureTheory MeasureTheory.Measure Set Real
open scoped ENNReal MeasureTheory

def splitDensity (m:ℕ) (a b x:ℝ) : ℝ :=
  if b≤a then kernel (signedGamma m a) (signedGammaLaw m (-b)) x
  else kernel (signedGamma m (-b)) (signedGammaLaw m a) x

theorem signedGamma_neg (m:ℕ) (c x:ℝ) :
    signedGamma m (-c) x=signedGamma m c (-x) := by
  simp [signedGamma,div_neg,neg_div]

theorem signedGammaLaw_neg_map (m:ℕ) (c:ℝ) :
    (signedGammaLaw m c).map (fun x:ℝ=> -x)=signedGammaLaw m (-c) := by
  unfold signedGammaLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext x
  simp [neg_mul]

theorem kernel_signed_reflect (m:ℕ) (a b x:ℝ) :
    kernel (signedGamma m (-b)) (signedGammaLaw m a) x =
      kernel (signedGamma m b) (signedGammaLaw m (-a)) (-x) := by
  unfold kernel
  rw [←signedGammaLaw_neg_map,integral_map (by fun_prop) (by
    exact ((signedGamma_measurable m b).comp (measurable_const.sub measurable_id)).aestronglyMeasurable)]
  apply integral_congr_ae (ae_of_all _ fun y=>?_)
  rw [signedGamma_neg]
  congr 1
  ring

theorem kernel_signedGamma_density (m:ℕ) {c:ℝ} (hc:c≠0) (d:ℝ) :
    (signedGammaLaw m d) ∗ (signedGammaLaw m c) =
      volume.withDensity (fun x=>ENNReal.ofReal (kernel (signedGamma m c) (signedGammaLaw m d) x)) := by
  let _ := signedGammaLaw_probability m c
  by_cases hd:d=0
  · subst d
    rw [signedGamma_zero,dirac_zero_conv,signedGammaLaw_density m hc]
    simp [kernel]
  rw [signedGammaLaw_density m hd,signedGammaLaw_density m hc]
  exact density_conv_kernel (signedGamma m c) (signedGamma m d) (signedGamma_measurable _ _)
    (signedGamma_measurable _ _) (signedGamma_nonneg _ _) (signedGamma_nonneg _ _)
    (signedGamma_integrable _ hd) (signedGamma_bound _ _)

theorem splitDensity_law (m:ℕ) {a b:ℝ} (_ha:0≤a) (_hb:0≤b) (hab:0<a+b) :
    splitGammaLaw m a b= volume.withDensity (fun x=>ENNReal.ofReal (splitDensity m a b x)) := by
  unfold splitDensity splitGammaLaw
  by_cases h:b≤a
  · have ha' : 0<a := by linarith
    let _ := signedGammaLaw_probability m a
    let _ := signedGammaLaw_probability m (-b)
    simp_rw [ite_eq_left h]
    rw [conv_comm]
    exact kernel_signedGamma_density m ha'.ne' (-b)
  · have hb' : 0<b := by linarith [lt_of_not_ge h]
    simp_rw [ite_eq_right h]
    exact kernel_signedGamma_density m (neg_ne_zero.mpr hb'.ne') a

theorem splitDensity_at_mode (m:ℕ) {a b:ℝ} (ha:0≤a) (hb:0≤b) (hab:0<a+b) :
    gammaPeak m/(a+b) ≤ splitDensity m a b ((a-b)*(m:ℝ)) := by
  unfold splitDensity
  by_cases h:b≤a
  · rw [ite_eq_left h]
    exact split_gamma_kernel_bound m (by linarith) hb h
  · rw [ite_eq_right h,kernel_signed_reflect]
    rw [show -( (a-b)*(m:ℝ))=(b-a)*(m:ℝ) by ring,add_comm a b]
    exact split_gamma_kernel_bound m (by linarith [lt_of_not_ge h]) ha (le_of_lt (lt_of_not_ge h))

/-- n=m+1 independent copies, represented by repeated convolution. -/
def convCopies (μ:Measure ℝ) : ℕ→Measure ℝ
  | 0 => μ
  | m+1 => convCopies μ m ∗ μ

theorem convCopies_al (a b:ℝ) (m:ℕ) : convCopies (alLaw a b) m=splitGammaLaw m a b := by
  induction m with
  | zero => rfl
  | succ m ih => rw [convCopies,ih,splitGamma_convolution_step]

theorem convCopies_exp (c:ℝ) (m:ℕ) : convCopies (signedGammaLaw 0 c) m=signedGammaLaw m c := by
  induction m with
  | zero => rfl
  | succ m ih => rw [convCopies,ih,signedGammaLaw_convolution_step]

theorem convCopies_al_peak (m:ℕ) {a b:ℝ} (ha:0≤a) (hb:0≤b) (hab:0<a+b) :
    (convCopies (alLaw a b) m = volume.withDensity (fun x=>ENNReal.ofReal (splitDensity m a b x))) ∧
      gammaPeak m/(a+b) ≤ splitDensity m a b ((a-b)*(m:ℝ)) := by
  rw [convCopies_al]
  exact ⟨splitDensity_law m ha hb hab,splitDensity_at_mode m ha hb hab⟩

theorem convCopies_exp_peak (m:ℕ) {c:ℝ} (hc:0<c) :
    (convCopies (signedGammaLaw 0 c) m=volume.withDensity (fun x=>ENNReal.ofReal (signedGamma m c x))) ∧
      (∀ x, signedGamma m c x≤gammaPeak m/c) ∧
        signedGamma m c (c*m)=gammaPeak m/c := by
  rw [convCopies_exp]
  refine ⟨signedGammaLaw_density m hc.ne',fun x=>?_ ,?_⟩
  · simpa only [abs_of_pos hc] using signedGamma_bound m c x
  · unfold signedGamma gammaPeak
    rw [abs_of_pos hc,show c*(m:ℝ)/c=(m:ℝ) by field_simp [hc.ne']]

end ReverseRogozin
#print axioms ReverseRogozin.convCopies_al_peak
#print axioms ReverseRogozin.convCopies_exp_peak

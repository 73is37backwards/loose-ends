module

public import problems.fu_li_reverse_rogozin.lean.HypoDensity
public import problems.fu_li_reverse_rogozin.lean.ExponentialConvolution

@[expose] public section


noncomputable section
namespace ReverseRogozin.Heterogeneous
open MeasureTheory MeasureTheory.Measure Set ProbabilityTheory
open scoped ENNReal MeasureTheory

/-- The actual smooth-positive-side recursion is exactly a convolution density,
with the attained mode, normalization, integrability, and log-concavity
inherited from the previously proved closure theorem. -/
theorem hypoDensity_mode (a:ℝ) (L:List ℝ) (ha:0<a) (hL:∀ b∈L,0<b) :
    ∃ d:ModeDensity, d.f=hypoDensity (a::L) ∧ densityMeasure d.f=expScaleLaw (a::L) := by
  induction L generalizing a with
  | nil=>
    refine ⟨positiveExpMode a ha,funext (fun x=>by rw [positiveExpMode_f,hypoDensity_singleton]),?_⟩
    rw [positiveExpMode_law,expScaleLaw_cons,expScaleLaw_nil]
    have := signedGammaLaw_probability 0 a
    rw [conv_dirac_zero]
  | cons b L ih=>
    have hb:=hL b (by simp)
    have hL':∀ c∈L,0<c:=fun c hc=>hL c (by simp [hc])
    obtain ⟨d,hd,hlaw⟩:=ih b hb hL'
    let e:ModeDensity:=(positiveExpMode a ha).conv d
    refine ⟨e,?_,?_⟩
    · funext x
      have H:=positiveExp_conv_formula a ha d (fun y hy=>by rw [hd]; exact hypoDensity_neg_arg _ hy) x
      rw [hd] at H
      change e.f x=_
      rw [show e.f x=((positiveExpMode a ha).conv d).f x from rfl,H]
      by_cases hx:0≤x
      · rw [ite_eq_left hx,hypoDensity_step a b L hx]
      · rw [ite_eq_right hx,hypoDensity_neg_arg _ (lt_of_not_ge hx)]
    · unfold e
      rw [ModeDensity.conv_measure,positiveExpMode_law,hlaw]
      rfl

lemma hypoDensity_mode_nonempty (L:List ℝ) (hne:L≠[]) (hL:∀ a∈L,0<a) :
    ∃ d:ModeDensity, d.f=hypoDensity L ∧ densityMeasure d.f=expScaleLaw L := by
  obtain ⟨a,T,rfl⟩:=List.exists_cons_of_ne_nil hne
  exact hypoDensity_mode a T (hL a (by simp)) (fun b hb=>hL b (by simp [hb]))

theorem hypoDensity_law (L:List ℝ) (hne:L≠[]) (hL:∀a∈L,0<a) :
    densityMeasure (hypoDensity L)=expScaleLaw L := by
  obtain ⟨d,hd,hlaw⟩:=hypoDensity_mode_nonempty L hne hL
  exact hd ▸ hlaw

theorem hypoDensity_integrable (L:List ℝ) (hne:L≠[]) (hL:∀a∈L,0<a) :
    Integrable (hypoDensity L) := by
  obtain ⟨d,hd,_⟩:=hypoDensity_mode_nonempty L hne hL
  exact hd ▸ d.integrable

theorem hypoDensity_lc (L:List ℝ) (hne:L≠[]) (hL:∀a∈L,0<a) : LogConcave (hypoDensity L) := by
  obtain ⟨d,hd,_⟩:=hypoDensity_mode_nonempty L hne hL
  exact hd ▸ d.lc

theorem hypoDensity_normalized (L:List ℝ) (hne:L≠[]) (hL:∀a∈L,0<a) : ∫ x,hypoDensity L x=1 :=by
  obtain ⟨d,hd,_⟩:=hypoDensity_mode_nonempty L hne hL
  exact hd ▸ d.normalized

end ReverseRogozin.Heterogeneous
#print axioms ReverseRogozin.Heterogeneous.hypoDensity_law
#print axioms ReverseRogozin.Heterogeneous.hypoDensity_mode_nonempty

module

public import problems.fu_li_reverse_rogozin.lean.HypoLaw
public import problems.fu_li_reverse_rogozin.lean.LayerOrientation

@[expose] public section


noncomputable section
namespace ReverseRogozin.Heterogeneous
open MeasureTheory MeasureTheory.Measure Set ProbabilityTheory
open scoped ENNReal MeasureTheory

lemma reflected_conv_formula (d e:ModeDensity) (x:ℝ) :
    (d.conv (e.scale (-1) (by norm_num))).f x=∫ y,d.f (x+y)*e.f y := by
  rw [ModeDensity.conv_kernel]
  change kernel d.f (densityMeasure (scaleFun e.f (-1))) x=_
  rw [← scaleLaw_density e (by norm_num : (-1:ℝ)≠0)]
  unfold kernel scaleLaw
  rw [integral_map (by fun_prop) (by exact (d.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)]
  unfold densityMeasure
  rw [integral_withDensity_eq_integral_toReal_smul e.measurable.ennreal_ofReal (ae_of_all _ (fun y=>ENNReal.ofReal_lt_top))]
  congr 1
  funext y
  rw [ENNReal.toReal_ofReal (e.nonneg y),smul_eq_mul,neg_one_mul,sub_neg_eq_add,mul_comm]

/-- The superlevel interval orientation comparison applies to the actual
probability laws of two arbitrary positive exponential groups. -/
theorem alignment_of_levelModels (P N:List ℝ) (hP:P≠[]) (hN:N≠[])
    (hp:∀ a∈P,0<a) (hn:∀ b∈N,0<b)
    (F:LevelModel (hypoDensity P)) (G:LevelModel (hypoDensity N))
    {C:ℝ} (hC:0≤C)
    (hdom:expScaleLaw P ∗ scaleLaw (expScaleLaw N) (-1)≤ENNReal.ofReal C • volume) :
    expScaleLaw P ∗ expScaleLaw N≤ENNReal.ofReal C • volume :=by
  obtain ⟨d,hd,hPd⟩:=hypoDensity_mode_nonempty P hP hp
  obtain ⟨e,he,hNe⟩:=hypoDensity_mode_nonempty N hN hn
  let eneg:=e.scale (-1) (by norm_num)
  have hNeg : densityMeasure eneg.f=scaleLaw (expScaleLaw N) (-1) := by
    change densityMeasure (scaleFun e.f (-1))=_
    rw [←scaleLaw_density e (by norm_num:(-1:ℝ)≠0),hNe]
  have Hneg:densityMeasure (d.conv eneg).f≤ENNReal.ofReal C • volume :=by
    rwa [ModeDensity.conv_measure,hPd,hNeg]
  have F':LevelModel d.f:=hd.symm ▸ F
  have G':LevelModel e.f:=he.symm ▸ G
  have H (z:ℝ):(d.conv e).f z≤C :=by
    obtain ⟨y,hy⟩:=layer_orientation_real F' G' d.measurable e.measurable d.nonneg e.nonneg e.integrable d.M d.mode z
    change (d.conv e).f z≤_ at hy
    rw [←reflected_conv_formula d e] at hy
    exact hy.trans ((d.conv eneg).domination hC Hneg y)
  have D:=density_domination_of_bound H
  rw [ModeDensity.conv_measure,hPd,hNe] at D
  exact D

end ReverseRogozin.Heterogeneous
#print axioms ReverseRogozin.Heterogeneous.alignment_of_levelModels

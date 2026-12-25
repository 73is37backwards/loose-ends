module

public import problems.steinerberger_distance_variance.lean.BallClassification
public import problems.steinerberger_distance_variance.lean.DiskComplete
public import problems.steinerberger_distance_variance.lean.ThreeComplete

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory ProbabilityTheory Metric Function DistanceVariance.AnnulusMoments BallReduction
open scoped ENNReal

theorem complex_disk_unitStrict : UnitBallStrict ℂ := by
  intro S hs hm h2 h0 hne
  have he : DiskSlice.areaMeasure=ballMeasure (E:=ℂ) := by
    unfold DiskSlice.areaMeasure ballMeasure; rw [show standardBall (E:=ℂ)=DiskSlice.B from rfl,DiskSlice.area]
  have hs2 : IntegrableOn (fun z:ℂ=>‖z‖^2) S DiskSlice.areaMeasure := by
    rw [he]; unfold IntegrableOn; rw [ballMeasure,Measure.restrict_smul]
    exact h2.smul_measure (ENNReal.inv_ne_top.mpr standardBall_nonzero)
  have hc : (∫ x in S,x ∂DiskSlice.areaMeasure)=0 := by
    rw [he,ballMeasure,Measure.restrict_smul,integral_smul_measure,h0,smul_zero]
  have hN : ¬ S =ᵐ[DiskSlice.areaMeasure] DiskSlice.B := by
    simpa only [he,ballMeasure,Measure.ae_ennreal_smul_measure_eq (ENNReal.inv_ne_zero.mpr (standardBall_finite (E:=ℂ))),show DiskSlice.B=standardBall from rfl] using hne
  have h1 : DiskSlice.areaMeasure S=1 := he ▸ ballMeasure_mass S hm
  have H := DiskSlice.planar_disk_strict S hs h1 hs2 hc hN
  rw [he] at H
  change varD (ballMeasure.restrict standardBall) < varD (ballMeasure.restrict S) at H
  rw [ballMeasure_law S hm,ballMeasure_law standardBall rfl] at H; exact H

theorem isometry_unitStrict {E F:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [FiniteDimensional ℝ F] (g:E ≃ₗᵢ[ℝ] F) (H:UnitBallStrict F) : UnitBallStrict E := by
  have he : MeasurableEmbedding g:=g.toMeasurableEquiv.measurableEmbedding
  have hB : g '' standardBall (E:=E)=standardBall := by simp [standardBall]
  have mass (S:Set E) : volume (g '' S)=volume S := by
    have H:=g.measurePreserving.measure_preimage_emb he (g '' S)
    simpa only [he.injective.preimage_image S] using H.symm
  have normvar (S:Set E) : normalizedDistanceVariance (g '' S)=normalizedDistanceVariance S := by
    have hp : MeasurePreserving g (cond volume S) (cond volume (g '' S)) := by
      refine ⟨he.measurable,?_⟩; rw [ProbabilityTheory.cond,ProbabilityTheory.cond,mass,Measure.map_smul _ he.measurable.aemeasurable,(g.measurePreserving.restrict_image_emb he S).map_eq]
    have K:=(hp.prod hp).variance_fun_comp (f:=fun p:F × F=>dist p.1 p.2) (by fun_prop)
    change _=normalizedDistanceVariance (g '' S) at K
    rw [←K]
    exact congrArg (fun f=>variance f ((cond volume S).prod (cond volume S))) (funext fun p=>g.dist_map _ _)
  intro S hs hm h2 h0 hne
  have hp:=g.measurePreserving.restrict_image_emb he S
  have Hm : volume (g '' S)=volume (standardBall (E:=F)) := by rw [mass,hm,←hB,mass]
  have H2 : IntegrableOn (fun y:F=>‖y‖^2) (g '' S) volume := by
    apply (hp.integrable_comp_emb he).mp; change Integrable (fun x:E=>‖g x‖^2) (volume.restrict S); simpa only [g.norm_map,IntegrableOn] using h2
  have H0 : (∫ y in g '' S,y)=0 := by
    rw [←hp.integral_comp he (fun y:F=>y)]
    change (∫ x in S,g.toLinearIsometry x)=0
    rw [g.toLinearIsometry.integral_comp_comm (fun x:E=>x),h0,map_zero]
  have Hn : ¬ g '' S =ᵐ[(volume:Measure F)] standardBall := by
    intro heq; rw [←hB] at heq
    have hpre:=g.measurePreserving.quasiMeasurePreserving.ae heq
    apply hne; filter_upwards [hpre] with x hx; simpa [g.injective.mem_set_image] using hx
  have h:=H (g '' S) (he.measurableSet_image' hs) Hm H2 H0 Hn
  rw [←hB,normvar,normvar] at h; exact h

theorem two_dimensional_unitStrict {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] (hd:Module.finrank ℝ E=2) : UnitBallStrict E := by
  let g:E ≃ₗᵢ[ℝ] ℂ:= (((stdOrthonormalBasis ℝ E).reindex (finCongr hd)).repr).trans Complex.orthonormalBasisOneI.repr.symm
  exact isometry_unitStrict g complex_disk_unitStrict

theorem low_dimensions_ball_classification {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] (hd:Module.finrank ℝ E=2 ∨ Module.finrank ℝ E=3) (v:ℝ) (hv:0<v) :
    ∃ r:ℝ, 0<r ∧ volume (ball (0:E) r) = ENNReal.ofReal v ∧
      IsLebesgueMinimizer (ball (0:E) r) ∧ ∀ S:Set E, volume S=ENNReal.ofReal v →
        (IsLebesgueMinimizer S ↔ ∃ z:E, S =ᵐ[(volume:Measure E)] ball z r) := by
  have : Nontrivial E:=Module.nontrivial_of_finrank_pos (R:=ℝ) (by omega)
  apply full_ball_classification _ v hv
  rcases hd with hd|hd
  · exact two_dimensional_unitStrict hd
  · exact three_dimensional_ball_strict hd

#print axioms complex_disk_unitStrict
#print axioms two_dimensional_unitStrict
#print axioms low_dimensions_ball_classification
end DistanceVariance

module

public import problems.steinerberger_distance_variance.lean.ThreeBallMoments
public import problems.steinerberger_distance_variance.lean.CoarseScaling

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory ProbabilityTheory Metric Function DistanceVariance.AnnulusMoments BallReduction
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]
def standardBall : Set E := ball 0 1
def ballMeasure : Measure E := ((volume:Measure E) (standardBall (E:=E)))⁻¹ • volume
lemma standardBall_nonzero : volume (standardBall (E:=E))≠0 := (measure_ball_pos _ _ zero_lt_one).ne'
lemma standardBall_finite : volume (standardBall (E:=E))≠⊤ := measure_ball_lt_top.ne
lemma standardBall_real_pos : 0<(volume:Measure E).real standardBall := unitvol_pos (volume:Measure E)
lemma ballMeasure_mass (S:Set E) (hm:volume S=volume (standardBall (E:=E))) : ballMeasure S=1 := by
  simp [ballMeasure,hm,ENNReal.inv_mul_cancel (standardBall_nonzero (E:=E)) (standardBall_finite (E:=E))]
lemma ballMeasure_law (S:Set E) (hm:volume S=volume (standardBall (E:=E))) :
    ballMeasure.restrict S=cond volume S := by simp [ProbabilityTheory.cond,ballMeasure,Measure.restrict_smul,hm]
lemma ballMeasure_int {F:E→ℝ} (S:Set E) : (∫ x in S,F x ∂ballMeasure)=(∫ x in S,F x)/volume.real (standardBall (E:=E)) := by
  rw [ballMeasure,Measure.restrict_smul,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv]; simp [Measure.real,div_eq_inv_mul]
lemma ballMeasure_potential (z:E) : potential (ballMeasure.restrict standardBall) z=ballPot3 z := ballMeasure_int _
lemma ballMeasure_mean : avgD (ballMeasure.restrict (standardBall (E:=E))) (ballMeasure.restrict standardBall) =
    (∫ x in standardBall (E:=E), ballPot3 x) / volume.real (standardBall (E:=E)) := by
  change (∫ x in standardBall,potential (ballMeasure.restrict standardBall) x ∂ballMeasure)=_
  simp_rw [ballMeasure_potential]; exact ballMeasure_int _
lemma ballMeasure_center : (∫ x in standardBall (E:=E),x ∂ballMeasure)=0 := by
  let g:=LinearIsometryEquiv.neg ℝ (E:=E)
  have H:=g.measurePreserving.setIntegral_preimage_emb g.toMeasurableEquiv.measurableEmbedding (fun z:E=>z) standardBall
  have hp : g ⁻¹' standardBall=standardBall:=by ext x; simp [standardBall,mem_ball]
  rw [hp] at H
  change (∫ x in standardBall, -x)=(∫ x in standardBall,(x:E)) at H
  rw [integral_neg] at H
  let z:E := ∫ x in standardBall (E:=E),x
  have H2 : (2:ℝ) • z=0 := by
    rw [two_smul]; calc
      z+z= -z+z := congrArg (fun w:E=>w+z) H.symm
      _ = 0 := neg_add_cancel _
  have hz : z=0 := (smul_eq_zero.mp H2).resolve_left (by norm_num)
  rw [ballMeasure,Measure.restrict_smul,integral_smul_measure]; change _ • z=0; rw [hz,smul_zero]
variable [Nontrivial E]
lemma ballMeasure_second (d:ℕ) (hd:Module.finrank ℝ E=d) (h:0<d) :
    (∫ x in standardBall (E:=E),‖x‖^2 ∂ballMeasure)=(d:ℝ)/(d+2) := by
  rw [ballMeasure_int,standardBall,radial_ball_integral (volume:Measure E) (fun s:ℝ=>s^2),hd]
  have e (x:ℝ) : x^(d-1)*x^2=x^(d+1) := by rw [←pow_add]; congr 1; omega
  have hn : (volume:Measure E).real (ball (0:E) 1) ≠ 0 := (standardBall_real_pos (E:=E)).ne'
  simp_rw [e]; rw [integral_pow]; simp; field_simp [hn]; ring

omit [Nontrivial E] in
lemma standardBallG_radial (e:E) (he:‖e‖=1) (x:E) :
    ballPot3 (Real.sqrt (‖x‖^2) • e)=potential (ballMeasure.restrict standardBall) x := by
  rw [ballMeasure_potential]; apply ballPot3_radial; simp [he,norm_smul,Real.sqrt_sq (norm_nonneg _)]

/-- Concavity of the actual normalized unit ball potential, without presupposing its mass is one. -/
theorem standardBallG_concave (e:E) (he:‖e‖=1)
    (hK:∀ y:E,ConcaveOn ℝ (Ici 0) (sphericalDistanceKernel y)) :
    ConcaveOn ℝ (Ici 0) (fun t=>ballPot3 (Real.sqrt t • e)) := by
  let B:=standardBall (E:=E)
  let μ:Measure E:=volume.restrict B
  have : IsFiniteMeasure μ:=⟨by simpa [μ,B,standardBall] using (measure_ball_lt_top (μ:=volume) (x:=(0:E)) (r:=1))⟩
  let σ:=(volume:Measure E).toSphere
  have : NeZero σ:=⟨Measure.toSphere_ne_zero _⟩
  have hσ : 0<σ.real univ:=measureReal_univ_pos
  have hB := standardBall_real_pos (E:=E)
  have ib : Integrable (fun z:E=>‖z‖) μ := (continuous_norm.continuousOn.integrableOn_compact (isCompact_closedBall (0:E) 1)).mono_set ball_subset_closedBall
  have ih (t:ℝ) : Integrable (fun y:E=>sphericalDistanceKernel y t) μ := by
    have H : Integrable (fun p:UnitSphere E × E=>dist (Real.sqrt t • (p.1:E)) p.2) (σ.prod μ) := by
      refine ((integrable_const (Real.sqrt t)).add (ib.comp_snd σ)).mono' (by fun_prop) (ae_of_all _ fun p=>?_)
      change ‖dist (Real.sqrt t • (p.1:E)) p.2‖≤Real.sqrt t+‖p.2‖
      simpa [dist_eq_norm,norm_smul,abs_of_nonneg (Real.sqrt_nonneg _)] using norm_sub_le (Real.sqrt t • (p.1:E)) p.2
    exact H.integral_prod_right
  have pos := mul_pos hσ hB
  have eq (t:ℝ) : (∫ y:E,sphericalDistanceKernel y t ∂μ)= (σ.real univ * volume.real (standardBall (E:=E)))*ballPot3 (Real.sqrt t • e) := by
    change (∫ y in ball (0:E) 1,sphericalDistanceKernel y t) = _; rw [angular_ball_average e he]; unfold ballPot3
    have hpos : (volume:Measure E).real (ball (0:E) 1)≠0:=hB.ne'
    unfold standardBall; field_simp [hpos]; ring
  refine ⟨convex_Ici _,?_⟩; intro t ht u hu α β hα hβ hab
  have H:=integral_mono (((ih t).const_mul α).add ((ih u).const_mul β)) (ih (α • t+β • u)) (fun y=>(hK y).2 ht hu hα hβ hab)
  change (∫ y:E, α*sphericalDistanceKernel y t + β*sphericalDistanceKernel y u ∂μ)≤_ at H
  rw [integral_add ((ih t).const_mul α) ((ih u).const_mul β),integral_const_mul,integral_const_mul,eq,eq,eq] at H
  apply (le_of_mul_le_mul_left _ pos); simp only [smul_eq_mul] at *; linarith only [H]

end DistanceVariance

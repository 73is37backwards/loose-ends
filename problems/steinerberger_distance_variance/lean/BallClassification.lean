module

public import problems.steinerberger_distance_variance.lean.UnitBallCore
public import problems.steinerberger_distance_variance.lean.LebesgueCompletion
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise

@[expose] public section

noncomputable section
namespace DistanceVariance
open Set MeasureTheory ProbabilityTheory Metric Function DistanceVariance.AnnulusMoments BallReduction
open scoped ENNReal Pointwise
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

/-- Normalized problem at one specified radius. No claim about balls of other radii
or noncentered competitors is assumed. -/
def UnitBallStrict (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] : Prop :=
  ∀ (S:Set E), MeasurableSet S → volume S=volume (standardBall (E:=E)) →
    IntegrableOn (fun x:E=>‖x‖^2) S volume → (∫ x in S,x)=0 →
    ¬ S =ᵐ[(volume:Measure E)] standardBall →
    normalizedDistanceVariance (standardBall (E:=E)) < normalizedDistanceVariance S

theorem normVariance_congr {S T:Set E} (h:S =ᵐ[(volume:Measure E)] T) :
    normalizedDistanceVariance S=normalizedDistanceVariance T := by
  simp only [normalizedDistanceVariance,ProbabilityTheory.cond,measure_congr h,Measure.restrict_congr_set h]
lemma translate_meas_preserving (S:Set E) (c:E) :
    MeasurePreserving (fun x:E=>x+c) (cond volume S) (cond volume (translateDomain S c)) := by
  have he:MeasurableEmbedding (fun x:E=>x+c):=(MeasurableEquiv.addRight c).measurableEmbedding
  have H := (measurePreserving_add_right (volume:Measure E) c).restrict_image_emb he S
  refine ⟨he.measurable,?_⟩
  rw [ProbabilityTheory.cond,ProbabilityTheory.cond,Measure.map_smul _ he.measurable.aemeasurable,translate_volume,H.map_eq]
  rfl
theorem normVariance_translate (S:Set E) (c:E) :
    normalizedDistanceVariance (translateDomain S c)=normalizedDistanceVariance S := by
  have H:=translate_meas_preserving S c
  have K:=(H.prod H).variance_fun_comp (f:=fun p:E × E=>dist p.1 p.2) (by fun_prop)
  change _=normalizedDistanceVariance (translateDomain S c) at K
  rw [←K]
  exact congrArg (fun f=>variance f ((cond volume S).prod (cond volume S))) (funext fun p=>dist_add_right _ _ _)

lemma finite_centering (S:Set E) (hS:MeasurableSet S) (hn:volume S≠0) (hf:volume S≠⊤)
    (hi:IntegrableOn (fun x:E=>‖x‖^2) S volume) :
    ∃ c:E, MeasurableSet (translateDomain S c) ∧ volume (translateDomain S c)=volume S ∧
      IntegrableOn (fun x:E=>‖x‖^2) (translateDomain S c) volume ∧
      (∫ x in translateDomain S c,x)=0 := by
  let μ:Measure E:=volume.restrict S
  have : IsFiniteMeasure μ:=⟨by simpa [μ] using hf.lt_top⟩
  let v:=volume.real S
  have hv : 0<v:=ENNReal.toReal_pos hn hf
  let z:E:=∫ x in S,x
  let c:E:= -(v⁻¹ • z)
  have he:MeasurableEmbedding (fun x:E=>x+c):=(MeasurableEquiv.addRight c).measurableEmbedding
  have H := (measurePreserving_add_right (volume:Measure E) c).restrict_image_emb he S
  have hL : MemLp (fun x:E=>x) 2 μ := (memLp_two_iff_integrable_sq_norm (by fun_prop)).mpr hi
  have h2 : Integrable (fun x:E=>‖x+c‖^2) μ := (memLp_two_iff_integrable_sq_norm (by fun_prop)).mp (hL.add (memLp_const c))
  refine ⟨c,translate_meas hS c,translate_volume S c,(H.integrable_comp_emb he (g:=fun x:E=>‖x‖^2)).mp h2,?_⟩
  have G:=H.integral_comp he (fun x:E=>x)
  change (∫ x:E,x+c ∂μ)=∫ x in translateDomain S c,x at G
  rw [←G,integral_add (hL.integrable (by norm_num)) (integrable_const c),integral_const]
  change z+ μ.real univ • c=0
  have m : μ.real univ=v:=by simp [μ,v,Measure.real]
  rw [m]; simp [c,smul_smul,hv.ne']

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma translation_ball (c x:E) (r:ℝ): translateDomain (ball x r) c=ball (x+c) r := by
  ext y; constructor
  · rintro ⟨z,hz,rfl⟩; simpa [mem_ball,dist_add_right] using hz
  · intro hy; refine ⟨y-c,?_,sub_add_cancel _ _⟩
    rw [mem_ball] at hy ⊢
    rw [←dist_add_right (y-c) x c,sub_add_cancel]; exact hy
omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
lemma translate_undo (S:Set E) (c:E): translateDomain (translateDomain S c) (-c)=S := by
  ext x; constructor
  · rintro ⟨_,⟨u,hu,rfl⟩,rfl⟩; simpa using hu
  · intro hx; exact ⟨x+c,⟨x,hx,rfl⟩,by simp⟩

/-- All positive input radii, arbitrary centers of mass, actual normalized variance.
The only alternative to strict inequality is equality almost everywhere with a ball
of precisely the comparison radius. -/
theorem arbitrary_ball_comparison (H:UnitBallStrict E) {r:ℝ} (hr:0<r)
    (S:Set E) (hS:MeasurableSet S) (hm:volume S=volume (ball (0:E) r))
    (h2:IntegrableOn (fun x:E=>‖x‖^2) S volume) :
    (∃ z:E, S =ᵐ[(volume:Measure E)] ball z r) ∨
      normalizedDistanceVariance (ball (0:E) r)<normalizedDistanceVariance S := by
  let U:=r⁻¹ • S
  have hi:=inv_pos.mpr hr
  have hR : r⁻¹ • ball (0:E) r=standardBall:=by
    rw [smul_ball hi.ne',smul_zero,Real.norm_of_nonneg hi.le,inv_mul_cancel₀ hr.ne']; rfl
  have hU : volume U=volume (standardBall (E:=E)) := (scaled_mass_eq hi hm).trans (congrArg volume hR)
  have hUn:=hU.trans_ne standardBall_nonzero; have hUf:=hU.trans_ne standardBall_finite
  have hu := scaled_integrable_on _ hi (hm.trans_ne (measure_ball_pos _ _ hr).ne') (hm.trans_ne measure_ball_lt_top.ne) h2
  obtain ⟨c,hC,hCv,hC2,hC0⟩:=finite_centering U (scaled_meas _ hi hS) hUn hUf hu
  by_cases heq : translateDomain U c =ᵐ[(volume:Measure E)] standardBall
  · left
    have H0:=translateDomain_ae_congr_haar (translateDomain U c) standardBall (-c) heq
    rw [translate_undo,standardBall,translation_ball,zero_add] at H0
    have HX:=scaled_ae r hr H0
    rw [show r • U = S from smul_inv_smul₀ hr.ne' S,smul_ball hr.ne',Real.norm_of_nonneg hr.le,mul_one] at HX
    exact ⟨_,HX⟩
  · right
    have hi0 := H _ hC (hCv.trans hU) hC2 hC0 heq
    rw [normVariance_translate,show U=r⁻¹ • S from rfl,normalized_variance_scale _ hi,←hR,normalized_variance_scale _ hi] at hi0
    exact lt_of_mul_lt_mul_left hi0 (sq_nonneg _)
theorem ball_variance_center (z:E) (r:ℝ) : normalizedDistanceVariance (ball z r)=normalizedDistanceVariance (ball (0:E) r) := by
  simpa only [translation_ball,zero_add] using normVariance_translate (ball (0:E) r) z
lemma ball_second_finite (z:E) (r:ℝ) : IntegrableOn (fun x:E=>‖x‖^2) (ball z r) volume :=
  ((continuous_norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall z r)).mono_set ball_subset_closedBall

variable [Nontrivial E]
theorem exists_radius_of_volume (v:ℝ) (hv:0<v) : ∃ r:ℝ, 0<r ∧ volume (ball (0:E) r) = ENNReal.ofReal v := by
  let w:=volume.real (standardBall (E:=E))
  have hw : 0<w:=standardBall_real_pos
  let r:=radius (Module.finrank ℝ E) (v/w)
  have hr : 0<r:=Real.rpow_pos_of_pos (div_pos hv hw) _
  refine ⟨r,hr,?_⟩
  rw [Measure.addHaar_ball_of_pos volume (0:E) hr,radius_pow _ (Module.finrank_pos (R:=ℝ)) (div_nonneg hv.le hw.le)]
  have he : volume (ball (0:E) 1) = ENNReal.ofReal w:= (ENNReal.ofReal_toReal standardBall_finite).symm
  rw [he,←ENNReal.ofReal_mul (div_nonneg hv.le hw.le),div_mul_cancel₀ _ hw.ne']

omit [Nontrivial E] in
theorem prescribed_ball_optimal (H:UnitBallStrict E) (z:E) {r:ℝ} (hr:0<r) :
    IsPrescribedVolumeMinimizer (ball z r) := by
  refine ⟨measurableSet_ball,(measure_ball_pos _ _ hr).ne',measure_ball_lt_top.ne,ball_second_finite z r,?_⟩
  intro T hm heq hi
  have hv : volume T=volume (ball (0:E) r):=heq.trans (Measure.addHaar_ball_center volume z r)
  rcases arbitrary_ball_comparison H hr T hm hv hi with ⟨c,hc⟩|lt
  · rw [normVariance_congr hc,ball_variance_center z r,ball_variance_center c r]
  · rw [ball_variance_center]; exact lt.le

/-- Literal completed Lebesgue measurable domains; arbitrary centers and fixed positive
radius; all competitors, even those with infinite second moment. -/
theorem lebesgue_ball_optimizer_iff (H:UnitBallStrict E) (S:Set E) {r:ℝ} (hr:0<r)
    (hm:volume S=volume (ball (0:E) r)) :
    IsLebesgueMinimizer S ↔ ∃ z:E, S =ᵐ[(volume:Measure E)] ball z r := by
  constructor
  · intro hs
    obtain ⟨T,ht,hST⟩ := hs.1
    have Hmin := (extended_minimizer_iff T).mp ((lebesgue_minimizer_iff_borel_rep S T ht hST).mp hs)
    have hT := (measure_congr hST).symm.trans hm
    rcases arbitrary_ball_comparison H hr T ht hT Hmin.2.2.2.1 with ⟨z,hz⟩|Hlt
    · exact ⟨z,hST.trans hz⟩
    · have hnot := Hmin.2.2.2.2 (ball (0:E) r) measurableSet_ball hT.symm (ball_second_finite _ _)
      exact False.elim (not_lt_of_ge hnot Hlt)
  · rintro ⟨z,hz⟩; exact (lebesgue_minimizer_iff_borel_rep S (ball z r) measurableSet_ball hz).mpr
      ((extended_minimizer_iff _).mpr (prescribed_ball_optimal H z hr))

/-- The minimizers at every prescribed finite positive Lebesgue volume are exactly the
balls of the unique corresponding size, modulo arbitrary null modifications. -/
theorem full_ball_classification (H:UnitBallStrict E) (v:ℝ) (hv:0<v) :
    ∃ r:ℝ, 0<r ∧ volume (ball (0:E) r) = ENNReal.ofReal v ∧
      IsLebesgueMinimizer (ball (0:E) r) ∧ ∀ S:Set E, volume S=ENNReal.ofReal v →
        (IsLebesgueMinimizer S ↔ ∃ z:E, S =ᵐ[(volume:Measure E)] ball z r) := by
  obtain ⟨r,hr,hm⟩ := exists_radius_of_volume (E:=E) v hv
  exact ⟨r,hr,hm,(lebesgue_ball_optimizer_iff H _ hr rfl).mpr ⟨0,by rfl⟩,fun S hS=>lebesgue_ball_optimizer_iff H S hr (hS.trans hm.symm)⟩

#print axioms arbitrary_ball_comparison
#print axioms full_ball_classification
end DistanceVariance

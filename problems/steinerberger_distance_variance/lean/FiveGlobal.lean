module

public import problems.steinerberger_distance_variance.lean.SteinerbergerFullShape
public import problems.steinerberger_distance_variance.lean.FiveRatioObjective

@[expose] public section

noncomputable section
namespace DistanceVariance.FiveRatio
open Set MeasureTheory Metric Function DistanceVariance.AnnulusMoments ProbabilityTheory
open scoped ENNReal Pointwise
abbrev E := EuclideanSpace ℝ (Fin 5)
def outer (q:ℝ) : ℝ := (Q q)^(-(1:ℝ)/5)
def canon (q:ℝ) : Set E := outer q • (band q 1)
lemma outer_pos {q:ℝ} (hq:0≤q) (h1:q<1) : 0<outer q :=
  Real.rpow_pos_of_pos (posQ hq h1) _
lemma outer_sq {q:ℝ} (hq:0≤q) (h1:q<1) : (outer q)^2=(Q q)^(-(2:ℝ)/5) := by
  rw [outer,←Real.rpow_mul_natCast (posQ hq h1).le]; norm_num
lemma outer_fifth {q:ℝ} (hq:0≤q) (h1:q<1) : (outer q)^5=(Q q)⁻¹ := by
  rw [outer,←Real.rpow_mul_natCast (posQ hq h1).le]
  norm_num [Real.rpow_neg_one]
lemma canon_eq_band {q:ℝ} (hq:0≤q) (h1:q<1) :
    canon q=band ((outer q)*q) (outer q) := by
  simpa [canon] using homothety_natural_band (E:=E) (outer_pos hq h1) hq zero_le_one
lemma canon_mass {q:ℝ} (hq:0≤q) (h1:q<1) :
    volume (canon q) = volume (closedBall (0:E) 1) := by
  rw [canon_eq_band hq h1,← band_zero_eq_ball]
  apply (ENNReal.toReal_eq_toReal_iff' (band_compact _ _).measure_ne_top (band_compact _ _).measure_ne_top).mp
  change (volume:Measure E).real (band _ _)=(volume:Measure E).real (band _ _)
  have ho:=outer_pos hq h1
  rw [band_mass volume _ _ (mul_nonneg ho.le hq) (by nlinarith [mul_le_mul_of_nonneg_left h1.le ho.le]),
    band_mass volume 0 1 le_rfl zero_le_one]
  rw [show dimension E=5 from finrank_euclideanSpace_fin, mul_pow,outer_fifth hq h1]
  have hQ:0<Q q:=posQ hq h1
  norm_num; unfold Q at *; field_simp
lemma canon_var {q:ℝ} (hq:0<q) (h1:q<1)
    (hV:normalizedDistanceVariance (band (E:=E) q 1)=baseVar q) :
    normalizedDistanceVariance (canon q) = objective q := by
  rw [canon,normalized_variance_scale _ (outer_pos hq.le h1),outer_sq hq.le h1,hV]; rfl

lemma translated_normalized_variance (S:Set E) (z:E) :
    normalizedDistanceVariance (translateDomain S z)=normalizedDistanceVariance S := by
  have he:MeasurableEmbedding (fun x:E=>x+z):=(MeasurableEquiv.addRight z).measurableEmbedding
  have hp0:MeasurePreserving (fun x:E=>x+z) (volume.restrict S) (volume.restrict (translateDomain S z)):=
    (measurePreserving_add_right (volume:Measure E) z).restrict_image_emb he S
  have hp:MeasurePreserving (fun x:E=>x+z) (cond volume S) (cond volume (translateDomain S z)):= by
    refine ⟨he.measurable,?_⟩
    rw [ProbabilityTheory.cond,ProbabilityTheory.cond,Measure.map_smul _ he.measurable.aemeasurable,hp0.map_eq,translate_volume]
  have H := (hp.prod hp).variance_fun_comp (f:=fun w:E×E=>dist w.1 w.2) (by fun_prop)
  change variance (fun w : E × E => dist (w.1+z) (w.2+z)) _ = normalizedDistanceVariance (translateDomain S z) at H
  rw [←H]
  apply congrArg (fun f => variance f ((ProbabilityTheory.cond volume S).prod (ProbabilityTheory.cond volume S)))
  funext w; exact dist_add_right _ _ _

/-- Assembly for d=5: the only input is the stated, pointwise identity for the actual
unscaled shell variance. The result gives one universal, algebraically isolated
inner/outer radius ratio, shared by every global optimizer at every volume. -/
theorem global_of_base (identity:∀ q:ℝ,0<q → q<1 →
    normalizedDistanceVariance (band (E:=E) q 1)=baseVar q) :
    ∃ r : ℝ, 2293197770759/10000000000000<r ∧ r<2293197770760/10000000000000 ∧ D r=0 ∧
    ∀ S:Set E, IsLebesgueMinimizer S → ∃ z:E,∃ R:ℝ,0<R ∧
      translateDomain S z =ᵐ[volume] band (R*r) R := by
  obtain ⟨r,rl,rh,H,Hopt⟩:=objective_unique
  have r0:0<r := (by norm_num : (0:ℝ)<2293197770759/10000000000000).trans rl
  have r1:r<1 := rh.trans (by norm_num)
  refine ⟨r,rl,rh,H,?_⟩
  intro S hS
  obtain ⟨z,a,b,ha,hab,hB,_⟩:=(steinerberger_annulus_unconditional 5 (by decide) 1 zero_lt_one).2 S hS
  set R:=Real.sqrt b
  set A:=Real.sqrt a
  have hpR:0<R:=Real.sqrt_pos.mpr (ha.trans hab)
  have hpA:0<A:=Real.sqrt_pos.mpr ha
  have hAR:A<R:=Real.sqrt_lt_sqrt ha.le hab
  let q:=A/R
  have q0:0<q:=div_pos hpA hpR
  have q1:q<1:=(div_lt_one hpR).mpr hAR
  have hB':translateDomain S z =ᵐ[volume] band A R := by
    rw [band_eq_sq A R hpA.le hpR.le,show A^2=a from Real.sq_sqrt ha.le,
      show R^2=b from Real.sq_sqrt (ha.trans hab).le]; exact hB
  have hqA:R*q=A:=by dsimp [q]; field_simp
  have ho:=outer_pos q0.le q1
  let k:=R/(outer q)
  have hk:0<k:=div_pos hpR ho
  have hRS:k • canon q=band A R := by
    rw [canon,smul_smul,show k*outer q=R by dsimp [k]; field_simp,homothety_natural_band hpR q0.le zero_le_one,hqA,mul_one]
  let T:=k • canon r
  have hmass:volume T=volume S := calc
    volume T=volume (k • canon q) := scaled_mass_eq hk ((canon_mass r0.le r1).trans (canon_mass q0.le q1).symm)
    _=volume S := hRS ▸ (measure_congr hB').symm.trans (translate_volume S z)
  have hT:T=band (k*(outer r*r)) (k*outer r):=by
    simp only [T,canon_eq_band r0.le r1,homothety_natural_band hk (mul_nonneg (outer_pos r0.le r1).le r0.le) (outer_pos r0.le r1).le]
  have hVT := hS.2.2.2 T (by rw [hT]; exact (band_closed _ _).measurableSet.nullMeasurableSet) hmass
  have hTfin:extendedNormalizedVariance T<⊤ := (finite_extended_iff (hmass ▸ hS.2.1) (hmass ▸ hS.2.2.1)).mpr
    (by rw [hT]; exact band_integrable volume _ _ 2)
  have hVN:normalizedDistanceVariance S≤normalizedDistanceVariance T := ENNReal.toReal_mono hTfin.ne hVT
  have haev:normalizedDistanceVariance S=normalizedDistanceVariance (band (E:=E) A R):=by
    rw [←translated_normalized_variance S z]
    exact congrArg ENNReal.toReal (ext_variance_congr hB')
  rw [haev,←hRS,normalized_variance_scale _ hk,canon_var q0 q1 (identity q q0 q1)] at hVN
  change _ ≤ normalizedDistanceVariance (k • canon r) at hVN
  rw [normalized_variance_scale _ hk,canon_var r0 r1 (identity r r0 r1)] at hVN
  have eq:q=r := by
    by_contra hne
    exact (not_lt_of_ge hVN) (mul_lt_mul_of_pos_left (Hopt q q0.le q1 hne) (sq_pos_of_pos hk))
  exact ⟨z,R,hpR,by rwa [←eq,hqA]⟩

end DistanceVariance.FiveRatio
#print axioms DistanceVariance.FiveRatio.global_of_base

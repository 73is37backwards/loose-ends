module

public import problems.steinerberger_distance_variance.lean.CavityPerturbation

@[expose] public section

noncomputable section
namespace DistanceVariance.Cavity
open Set MeasureTheory Metric Function DistanceVariance.AnnulusMoments ProbabilityTheory Filter
open scoped ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

def ballLaw (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] : Measure E := ProbabilityTheory.cond volume (closedBall (0:E) 1)
def ballPot (x:E) : ℝ := ∫ y:E,dist x y ∂ballLaw E
def ballMean (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [FiniteDimensional ℝ E] : ℝ := ∫ x:E,ballPot x ∂ballLaw E

omit [Nontrivial E] in
lemma unit_closed_volume_ne : (volume:Measure E) (closedBall 0 1)≠0 :=
  (lt_of_lt_of_le (isOpen_ball.measure_pos (volume:Measure E) (nonempty_ball.mpr zero_lt_one))
    (measure_mono ball_subset_closedBall)).ne'

omit [Nontrivial E] in
instance : IsProbabilityMeasure (ballLaw E) :=
  cond_isProbabilityMeasure_of_finite unit_closed_volume_ne (isCompact_closedBall (0:E) 1).measure_ne_top

omit [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
private lemma B_eq : closedBall (0:E) 1 = radialBand 0 1 := by
  rw [← band_zero_eq_ball,band_eq_sq (0:ℝ) 1 le_rfl zero_le_one]
  norm_num [radialBand]

omit [Nontrivial E] in
private lemma ballPot_int (x:E) : Integrable (fun y:E=>dist x y) (ballLaw E) := by
  have H := (show Continuous (fun y:E=>dist x y) by fun_prop).continuousOn.integrableOn_compact
    (μ:=(volume:Measure E)) (isCompact_closedBall (0:E) 1)
  exact H.smul_measure (ENNReal.inv_ne_top.mpr unit_closed_volume_ne)

omit [Nontrivial E] in
lemma ballPot_radial : IsRadial (ballPot (E:=E)) := by
  intro x y heq
  unfold ballPot ballLaw ProbabilityTheory.cond
  rw [B_eq]
  simp only [integral_smul_measure,smul_eq_mul]
  exact congrArg _ (shellPot_radial 0 1 heq)

omit [Nontrivial E] in
lemma ballPot_lip (x y:E) : |ballPot x-ballPot y|≤dist x y := by
  unfold ballPot; rw [← integral_sub (ballPot_int x) (ballPot_int y)]
  calc
    _ ≤ ∫ z:E, |dist x z-dist y z| ∂ballLaw E := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=ballLaw E) (fun z=>dist x z-dist y z)
    _ ≤ ∫ _:E,dist x y ∂ballLaw E := integral_mono ((ballPot_int x).sub (ballPot_int y)).abs (integrable_const _)
      (fun z=>abs_dist_sub_le _ _ _)
    _ = _ := by simp

omit [Nontrivial E] in
private lemma centered_cond_band {r R:ℝ} (hr:0≤r) (hR:0≤R) :
    (∫x:E,x ∂ProbabilityTheory.cond volume (band (E:=E) r R))=0 := by
  rw [band_eq_sq r R hr hR]
  change (∫ x:E,x ∂ProbabilityTheory.cond volume (radialBand (r^2) (R^2)))=0
  simp [ProbabilityTheory.cond,band_center]

private lemma equal_mass {r R:ℝ} (hr:0≤r) (hR:R=radius (dimension E) (1+r^(dimension E))) :
    volume (band (E:=E) r R) = volume (closedBall (0:E) 1) := by
  let d:=dimension E
  have hd:0<d:=Module.finrank_pos
  have hA : band (E:=E) r R=shell 1 (r^d) := by
    change band r R=band (radius d (r^d)) (radius d (r^d+1))
    rw [pow_radius d hd hr,hR,add_comm]
  have hB : closedBall (0:E) 1=shell 1 0 := by
    rw [shell,radius_zero _ hd,zero_add]; simpa [radius] using (band_zero_eq_ball (E:=E) 1).symm
  rw [hA,hB,shell_mass_eq volume _ _ zero_lt_one (pow_nonneg hr d),shell_mass_eq volume _ _ zero_lt_one le_rfl]

/-- At the unit ball an explicit strict inequality between the mean and its potential at
the center and boundary suffices for an actual equal-volume annulus to beat the ball. -/
theorem cavity_of_potential_gap (e:E) (he:‖e‖=1)
    (gap : 1<2*ballMean E*(ballPot e-ballPot (0:E))) :
    ∃ r : ℝ, 0<r ∧ normalizedDistanceVariance
      (band (E:=E) r (radius (dimension E) (1+r^(dimension E)))) <
      normalizedDistanceVariance (closedBall (0:E) 1) := by
  let d:=dimension E
  have hd : 0<d := Module.finrank_pos
  let R : ℝ→ℝ := fun r => radius d (1+r^d)
  have Rc : Continuous R := by
    unfold R radius
    exact (continuous_const.add (continuous_id.pow d)).rpow_const (fun _=>Or.inr (by positivity))
  have Rz : R 0=1 := by simp [R,radius,zero_pow hd.ne']
  let F : ℝ→ℝ := fun r=> (R r)^2-2*ballMean E*(ballPot e-ballPot (0:E)-(R r-1)-r-4*r^d)
  have Fc : Continuous F := by dsimp [F]; fun_prop
  have Fz : F 0<0 := by simp [F,Rz,zero_pow hd.ne']; linarith only [gap]
  have hF : ∀ᶠ r in 𝓝 (0:ℝ), F r<0 := Fc.continuousAt.eventually_lt continuousAt_const Fz
  have hR : ∀ᶠ r in 𝓝 (0:ℝ), R r<2 := Rc.continuousAt.eventually_lt continuousAt_const (by rw [Rz]; norm_num)
  have hBoth : ∀ᶠ r in 𝓝[>] (0:ℝ), F r<0 ∧ R r<2 ∧ r<1 ∧ 0<r :=
    ((hF.and (hR.and (gt_mem_nhds (zero_lt_one: (0:ℝ)<1)))).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin |>.mono
      (fun _ h=>⟨h.1.1,h.1.2.1,h.1.2.2,h.2⟩)
  obtain ⟨r,hFr,hR2,hr1,hr⟩ := hBoth.exists
  have hR1 : 1≤R r := by
    have H := radius_strictMono d hd (show (0:ℝ)≤1 from zero_le_one)
      (show 0≤1+r^d from by positivity) (show 1<1+r^d from by linarith [pow_pos hr d])
    simpa [R,radius] using H.le
  let B:=closedBall (0:E) 1
  let C:=closedBall (0:E) 2
  let A:=band (E:=E) r (R r)
  let c:ℝ≥0∞ := (volume B)⁻¹
  let μ:Measure E := c • volume.restrict C
  have hV : volume B ≠ 0 := unit_closed_volume_ne
  have hFV : volume B ≠ ⊤ := (isCompact_closedBall (0:E) 1).measure_ne_top
  have hcf:c≠⊤ := ENNReal.inv_ne_top.mpr hV
  have : IsFiniteMeasure ((volume:Measure E).restrict C) := ⟨by
    simp only [Measure.restrict_apply_univ]; exact (isCompact_closedBall (0:E) 2).measure_lt_top⟩
  have : IsFiniteMeasure μ := ⟨by
    change (c • volume.restrict C) univ < ⊤
    rw [smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top hcf.lt_top (measure_lt_top _ _)⟩
  have hi (k:ℕ) : Integrable (fun x:E=>‖x‖^k) μ :=
    ((show Continuous (fun x:E=>‖x‖^k) by fun_prop).continuousOn.integrableOn_compact
      (μ:=(volume:Measure E)) (isCompact_closedBall (0:E) 2)).smul_measure hcf
  have hn : Integrable (fun x:E=>‖x‖) μ := by simpa using hi 1
  have Ams : MeasurableSet A := (band_closed _ _).measurableSet
  have Bms : MeasurableSet B := measurableSet_closedBall
  have boxA (x:E) (hx:x∈A) : ‖x‖≤2 := hx.2.trans hR2.le
  have boxB (x:E) (hx:x∈B) : ‖x‖≤2 := by
    have : ‖x‖≤1 := mem_closedBall_zero_iff.mp hx
    linarith
  have AS:A⊆C := fun x hx=>mem_closedBall_zero_iff.mpr (boxA x hx)
  have BS:B⊆C := fun x hx=>mem_closedBall_zero_iff.mpr (boxB x hx)
  have massEq : volume A=volume B := equal_mass hr.le rfl
  have cut {S:Set E} (hS:S⊆C) : μ.restrict S=c • volume.restrict S := by
    rw [show μ=c • volume.restrict C from rfl, Measure.restrict_smul,Measure.restrict_restrict_of_subset hS]
  have ρA : μ.restrict A=ProbabilityTheory.cond volume A := by rw [cut AS,ProbabilityTheory.cond,massEq]
  have ρB : μ.restrict B=ballLaw E := cut BS
  have aMass:μ A=1 := by
    have : IsProbabilityMeasure (ProbabilityTheory.cond (volume:Measure E) A) :=
      cond_isProbabilityMeasure_of_finite (massEq ▸ hV) (massEq ▸ hFV)
    rw [← Measure.restrict_apply_univ,ρA,measure_univ]
  have bMass:μ B=1 := by rw [← Measure.restrict_apply_univ,ρB,measure_univ]
  have hI : B\A=ball (0:E) r := by
    ext x; change (x∈closedBall (0:E) 1 ∧ ¬(r≤‖x‖ ∧ ‖x‖≤R r)) ↔ x∈ball 0 r
    rw [mem_closedBall_zero_iff,mem_ball_zero_iff]
    constructor
    · rintro ⟨hx,hh⟩; exact lt_of_not_ge (fun h=>hh ⟨h,hx.trans hR1⟩)
    · intro hx; exact ⟨hx.le.trans hr1.le,fun h=>hx.not_ge h.1⟩
  have hIt : μ.real (B\A)=r^d := by
    rw [measureReal_def,← Measure.restrict_apply_univ,cut (sdiff_subset.trans BS),
      smul_apply,smul_eq_mul,Measure.restrict_apply_univ,hI]
    rw [Measure.addHaar_ball_of_pos _ _ hr]
    change (c*(ENNReal.ofReal (r^d)*volume (ball (0:E) 1))).toReal=r^d
    rw [← Measure.addHaar_closedBall_eq_addHaar_ball (volume:Measure E) (0:E) 1]
    change ((volume B)⁻¹*(ENNReal.ofReal (r^d)*volume B)).toReal=r^d
    rw [mul_left_comm,ENNReal.inv_mul_cancel hV hFV,mul_one,ENNReal.toReal_ofReal (pow_nonneg hr.le _)]
  have hHt : μ.real (A\B)=r^d := by
    have h1 := measureReal_sdiff_add_inter (μ:=μ) (s:=A) Bms
    have h2 := measureReal_sdiff_add_inter (μ:=μ) (s:=B) Ams
    rw [inter_comm B A,hIt] at h2
    have h3 : μ.real A=μ.real B := congrArg ENNReal.toReal (aMass.trans bMass.symm)
    linarith only [h1,h2,h3]
  have pB (x:E) : pot μ B x=ballPot x := by unfold pot ballPot; rw [ρB]
  have b : pairDistance μ B B=ballMean E := by unfold pairDistance ballMean ballPot; rw [ρB]
  have lB (x:E) (hx:x∈A\B) : ballPot e-(R r-1)≤pot μ B x := by
    rw [pB]
    have hn1 : 1 ≤ ‖x‖ := le_of_lt (lt_of_not_ge (fun h=>hx.2 (mem_closedBall_zero_iff.mpr h)))
    have hnR : ‖x‖≤R r := hx.1.2
    have rad : ballPot x=ballPot (‖x‖ • e) := ballPot_radial (by simp [norm_smul,he])
    have H := (le_abs_self _).trans (ballPot_lip e (‖x‖ • e))
    have dist' : dist e (‖x‖ • e)=‖x‖-1 := by
      conv_lhs => lhs; rw [← one_smul ℝ e]
      simp only [dist_eq_norm,← sub_smul,norm_smul,Real.norm_eq_abs,he,mul_one,abs_of_nonpos (sub_nonpos.mpr hn1)]
      ring
    rw [rad]; rw [dist'] at H; linarith only [H,hnR]
  have uB (x:E) (hx:x∈B\A) : pot μ B x≤ballPot (0:E)+r := by
    rw [pB]
    have H := (le_abs_self _).trans (ballPot_lip x (0:E))
    rw [dist_zero_right] at H
    have xx : ‖x‖<r := mem_ball_zero_iff.mp (hI ▸ hx)
    linarith
  have ca : ∫x in A,x ∂μ =0 := by rw [ρA]; exact centered_cond_band hr.le (zero_le_one.trans hR1)
  have cb : ∫x in B,x ∂μ =0 := by
    rw [ρB]; unfold ballLaw; rw [← band_zero_eq_ball]; exact centered_cond_band le_rfl zero_le_one
  have H := finite_exchange μ (hi 2) hn A B Ams Bms aMass bMass ca cb (r^d) (R r)
    (ballPot e-(R r-1)) (ballPot (0:E)+r) hHt hIt boxA boxB
    (fun x hx=>sq_le_sq₀ (norm_nonneg x) (zero_le_one.trans hR1) |>.mpr hx.1.2) lB uB
  rw [ρA,ρB,b] at H
  refine ⟨r,hr,?_⟩
  change normalizedDistanceVariance A < normalizedDistanceVariance B
  change normalizedDistanceVariance A-normalizedDistanceVariance B ≤ _ at H
  have H' : normalizedDistanceVariance A-normalizedDistanceVariance B ≤ 2*r^d*F r := by
    apply H.trans_eq; dsimp [F]; ring
  exact sub_neg.mp (H'.trans_lt (mul_neg_of_pos_of_neg (by positivity) hFr))

end DistanceVariance.Cavity
#print axioms DistanceVariance.Cavity.cavity_of_potential_gap

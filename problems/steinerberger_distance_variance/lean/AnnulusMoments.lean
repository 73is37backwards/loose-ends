module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DistanceVariance.AnnulusMoments
open Set MeasureTheory MeasureTheory.Measure Metric
open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
variable (μ : Measure E) [μ.IsAddHaarMeasure]

abbrev dimension (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : ℕ := Module.finrank ℝ E
def unitvol := μ.real (ball (0:E) 1)
def band (a b : ℝ) : Set E := {x | a ≤ ‖x‖ ∧ ‖x‖ ≤ b}

omit [BorelSpace E] [Nontrivial E] in
theorem unitvol_pos : 0 < unitvol μ := ENNReal.toReal_pos
  (measure_ball_pos μ 0 zero_lt_one).ne' measure_ball_lt_top.ne

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem band_closed (a b : ℝ) : IsClosed (band (E:=E) a b) := by
  rw [band,Set.ofPred_and]
  exact (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem band_compact (a b : ℝ) : IsCompact (band (E:=E) a b) :=
  (isCompact_closedBall (0:E) b).of_isClosed_subset (band_closed a b)
    (fun x hx ↦ by simpa [mem_closedBall,dist_zero_right] using hx.2)

omit [Nontrivial E] in
theorem band_integrable (a b : ℝ) (k : ℕ) :
    IntegrableOn (fun x : E ↦ ‖x‖^k) (band a b) μ :=
  (show Continuous (fun x : E ↦ ‖x‖^k) by fun_prop).continuousOn.integrableOn_compact (band_compact a b)

theorem band_power_integral (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (k : ℕ) :
    (∫ x in band a b, ‖x‖^k ∂μ) =
      (dimension E : ℝ) * unitvol μ *
        ((b^(dimension E+k)-a^(dimension E+k)) / (dimension E+k : ℝ)) := by
  have hd : 0 < dimension E := Module.finrank_pos
  let f : ℝ → ℝ := (Icc a b).indicator (fun t ↦ t^k)
  have Ef : (band a b).indicator (fun x : E ↦ ‖x‖^k) = fun x ↦ f ‖x‖ := by
    funext x
    by_cases hx : x ∈ band (E:=E) a b
    · have h : ‖x‖ ∈ Icc a b := hx
      simp [f, indicator_of_mem hx,indicator_of_mem h]
    · have h : ‖x‖ ∉ Icc a b := hx
      simp [f, indicator_of_notMem hx, indicator_of_notMem h]
  rw [← integral_indicator (band_closed (E:=E) a b).measurableSet,Ef,integral_fun_norm_addHaar μ f]
  simp only [nsmul_eq_mul,smul_eq_mul]
  have H : (∫ t in Ioi (0:ℝ), t^(dimension E-1)*f t) =
      (∫ t in Ioc a b, t^(dimension E-1+k)) := by
    have H₁ : Set.EqOn (fun t : ℝ ↦ t^(dimension E-1)*f t)
        ((Icc a b).indicator (fun t : ℝ ↦ t^(dimension E-1+k))) (Ioi 0) := by
      intro t _
      by_cases ht : t ∈ Icc a b <;> simp [f,ht,pow_add]
    rw [setIntegral_congr_fun measurableSet_Ioi H₁,setIntegral_indicator measurableSet_Icc]
    have H₂ : Icc a b ∩ Ioi 0 = Ioc a b ∨ Icc a b ∩ Ioi 0 = Icc a b := by
      by_cases h : a = 0
      · left; subst a
        ext t; change (0≤t ∧ t≤b) ∧ 0<t ↔ 0<t ∧ t≤b
        constructor
        · intro ht; exact ⟨ht.2,ht.1.2⟩
        · intro ht; exact ⟨⟨ht.1.le,ht.2⟩,ht.1⟩
      · right
        apply inter_eq_left.mpr
        exact fun t ht ↦ (lt_of_le_of_ne ha (Ne.symm h)).trans_le ht.1
    rw [inter_comm (Ioi 0)]
    rcases H₂ with h | h
    · rw [h]
    · rw [h,integral_Icc_eq_integral_Ioc]
  rw [H,← intervalIntegral.integral_of_le hab,integral_pow]
  have hdk : dimension E - 1 + k + 1 = dimension E + k := by omega
  rw [hdk]
  have he : (↑(dimension E-1+k) : ℝ)+1 = (dimension E : ℝ)+(k:ℝ) := by exact_mod_cast hdk
  rw [he]
  unfold unitvol
  ring

theorem band_mass (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    μ.real (band (E:=E) a b) = unitvol μ * (b^dimension E-a^dimension E) := by
  have hd : 0 < (dimension E : ℝ) := by exact_mod_cast (Module.finrank_pos : 0 < dimension E)
  have H := band_power_integral μ a b ha hab 0
  simp only [pow_zero,integral_const,smul_eq_mul,mul_one,Nat.cast_zero,add_zero] at H
  rw [measureReal_def,restrict_apply_univ,← measureReal_def] at H
  rw [H]
  field_simp [hd.ne']

theorem band_second (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ x in band a b, ‖x‖^2 ∂μ) =
      unitvol μ * ((dimension E : ℝ)/(dimension E+2)) *
        (b^(dimension E+2)-a^(dimension E+2)) := by
  rw [band_power_integral μ a b ha hab 2]; norm_num; ring


/-- Parameterization by the inner d-th power, for fixed positive difference w of d-th powers. -/
def radius (d : ℕ) (s : ℝ) : ℝ := s ^ ((d:ℝ)⁻¹)

theorem radius_nonneg (d : ℕ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ radius d s :=
  Real.rpow_nonneg hs _

theorem radius_strictMono (d : ℕ) (hd : 0 < d) : StrictMonoOn (radius d) (Ici 0) := by
  intro s hs t _ h
  exact Real.rpow_lt_rpow hs h (inv_pos.mpr (by exact_mod_cast hd))

theorem radius_pow (d : ℕ) (hd : 0 < d) {s : ℝ} (hs : 0 ≤ s) : radius d s ^ d = s := by
  have H : (d:ℝ) ≠ 0 := by positivity
  rw [radius,← Real.rpow_mul_natCast hs,inv_mul_cancel₀ H,Real.rpow_one]

theorem pow_radius (d : ℕ) (hd : 0 < d) {a : ℝ} (ha : 0 ≤ a) : radius d (a^d) = a := by
  have H : (d:ℝ) ≠ 0 := by positivity
  rw [radius,← Real.rpow_natCast_mul ha,mul_inv_cancel₀ H,Real.rpow_one]

def profile (d : ℕ) (w : ℝ) (s : ℝ) : ℝ :=
  (s+w)^(((d:ℝ)+2)/(d:ℝ)) - s^(((d:ℝ)+2)/(d:ℝ))

theorem profile_continuous (d : ℕ) (hd : 0 < d) (w : ℝ) : Continuous (profile d w) := by
  have H : 0 < (d:ℝ) := by exact_mod_cast hd
  exact ((Real.continuous_rpow_const (by positivity)).comp (continuous_id.add continuous_const)).sub
    (Real.continuous_rpow_const (by positivity))

theorem profile_strictMono (d : ℕ) (hd : 0 < d) (w : ℝ) (hw : 0 < w) :
    StrictMonoOn (profile d w) (Ici 0) := by
  have H : 0 < (d:ℝ) := by exact_mod_cast hd
  let p := ((d:ℝ)+2)/(d:ℝ)
  have hp : 1 < p := by dsimp [p]; rw [lt_div_iff₀ H]; linarith
  apply strictMonoOn_of_deriv_pos (convex_Ici 0) (profile_continuous d hd w).continuousOn
  intro s hs
  rw [interior_Ici] at hs
  change 0<s at hs
  have hsw : 0 < s+w := by linarith
  have q1 := (Real.hasDerivAt_rpow_const (x:=s+w) (p:=p) (Or.inl hsw.ne')).comp s
    ((hasDerivAt_id s).add_const w)
  have q2 := Real.hasDerivAt_rpow_const (x:=s) (p:=p) (Or.inl hs.ne')
  have q : HasDerivAt (profile d w) (p*(s+w)^(p-1)-p*s^(p-1)) s := by
    convert q1.sub q2 using 1
    · rfl
    · simp [p]
  rw [q.deriv]
  exact sub_pos.mpr (mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hs.le (by linarith) (by linarith : 0<p-1)) (by linarith))

theorem radius_extra_pow (d : ℕ) (_hd : 0 < d) {s : ℝ} (hs : 0 ≤ s) :
    radius d s ^ (d+2) = s ^ (((d:ℝ)+2)/(d:ℝ)) := by
  rw [radius, ← Real.rpow_mul_natCast hs, Nat.cast_add]
  congr 1
  norm_num
  ring

def shell (w s : ℝ) : Set E := band (radius (dimension E) s) (radius (dimension E) (s+w))
def momentProfile (w s : ℝ) : ℝ :=
  unitvol μ * ((dimension E : ℝ)/(dimension E+2)) * profile (dimension E) w s

theorem shell_mass (w s : ℝ) (hw : 0 < w) (hs : 0 ≤ s) :
    μ.real (shell (E:=E) w s) = unitvol μ * w := by
  have hd : 0 < dimension E := Module.finrank_pos
  have h2 : (radius (dimension E) s) ≤ radius (dimension E) (s+w) :=
    ((radius_strictMono _ hd) hs (show s+w∈Ici 0 from by change 0≤s+w; linarith) (by linarith)).le
  rw [shell,band_mass μ _ _ (radius_nonneg _ hs) h2,
    radius_pow _ hd hs,radius_pow _ hd (by linarith : 0≤s+w)]
  ring

theorem shell_second (w s : ℝ) (hw : 0 < w) (hs : 0 ≤ s) :
    (∫ x in shell w s, ‖x‖^2 ∂μ) = momentProfile μ w s := by
  have hd : 0 < dimension E := Module.finrank_pos
  have h2 : (radius (dimension E) s) ≤ radius (dimension E) (s+w) :=
    ((radius_strictMono _ hd) hs (show s+w∈Ici 0 from by change 0≤s+w; linarith) (by linarith)).le
  rw [shell,band_second μ _ _ (radius_nonneg _ hs) h2,
    radius_extra_pow _ hd hs,radius_extra_pow _ hd (by linarith : 0≤s+w),momentProfile,profile]

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem momentProfile_cont (w : ℝ) : Continuous (momentProfile μ w) := by
  unfold momentProfile
  exact continuous_const.mul (profile_continuous _ Module.finrank_pos _)

omit [BorelSpace E] in
theorem momentProfile_strictMono (w : ℝ) (hw : 0 < w) :
    StrictMonoOn (momentProfile μ w) (Ici 0) := by
  have H := unitvol_pos μ
  have hd : (0:ℝ) < dimension E := by exact_mod_cast (Module.finrank_pos : 0 < dimension E)
  intro x hx y hy hxy
  unfold momentProfile
  exact mul_lt_mul_of_pos_left (profile_strictMono _ Module.finrank_pos _ hw hx hy hxy) (by positivity)

theorem shell_second_lower (w s : ℝ) (hw : 0 < w) (hs : 0 ≤ s) :
    radius (dimension E) s ^ 2 * (unitvol μ*w) ≤ momentProfile μ w s := by
  rw [← shell_mass μ w s hw hs,← shell_second μ w s hw hs]
  let a := radius (dimension E) s
  let b := radius (dimension E) (s+w)
  change a^2 * μ.real (band (E:=E) a b) ≤ ∫ x in band a b, ‖x‖^2 ∂μ
  have : IsFiniteMeasure (μ.restrict (band (E:=E) a b)) :=
    ⟨by simpa using (band_compact (E:=E) a b).measure_lt_top (μ:=μ)⟩
  have hi : IntegrableOn (fun _ : E ↦ a^2) (band a b) μ := integrable_const _
  have H := setIntegral_mono_on hi (band_integrable μ a b 2) (band_closed a b).measurableSet
    (fun x hx ↦ pow_le_pow_left₀ (radius_nonneg _ hs) hx.1 2)
  simpa [setIntegral_const,smul_eq_mul,mul_comm] using H

theorem momentProfile_unbounded (w : ℝ) (hw : 0<w) (M : ℝ) :
    ∃ s ∈ Ici (0:ℝ), M < momentProfile μ w s := by
  have hv := unitvol_pos μ
  have hvw : 0 < unitvol μ*w := mul_pos hv hw
  let R := 1+|M/(unitvol μ*w)|
  have hR : 0≤R := by dsimp [R]; positivity
  let s := R^dimension E
  refine ⟨s,pow_nonneg hR _,?_⟩
  have H := shell_second_lower μ w s hw (pow_nonneg hR _)
  rw [show radius (dimension E) s=R from pow_radius _ Module.finrank_pos hR] at H
  have h : M/(unitvol μ*w) < R^2 := by
    dsimp [R]; nlinarith [le_abs_self (M/(unitvol μ*w)),sq_nonneg |M/(unitvol μ*w)|]
  exact ((div_lt_iff₀ hvw).mp h).trans_le H

theorem unique_matching_profile (w : ℝ) (hw : 0<w) {M : ℝ}
    (hM : momentProfile μ w 0 ≤ M) :
    ∃! s : ℝ, 0≤s ∧ momentProfile μ w s=M := by
  obtain ⟨s,hs,h⟩ := momentProfile_unbounded μ w hw M
  obtain ⟨t,ht,hm⟩ := intermediate_value_Icc hs (momentProfile_cont μ w).continuousOn
    (show M∈Icc (momentProfile μ w 0) (momentProfile μ w s) from ⟨hM,h.le⟩)
  refine ⟨t,⟨ht.1,hm⟩,?_⟩
  intro u hu
  exact (momentProfile_strictMono μ w hw).injOn hu.1 ht.1 (hu.2.trans hm.symm)


theorem radius_zero (d : ℕ) (hd : 0<d) : radius d 0 = 0 := by
  apply Real.zero_rpow
  positivity

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem band_zero_eq_ball (b : ℝ) : band (E:=E) 0 b = closedBall 0 b := by
  ext x
  simp [band,mem_closedBall,dist_zero_right]

omit [Nontrivial E] in
/-- At fixed mass the centered ball minimizes the unnormalized second moment, with
equality only up to a null set. The signed density comparison has no symmetry assumption on S. -/
theorem ball_second_comparison (S : Set E) (hS : MeasurableSet S) {b : ℝ} (hb : 0<b)
    (hMass : μ S = μ (closedBall 0 b)) (hi : IntegrableOn (fun x : E ↦ ‖x‖^2) S μ) :
    ((∫ x in closedBall (0:E) b, ‖x‖^2 ∂μ) ≤ ∫ x in S, ‖x‖^2 ∂μ) ∧
    ((∫ x in closedBall (0:E) b, ‖x‖^2 ∂μ) = (∫ x in S, ‖x‖^2 ∂μ) → S =ᵐ[μ] closedBall 0 b) := by
  let B := closedBall (0:E) b
  let f : E → ℝ := fun x ↦ ‖x‖^2-b^2
  have hm := isCompact_closedBall (0:E) b
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa [hMass] using hm.measure_lt_top (μ:=μ)⟩
  have : IsFiniteMeasure (μ.restrict B) := ⟨by simpa [B] using hm.measure_lt_top (μ:=μ)⟩
  have hB : IntegrableOn (fun x : E ↦ ‖x‖^2) B μ :=
    (show Continuous (fun x : E ↦ ‖x‖^2) by fun_prop).continuousOn.integrableOn_compact hm
  have iS : IntegrableOn f S μ := hi.sub (integrable_const _)
  have iB : IntegrableOn f B μ := hB.sub (integrable_const _)
  have hBm : MeasurableSet B := measurableSet_closedBall
  have hPt : ∀ x, B.indicator f x ≤ S.indicator f x := by
    intro x
    by_cases hxb : x∈B <;> by_cases hxs : x∈S
    · simp [hxb,hxs]
    · rw [indicator_of_mem hxb,indicator_of_notMem hxs]
      exact sub_nonpos.mpr (pow_le_pow_left₀ (norm_nonneg _) (by simpa [B,mem_closedBall,dist_zero_right] using hxb : ‖x‖≤b) 2)
    · rw [indicator_of_notMem hxb,indicator_of_mem hxs]
      apply sub_nonneg.mpr
      exact pow_le_pow_left₀ hb.le (le_of_lt (by simpa [B,mem_closedBall,dist_zero_right] using hxb : b<‖x‖)) 2
    · simp [hxb,hxs]
  have H := integral_mono (iB.integrable_indicator hBm) (iS.integrable_indicator hS) hPt
  rw [integral_indicator hBm,integral_indicator hS] at H
  dsimp only [f] at H
  rw [integral_sub hB (integrable_const _),integral_sub hi (integrable_const _)] at H
  simp only [integral_const,measureReal_def,restrict_apply_univ,smul_eq_mul] at H
  have hh : (μ S).toReal = (μ B).toReal := congrArg ENNReal.toReal hMass
  rw [hh] at H
  refine ⟨by linarith,?_⟩
  intro heq
  have intEq : (∫ x, S.indicator f x - B.indicator f x ∂μ)=0 := by
    rw [integral_sub (iS.integrable_indicator hS) (iB.integrable_indicator hBm),
      integral_indicator hS,integral_indicator hBm]
    dsimp only [f]
    rw [integral_sub hi (integrable_const _),integral_sub hB (integrable_const _)]
    simp only [integral_const,measureReal_def,restrict_apply_univ,smul_eq_mul,hh]
    change (∫ x in B, ‖x‖^2 ∂μ) = (∫ x in S, ‖x‖^2 ∂μ) at heq
    linarith
  have aeEq := (integral_eq_zero_iff_of_nonneg (fun x ↦ sub_nonneg.mpr (hPt x))
    ((iS.integrable_indicator hS).sub (iB.integrable_indicator hBm))).mp intEq
  have hNull : μ {x : E | ‖x‖=b}=0 := by
    have Hset : {x : E | ‖x‖=b} = sphere (0:E) b := by
      ext x; change ‖x‖ = b ↔ dist x (0:E) = b
      rw [dist_zero_right]
    rw [Hset,addHaar_sphere_of_ne_zero μ (0:E) hb.ne']
  have hOff : ∀ᵐ x ∂μ, ‖x‖ ≠ b := by simpa [ae_iff] using hNull
  filter_upwards [aeEq,hOff] with x hx hxb
  have hfn : f x ≠ 0 := by
    dsimp [f]
    intro h
    apply hxb
    have H0 : ‖x‖^2 = b^2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg _) hb.le).mp H0
  change S.indicator f x - B.indicator f x = 0 at hx
  change x∈S ↔ x∈B
  by_cases hSx : x∈S <;> by_cases hBx : x∈B
  · simp [hSx,hBx]
  · simp [hSx,hBx] at hx
    contradiction
  · simp [hSx,hBx] at hx
    contradiction
  · simp [hSx,hBx]

omit [Nontrivial E] in
theorem ball_second_minimal (S : Set E) (hS : MeasurableSet S) {b : ℝ} (hb : 0<b)
    (hMass : μ S = μ (closedBall 0 b)) (hi : IntegrableOn (fun x : E ↦ ‖x‖^2) S μ) :
    (∫ x in closedBall (0:E) b, ‖x‖^2 ∂μ) ≤ ∫ x in S, ‖x‖^2 ∂μ :=
  (ball_second_comparison μ S hS hb hMass hi).1

theorem shell_mass_eq (w s : ℝ) (hw : 0<w) (hs : 0≤s) :
    μ (shell (E:=E) w s) = ENNReal.ofReal (unitvol μ*w) := by
  have hfin : μ (shell (E:=E) w s) ≠ ⊤ := (band_compact _ _).measure_ne_top
  rw [← shell_mass μ w s hw hs,measureReal_def,ENNReal.ofReal_toReal hfin]

/-- The matching shell exists and its inner d-th power is unique, for every
measurable competitor of positive finite mass and finite second moment. -/
theorem exists_unique_matching_shell (S : Set E) (hS : MeasurableSet S)
    (hMassPos : 0 < μ S) (hMassFin : μ S ≠ ⊤)
    (hi : IntegrableOn (fun x : E ↦ ‖x‖^2) S μ) :
    ∃! s : ℝ, 0 ≤ s ∧
      μ (shell (E:=E) (μ.real S / unitvol μ) s) = μ S ∧
      (∫ x in shell (μ.real S / unitvol μ) s, ‖x‖^2 ∂μ) =
      (∫ x in S, ‖x‖^2 ∂μ) := by
  let w := μ.real S / unitvol μ
  have hv := unitvol_pos μ
  have hms : 0 < μ.real S := ENNReal.toReal_pos hMassPos.ne' hMassFin
  have hw : 0<w := div_pos hms hv
  have hm : unitvol μ * w = μ.real S := by dsimp [w]; field_simp [hv.ne']
  have h0 := shell_mass_eq μ w 0 hw le_rfl
  rw [hm,measureReal_def,ENNReal.ofReal_toReal hMassFin] at h0
  have hb : 0 < radius (dimension E) w := Real.rpow_pos_of_pos hw _
  have H0 : shell (E:=E) w 0 = closedBall 0 (radius (dimension E) w) := by
    rw [shell,radius_zero _ Module.finrank_pos,zero_add,band_zero_eq_ball]
  have hle : momentProfile μ w 0 ≤ ∫ x in S, ‖x‖^2 ∂μ := by
    rw [← shell_second μ w 0 hw le_rfl,H0]
    rw [H0] at h0
    exact ball_second_minimal μ S hS hb h0.symm hi
  obtain ⟨s,hs,hsu⟩ := unique_matching_profile μ w hw hle
  refine ⟨s,⟨hs.1,by rw [shell_mass_eq μ w s hw hs.1,hm,measureReal_def,ENNReal.ofReal_toReal hMassFin],
    by rw [shell_second μ w s hw hs.1,hs.2]⟩,?_⟩
  intro t ht
  apply hsu t
  exact ⟨ht.1,(shell_second μ w t hw ht.1).symm.trans ht.2.2⟩

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
/-- Equality of radius and squared-radius descriptions. -/
theorem band_eq_sq (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
    band (E:=E) a b = {x : E | a^2 ≤ ‖x‖^2 ∧ ‖x‖^2 ≤ b^2} := by
  ext x
  change (a≤‖x‖ ∧ ‖x‖≤b) ↔ (a^2≤‖x‖^2 ∧ ‖x‖^2≤b^2)
  rw [pow_le_pow_iff_left₀ ha (norm_nonneg _) (by decide : (2:ℕ)≠0),
    pow_le_pow_iff_left₀ (norm_nonneg _) hb (by decide : (2:ℕ)≠0)]


theorem exists_matching_squared_band (S : Set E) (hS : MeasurableSet S)
    (hMass : μ S=1) (hi : IntegrableOn (fun x : E ↦ ‖x‖^2) S μ) :
    ∃ a b : ℝ, 0≤a ∧ a<b ∧
      μ {x : E | a≤‖x‖^2 ∧ ‖x‖^2≤b} = 1 ∧
      (∫ x in {x : E | a≤‖x‖^2 ∧ ‖x‖^2≤b}, ‖x‖^2 ∂μ) =
      (∫ x in S, ‖x‖^2 ∂μ) := by
  obtain ⟨s,hs,_⟩ := exists_unique_matching_shell μ S hS (by simp [hMass]) (by simp [hMass]) hi
  let w := μ.real S/unitvol μ
  have hw : 0<w := by simp [w,measureReal_def,hMass,unitvol_pos μ]
  let a := radius (dimension E) s
  let b := radius (dimension E) (s+w)
  have ha : 0≤a := radius_nonneg _ hs.1
  have hab : a<b := radius_strictMono _ Module.finrank_pos
    hs.1 (show s+w∈Ici 0 from by change 0≤s+w; linarith [hs.1]) (by linarith)
  have hb : 0≤b := ha.trans hab.le
  refine ⟨a^2,b^2,sq_nonneg _,pow_lt_pow_left₀ hab ha (by decide : (2:ℕ)≠0),?_⟩
  rw [← band_eq_sq a b ha hb]
  change μ (shell w s)=1 ∧ (∫ x in shell w s, ‖x‖^2 ∂μ) = ∫ x in S, ‖x‖^2 ∂μ
  exact ⟨hs.2.1.trans hMass,hs.2.2⟩


theorem radius_pair_unique (S : Set E) (hS : MeasurableSet S)
    (hMassPos : 0 < μ S) (hMassFin : μ S ≠ ⊤)
    (hi : IntegrableOn (fun x : E ↦ ‖x‖^2) S μ) :
    ∃! p : ℝ × ℝ, 0≤p.1 ∧ p.1<p.2 ∧ μ (band (E:=E) p.1 p.2)=μ S ∧
        (∫ x in band p.1 p.2, ‖x‖^2 ∂μ)=(∫ x in S, ‖x‖^2 ∂μ) := by
  let d := dimension E
  let w := μ.real S/unitvol μ
  have hd : 0<d := Module.finrank_pos
  have hv := unitvol_pos μ
  have hw : 0<w := div_pos (ENNReal.toReal_pos hMassPos.ne' hMassFin) hv
  obtain ⟨s,hs,hsu⟩ := exists_unique_matching_shell μ S hS hMassPos hMassFin hi
  refine ⟨(radius d s,radius d (s+w)),⟨radius_nonneg _ hs.1,
      radius_strictMono _ hd hs.1 (show s+w∈Ici 0 from by change 0≤s+w; linarith [hs.1]) (by linarith),
      hs.2.1,hs.2.2⟩,?_⟩
  intro p hp
  have hp0 : 0≤p.2 := hp.1.trans hp.2.1.le
  have hmass := band_mass μ p.1 p.2 hp.1 hp.2.1.le
  have hcast : μ.real (band (E:=E) p.1 p.2)=μ.real S := congrArg ENNReal.toReal hp.2.2.1
  rw [hcast] at hmass
  have hpw : p.2^d = p.1^d+w := by
    have H : p.2^d-p.1^d=w := by dsimp [w,d]; rw [hmass]; field_simp [hv.ne']
    linarith
  have hmodel : shell (E:=E) w (p.1^d) = band p.1 p.2 := by
    change band (radius d (p.1^d)) (radius d (p.1^d+w))=band p.1 p.2
    rw [pow_radius _ hd hp.1,← hpw,pow_radius _ hd hp0]
  have hs' : p.1^d=s := hsu _ ⟨pow_nonneg hp.1 _,hmodel ▸ hp.2.2.1,hmodel ▸ hp.2.2.2⟩
  apply Prod.ext
  · rw [← hs',pow_radius _ hd hp.1]
  · change p.2=radius d (s+w)
    rw [← hs',← hpw,pow_radius _ hd hp0]

#print axioms band_power_integral
#print axioms momentProfile_strictMono
#print axioms momentProfile_unbounded
#print axioms ball_second_comparison
#print axioms exists_unique_matching_shell
#print axioms exists_matching_squared_band
#print axioms radius_pair_unique

end DistanceVariance.AnnulusMoments

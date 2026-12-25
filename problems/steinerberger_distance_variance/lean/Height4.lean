module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import problems.steinerberger_distance_variance.lean.ActualFourProjection
public import problems.steinerberger_distance_variance.lean.Height3

@[expose] public section

noncomputable section
namespace DistanceVariance.Height4
open Set MeasureTheory MeasureTheory.Measure Metric WithLp
open scoped ENNReal Pointwise Topology

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev E4 := WithLp 2 (E3 × ℝ)
abbrev U := sphere (0:E4) 1
def height (u : U) : ℝ := (u : E4).snd

lemma dim4 : Module.finrank ℝ E4 = 4 := by
  rw [(WithLp.linearEquiv 2 ℝ (E3 × ℝ)).finrank_eq]
  rw [Module.finrank_prod,finrank_euclideanSpace_fin,Module.finrank_self]

lemma height_meas : Measurable height := by
  exact ((WithLp.continuous_snd 2 E3 ℝ).comp continuous_subtype_val).measurable

def cut (strict : Bool) (x y : ℝ) : Prop := if strict then x<y else x≤y

def cap (strict : Bool) (v : ℝ) : Set U := {u | cut strict v (height u)}

def cone (strict : Bool) (v : ℝ) : Set E4 :=
  {x | 0<‖x‖ ∧ ‖x‖<1 ∧ cut strict (v*‖x‖) x.snd}

lemma cap_meas (strict : Bool) (v : ℝ) : MeasurableSet (cap strict v) := by
  cases strict
  · exact measurableSet_le measurable_const height_meas
  · exact measurableSet_lt measurable_const height_meas

lemma cone_meas (strict : Bool) (v : ℝ) : MeasurableSet (cone strict v) := by
  rw [cone,Set.ofPred_and,Set.ofPred_and]
  apply MeasurableSet.inter (measurableSet_lt measurable_const (by fun_prop))
  apply MeasurableSet.inter (measurableSet_lt (by fun_prop) measurable_const)
  cases strict
  · exact measurableSet_le (by fun_prop) (by fun_prop)
  · exact measurableSet_lt (by fun_prop) (by fun_prop)

lemma cone_eq (strict : Bool) (v : ℝ) :
    (Ioo (0:ℝ) 1) • ((↑) '' cap strict v) = cone strict v := by
  ext x
  constructor
  · rintro ⟨r,hr,u,⟨y,hy,rfl⟩,rfl⟩
    have hu : ‖(y:E4)‖=1 := by simp
    have HN : ‖r • (y:E4)‖=r := by rw [norm_smul,Real.norm_of_nonneg hr.1.le,hu,mul_one]
    have Hs : (r • (y:E4)).snd=r*height y := rfl
    refine ⟨by rw [HN]; exact hr.1,by rw [HN]; exact hr.2,?_⟩
    rw [HN,Hs]
    change cut strict v (height y) at hy
    cases strict
    · exact mul_comm v r ▸ mul_le_mul_of_nonneg_left hy hr.1.le
    · exact mul_comm v r ▸ mul_lt_mul_of_pos_left hy hr.1
  · intro hx
    let r := ‖x‖
    have hr : r∈Ioo (0:ℝ) 1 := ⟨hx.1,hx.2.1⟩
    have hy : ‖r⁻¹ • x‖=1 := by
      rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hr.1.le)]
      exact inv_mul_cancel₀ hr.1.ne'
    let y : U := ⟨r⁻¹ • x,by change dist (r⁻¹ • x) 0=1; rwa [dist_zero_right]⟩
    refine ⟨r,hr,y,⟨y,?_,rfl⟩,?_⟩
    · change cut strict v (r⁻¹*x.snd)
      have H : cut strict (v*r) x.snd := hx.2.2
      cases strict
      · change v ≤ r⁻¹*x.snd
        rw [mul_comm,← div_eq_mul_inv,le_div_iff₀ hr.1]
        exact H
      · change v < r⁻¹*x.snd
        rw [mul_comm,← div_eq_mul_inv,lt_div_iff₀ hr.1]
        exact H
    · change r • (r⁻¹ • x)=x
      rw [smul_smul,mul_inv_cancel₀ hr.1.ne',one_smul]

lemma cap_volume (strict : Bool) (v : ℝ) :
    (volume : Measure E4).toSphere (cap strict v) = 4 * volume (cone strict v) := by
  rw [Measure.toSphere_apply' _ (cap_meas _ _),cone_eq,dim4]; rfl

def split : E3 × ℝ ≃ᵐ E4 := MeasurableEquiv.toLp 2 (E3 × ℝ)

lemma split_sq (y : E3) (z : ℝ) : ‖split (y,z)‖^2 = ‖y‖^2+z^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖y‖^2 + ‖z‖^2 = _
  rw [Real.norm_eq_abs,sq_abs]

lemma split_snd (y : E3) (z : ℝ) : (split (y,z)).snd = z := rfl

def slice (strict : Bool) (v z : ℝ) : Set E3 := {y | split (y,z) ∈ cone strict v}

def V : ℝ := volume.real (ball (0:E3) 1)
lemma V_pos : 0 < V := ENNReal.toReal_pos (isOpen_ball.measure_ne_zero _ (by simp)) measure_ball_lt_top.ne
def P (v z : ℝ) := V*(Real.sqrt ((z/v)^2-z^2))^3
def Q (z : ℝ) := V*(Real.sqrt (1-z^2))^3

def density (v : ℝ) : ℝ → ℝ :=
  (Ioo 0 v).indicator (P v) + (Ioo v 1).indicator Q

lemma disk_volume (R : ℝ) (hR : 0≤R) :
    volume (ball (0:E3) R) = ENNReal.ofReal (V*R^3) := by
  rw [Measure.addHaar_ball (volume : Measure E3) 0 hR,finrank_euclideanSpace_fin]
  unfold V
  rw [ENNReal.ofReal_mul (by exact ENNReal.toReal_nonneg),ENNReal.ofReal_pow hR,
    Measure.real,ENNReal.ofReal_toReal measure_ball_lt_top.ne,mul_comm]
lemma closed_disk_volume (R : ℝ) (hR : 0≤R) :
    volume (closedBall (0:E3) R) = ENNReal.ofReal (V*R^3) := by
  rw [Measure.addHaar_closedBall_eq_addHaar_ball,disk_volume _ hR]

lemma low_slice (strict : Bool) {v z : ℝ} (hv : v≤1) (hz : 0<z) (hzt : z<v) :
    slice strict v z =
      if strict then ball (0:E3) (Real.sqrt ((z/v)^2-z^2))
      else closedBall (0:E3) (Real.sqrt ((z/v)^2-z^2)) := by
  have hvp : 0<v := hz.trans hzt
  have hzv : 0 ≤ z/v := div_nonneg hz.le hvp.le
  have hzv' : z≤z/v := by apply (le_div_iff₀ hvp).mpr; nlinarith
  have hq : z/v<1 := (div_lt_one hvp).mpr hzt
  have hRad : 0≤(z/v)^2-z^2 := sub_nonneg.mpr (pow_le_pow_left₀ hz.le hzv' 2)
  have hN (y : E3) : 0<‖split (y,z)‖ := by
    have H := split_sq y z
    by_contra! h
    have hzero := le_antisymm h (norm_nonneg _)
    rw [hzero] at H
    nlinarith [sq_nonneg ‖y‖,sq_pos_of_pos hz]
  ext y
  change (0<‖split (y,z)‖ ∧ ‖split (y,z)‖<1 ∧ cut strict (v*‖split (y,z)‖) z) ↔ _
  cases strict
  · change (_ ∧ _ ∧ v*‖split (y,z)‖≤z) ↔ _
    change (_ ∧ _ ∧ v*‖split (y,z)‖≤z) ↔ y∈closedBall (0:E3) _
    rw [mem_closedBall,dist_zero_right]
    have H : v*‖split (y,z)‖ ≤ z ↔ ‖split (y,z)‖ ≤ z/v := by
      rw [le_div_iff₀ hvp,mul_comm v]
    rw [H]
    have HH : ‖split (y,z)‖ ≤ z/v ↔ ‖y‖ ≤ Real.sqrt ((z/v)^2-z^2) := by
      rw [← sq_le_sq₀ (norm_nonneg _) hzv,split_sq,← sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),Real.sq_sqrt hRad]
      constructor <;> intro H <;> linarith
    constructor
    · exact fun h ↦ HH.mp h.2.2
    · intro h
      exact ⟨hN y,(HH.mpr h).trans_lt hq,HH.mpr h⟩
  · change (_ ∧ _ ∧ v*‖split (y,z)‖<z) ↔ _
    change (_ ∧ _ ∧ v*‖split (y,z)‖<z) ↔ y∈ball (0:E3) _
    rw [mem_ball,dist_zero_right]
    have H : v*‖split (y,z)‖ < z ↔ ‖split (y,z)‖ < z/v := by
      rw [lt_div_iff₀ hvp,mul_comm v]
    rw [H]
    have HH : ‖split (y,z)‖ < z/v ↔ ‖y‖ < Real.sqrt ((z/v)^2-z^2) := by
      rw [← sq_lt_sq₀ (norm_nonneg _) hzv,split_sq,← sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),Real.sq_sqrt hRad]
      constructor <;> intro H <;> linarith
    constructor
    · exact fun h ↦ HH.mp h.2.2
    · intro h
      exact ⟨hN y,(HH.mpr h).trans hq,HH.mpr h⟩

lemma high_slice (strict : Bool) {v z : ℝ} (hv : 0≤v) (hvz : v<z) (hz : z<1) :
    slice strict v z = ball (0:E3) (Real.sqrt (1-z^2)) := by
  have hz0 : 0<z := hv.trans_lt hvz
  have hRad : 0≤1-z^2 := by nlinarith [mul_nonneg hz0.le (sub_nonneg.mpr hz.le)]
  ext y
  change (0<‖split (y,z)‖ ∧ ‖split (y,z)‖<1 ∧ cut strict (v*‖split (y,z)‖) z) ↔ _
  rw [mem_ball,dist_zero_right,← sq_lt_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _),Real.sq_sqrt hRad]
  have H := split_sq y z
  have hN : 0<‖split (y,z)‖ := by
    by_contra! h
    have hzero := le_antisymm h (norm_nonneg _)
    rw [hzero] at H
    nlinarith [sq_nonneg ‖y‖,sq_pos_of_pos hz0]
  have HH : ‖split (y,z)‖<1 ↔ ‖y‖^2<1-z^2 := by
    rw [← sq_lt_sq₀ (norm_nonneg _) zero_le_one,H]
    constructor <;> intro h <;> linarith
  constructor
  · exact fun h ↦ HH.mp h.2.1
  · intro h
    have h1 := HH.mpr h
    have hc : v*‖split (y,z)‖ < z := (mul_le_of_le_one_right hv h1.le).trans_lt hvz
    refine ⟨hN,h1,?_⟩
    cases strict
    · exact hc.le
    · exact hc

lemma outer_slice (strict : Bool) {v z : ℝ} (hv : 0≤v) (hz : z<0 ∨ 1<z) :
    slice strict v z = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro y hy
  have h2 := split_sq y z
  rcases hz with h | h
  · have H : 0 ≤ v*‖split (y,z)‖ := mul_nonneg hv (norm_nonneg _)
    have H' : cut strict (v*‖split (y,z)‖) z := hy.2.2
    cases strict
    · exact not_le_of_gt h (H.trans H')
    · exact not_le_of_gt h (H.trans H'.le)
  · have hnorm := hy.2.1
    change ‖split (y,z)‖<1 at hnorm
    have H := (sq_lt_sq₀ (norm_nonneg (split (y,z))) zero_le_one).mpr hnorm
    nlinarith [sq_nonneg ‖y‖,sq_pos_of_pos (sub_pos.mpr h)]


lemma slice_density_ae (strict : Bool) {v : ℝ} (hv0 : 0≤v) (hv1 : v≤1) :
    ∀ᵐ z : ℝ ∂volume, volume (slice strict v z) = ENNReal.ofReal (density v z) := by
  have neq (q : ℝ) : ∀ᵐ z : ℝ ∂volume, z≠q := by
    simp [ae_iff]
  filter_upwards [neq 0,neq v,neq 1] with z hz0 hzv hz1
  by_cases hn : z<0
  · rw [outer_slice _ hv0 (Or.inl hn)]
    have H₁ : z∉Ioo 0 v := fun h ↦ not_lt_of_ge hn.le h.1
    have H₂ : z∉Ioo v 1 := fun h ↦ not_lt_of_ge (hn.le.trans hv0) h.1
    simp [density,indicator_of_notMem H₁,indicator_of_notMem H₂]
  by_cases hp : 1<z
  · rw [outer_slice _ hv0 (Or.inr hp)]
    have H₁ : z∉Ioo 0 v := fun h ↦ not_lt_of_ge (hv1.trans hp.le) h.2
    have H₂ : z∉Ioo v 1 := fun h ↦ not_lt_of_ge hp.le h.2
    simp [density,indicator_of_notMem H₁,indicator_of_notMem H₂]
  · have hz : 0<z := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm hz0)
    have hz' : z<1 := lt_of_le_of_ne (le_of_not_gt hp) hz1
    by_cases h : z<v
    · have hM : z∈Ioo 0 v := ⟨hz,h⟩
      have hN : z∉Ioo v 1 := fun H ↦ not_lt_of_ge h.le H.1
      rw [low_slice _ hv1 hz h]
      simp only [density,Pi.add_apply,indicator_of_mem hM,indicator_of_notMem hN,add_zero,P]
      cases strict
      · change volume (closedBall (0:E3) _) = _
        rw [closed_disk_volume _ (Real.sqrt_nonneg _)]
      · change volume (ball (0:E3) _) = _
        rw [disk_volume _ (Real.sqrt_nonneg _)]
    · have h' : v<z := lt_of_le_of_ne (le_of_not_gt h) hzv.symm
      have hM : z∉Ioo 0 v := fun H ↦ h H.2
      have hN : z∈Ioo v 1 := ⟨h',hz'⟩
      rw [high_slice _ hv0 h' hz']
      simp only [density,Pi.add_apply,indicator_of_notMem hM,indicator_of_mem hN,zero_add,Q]
      rw [disk_volume _ (Real.sqrt_nonneg _)]

lemma density_nonneg (v z : ℝ) : 0≤density v z := by
  apply add_nonneg
  · by_cases h : z∈Ioo 0 v
    · rw [indicator_of_mem h]; exact mul_nonneg V_pos.le (pow_nonneg (Real.sqrt_nonneg _) _)
    · rw [indicator_of_notMem h]
  · by_cases h : z∈Ioo v 1
    · rw [indicator_of_mem h]; exact mul_nonneg V_pos.le (pow_nonneg (Real.sqrt_nonneg _) _)
    · rw [indicator_of_notMem h]

lemma density_integrable {v : ℝ} : Integrable (density v) := by
  have p : IntegrableOn (P v) (Ioo 0 v) :=
    ((show Continuous (P v) by unfold P; fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have q : IntegrableOn Q (Ioo v 1) :=
    ((show Continuous Q by unfold Q; fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  exact (p.integrable_indicator measurableSet_Ioo).add (q.integrable_indicator measurableSet_Ioo)

set_option maxHeartbeats 600000 in
lemma cap_antiderivative {v : ℝ} (hv0 : 0≤v) (hv1 : v≤1) :
    v*(Real.sqrt (1-v^2))^3 + 4*(∫ z in v..1, (Real.sqrt (1-z^2))^3) =
       3*(∫ z in v..1, Real.sqrt (1-z^2)) := by
  let F : ℝ → ℝ := fun z => z*(Real.sqrt (1-z^2))^3
  have H (z : ℝ) (hz : z ∈ Ioo v 1) :
      HasDerivAt F (Real.sqrt (1-z^2)*(1-4*z^2)) z := by
    have hz0 : 0≤z := hv0.trans hz.1.le
    have hpos : 0<1-z^2 := by nlinarith [mul_pos (sub_pos.mpr hz.2) (show 0<1+z by linarith)]
    have hs : HasDerivAt (fun z : ℝ => 1-z^2) (-2*z) z := by
      convert (hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_pow 2 z) using 1; norm_num
    have hi := (Real.hasDerivAt_sqrt hpos.ne').comp z hs
    have J := (hasDerivAt_id z).mul (hi.pow 3)
    change HasDerivAt F (1*(Real.sqrt (1-z^2))^3+z*(3*(Real.sqrt (1-z^2))^2*(1/(2*Real.sqrt (1-z^2))*(-2*z)))) z at J
    convert J using 1
    rw [show (Real.sqrt (1-z^2))^2 = 1-z^2 from Real.sq_sqrt hpos.le]
    field_simp [Real.sqrt_pos.mpr hpos |>.ne']
    nlinarith [Real.sq_sqrt hpos.le]
  have hi : Continuous (fun z : ℝ => Real.sqrt (1-z^2)*(1-4*z^2)) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv1
    (show ContinuousOn F (Icc v 1) from (by unfold F; fun_prop))
    H (hi.intervalIntegrable v 1)
  have eq : Set.EqOn (fun z : ℝ => Real.sqrt (1-z^2)*(1-4*z^2))
      (fun z => 4*(Real.sqrt (1-z^2))^3 - 3*Real.sqrt (1-z^2)) (uIcc v 1) := by
    intro z hz
    rw [uIcc_of_le hv1] at hz
    have hpos : 0≤1-z^2 := by nlinarith [mul_nonneg ((hv0.trans hz.1)) (sub_nonneg.mpr hz.2)]
    have H := Real.sq_sqrt hpos
    nlinarith only [congrArg (fun x => x*Real.sqrt (1-z^2)) H]
  rw [intervalIntegral.integral_congr eq, intervalIntegral.integral_sub
    (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at h
  dsimp [F] at h
  norm_num at h
  linarith

lemma density_total {v : ℝ} (hv0 : 0≤v) (hv1 : v≤1) :
    (∫ z, density v z) = (3*V/4)*(∫ z in v..1, Real.sqrt (1-z^2)) := by
  have p : Integrable ((Ioo 0 v).indicator (P v)) :=
    (((show Continuous (P v) by unfold P; fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  have q : Integrable ((Ioo v 1).indicator Q) :=
    (((show Continuous Q by unfold Q; fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  simp only [density,Pi.add_apply]
  rw [integral_add p q,integral_indicator measurableSet_Ioo,integral_indicator measurableSet_Ioo,
    ← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hv0,← intervalIntegral.integral_of_le hv1]
  have hp : (∫ z in (0:ℝ)..v, P v z)=V*v*(Real.sqrt (1-v^2))^3/4 := by
    by_cases hv : v=0
    · simp [hv]
    · have hvp : 0<v := lt_of_le_of_ne hv0 (Ne.symm hv)
      have H : Set.EqOn (P v) (fun z => ((V*(Real.sqrt (1-v^2))^3)/v^3)*z^3) (uIcc 0 v) := by
        intro z hz
        rw [uIcc_of_le hv0] at hz
        unfold P
        rw [show (z/v)^2-z^2=(z/v)^2*(1-v^2) by field_simp [hv],
          Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (div_nonneg hz.1 hv0)]
        field_simp [hv]
      rw [intervalIntegral.integral_congr H,intervalIntegral.integral_const_mul,integral_pow]
      push_cast; field_simp [hv]; ring
  rw [hp]
  unfold Q
  rw [intervalIntegral.integral_const_mul]
  have H := cap_antiderivative hv0 hv1
  nlinarith only [congrArg (fun x => V*x) H]

theorem cap_tail (strict : Bool) {v : ℝ} (hv0 : 0≤v) (hv1 : v≤1) :
    (volume : Measure E4).toSphere (cap strict v) = ENNReal.ofReal (3*V*(∫ z in v..1, Real.sqrt (1-z^2))) := by
  rw [cap_volume]
  have hmp : MeasurePreserving split ((volume : Measure E3).prod (volume : Measure ℝ)) volume :=
    WithLp.volume_preserving_toLp (U:=E3) (V:=ℝ)
  rw [← hmp.measure_preimage_equiv (cone strict v),Measure.prod_apply_symm
    (split.measurable (cone_meas strict v))]
  change 4 * (∫⁻ z : ℝ, volume (slice strict v z)) = _
  rw [lintegral_congr_ae (slice_density_ae strict hv0 hv1),← ofReal_integral_eq_lintegral_ofReal
    density_integrable (ae_of_all _ (density_nonneg v)),density_total hv0 hv1]
  rw [← ENNReal.ofReal_ofNat (n:=4),← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
  congr 1; ring

#print axioms cap_tail

lemma sphere_mass_real : (volume : Measure E4).toSphere.real univ = 3*V*(Real.pi/2) := by
  rw [Measure.toSphere_real_apply_univ,dim4,DistanceVariance.ProjectedBallLaw.volume_four]
  unfold V
  norm_num; ring

lemma height_bound (x : U) : |height x| ≤ 1 := by
  change ‖(x:E4).snd‖≤1
  exact (WithLp.norm_snd_le (p:=2) E3 (x:E4)).trans (by simp)

lemma neg_sphere_height (u : U) :
    height (DistanceVariance.Height3.sphereMap (LinearIsometryEquiv.neg ℝ (E:=E4)) u) = -height u := rfl

lemma cap_large (strict : Bool) {v : ℝ} (hv : 1<v) : cap strict v=∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro u hu
  have hh := (abs_le.mp (height_bound u)).2
  change cut strict v (height u) at hu
  cases strict
  · exact (not_le_of_gt hv) (hu.trans hh)
  · exact (not_le_of_gt hv) (hu.le.trans hh)

lemma cap_small {v : ℝ} (hv : v ≤ -1) : cap false v=univ := by
  ext u; change v≤height u ↔ True; exact iff_true_intro (hv.trans (abs_le.mp (height_bound u)).1)

def heightLaw : Measure ℝ :=
  (volume.restrict (Icc (-1:ℝ) 1)).withDensity (fun z => ENNReal.ofReal (3*V*Real.sqrt (1-z^2)))

lemma density_height_continuous : Continuous (fun z : ℝ => 3*V*Real.sqrt (1-z^2)) := by fun_prop

lemma density_height_integrable : IntegrableOn (fun z : ℝ => 3*V*Real.sqrt (1-z^2)) (Icc (-1:ℝ) 1) :=
  density_height_continuous.continuousOn.integrableOn_compact isCompact_Icc

lemma density_height_nonneg (z : ℝ) : 0 ≤ 3*V*Real.sqrt (1-z^2) :=
  mul_nonneg (mul_nonneg (by norm_num) V_pos.le) (Real.sqrt_nonneg _)

lemma heightLaw_real (s : Set ℝ) (hs : MeasurableSet s) :
    heightLaw.real s = 3*V*(∫ z in s ∩ Icc (-1:ℝ) 1, Real.sqrt (1-z^2)) := by
  rw [Measure.real,heightLaw,withDensity_apply _ hs,Measure.restrict_restrict hs]
  rw [← ofReal_integral_eq_lintegral_ofReal
    (density_height_integrable.mono_set inter_subset_right)
    (ae_of_all _ density_height_nonneg)]
  rw [ENNReal.toReal_ofReal (integral_nonneg density_height_nonneg),integral_const_mul]

instance : IsFiniteMeasure heightLaw := by
  refine ⟨?_⟩
  rw [heightLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_restrict MeasurableSet.univ,univ_inter,
    ← ofReal_integral_eq_lintegral_ofReal density_height_integrable (ae_of_all _ density_height_nonneg)]
  exact ENNReal.ofReal_lt_top

lemma heightLaw_mass : heightLaw.real univ = 3*V*(Real.pi/2) := by
  rw [heightLaw_real _ MeasurableSet.univ,univ_inter,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),integral_sqrt_one_sub_sq]

lemma cap_negative_real {v : ℝ} (hv : -1≤v) (hv0 : v<0) :
    (volume : Measure E4).toSphere.real (cap false v) =
      3*V*(∫ z in v..1, Real.sqrt (1-z^2)) := by
  let σ := (volume : Measure E4).toSphere
  let g := DistanceVariance.Height3.sphereMap (LinearIsometryEquiv.neg ℝ (E:=E4))
  have hs : (cap false v)ᶜ = g ⁻¹' cap true (-v) := by
    ext u; change (¬ v≤height u) ↔ -v<height (g u)
    rw [neg_sphere_height,neg_lt_neg_iff,not_le]
  have HM : σ ((cap false v)ᶜ)=σ (cap true (-v)) := by
    rw [hs]; exact (DistanceVariance.Height3.sphereMap_preserving (LinearIsometryEquiv.neg ℝ (E:=E4))).measure_preimage_equiv _
  have Huniv := measure_add_measure_compl (μ:=σ) (cap_meas false v)
  have hc := cap_tail true (v:=-v) (by linarith) (by linarith)
  change σ (cap true (-v)) = _ at hc
  rw [HM,hc] at Huniv
  have H := congrArg ENNReal.toReal Huniv
  have hi : 0≤∫ z in -v..1, Real.sqrt (1-z^2) := intervalIntegral.integral_nonneg (by linarith)
    (fun z _ => Real.sqrt_nonneg _)
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by norm_num) V_pos.le) hi)] at H
  change σ.real (cap false v)+_ = σ.real univ at H
  rw [show σ.real univ = _ from sphere_mass_real] at H
  have hsplit : (∫ z in (-1:ℝ)..1, Real.sqrt (1-z^2)) =
      (∫ z in (-1:ℝ)..v, Real.sqrt (1-z^2)) + ∫ z in v..1, Real.sqrt (1-z^2) := by
    symm; exact intervalIntegral.integral_add_adjacent_intervals
      (Continuous.intervalIntegrable (by fun_prop) ..) (Continuous.intervalIntegrable (by fun_prop) ..)
  have heven : (∫ z in (-1:ℝ)..v, Real.sqrt (1-z^2)) = ∫ z in -v..1, Real.sqrt (1-z^2) := by
    have H := intervalIntegral.integral_comp_neg (a:=(-1:ℝ)) (b:=v) (fun z => Real.sqrt (1-z^2))
    simpa [neg_sq] using H
  rw [integral_sqrt_one_sub_sq,heven] at hsplit
  nlinarith only [H, congrArg (fun x => 3*V*x) hsplit]

theorem height_uniform : Measure.map height (volume : Measure E4).toSphere = heightLaw := by
  apply Measure.ext_of_Ici
  intro v
  rw [Measure.map_apply height_meas measurableSet_Ici]
  change (volume : Measure E4).toSphere (cap false v) = heightLaw (Ici v)
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (volume : Measure E4).toSphere.real (cap false v)=heightLaw.real (Ici v)
  by_cases hv1 : 1<v
  · rw [cap_large false hv1,measureReal_empty,heightLaw_real _ measurableSet_Ici]
    have h : Ici v ∩ Icc (-1:ℝ) 1 = ∅ := by ext x; simp; grind
    simp [h]
  · have hv' : v≤1 := le_of_not_gt hv1
    by_cases hn : v≤ -1
    · rw [cap_small hn,sphere_mass_real,heightLaw_real _ measurableSet_Ici]
      have h : Ici v ∩ Icc (-1:ℝ) 1 = Icc (-1:ℝ) 1 := inter_eq_right.mpr (fun x hx => hn.trans hx.1)
      rw [h,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ)≤1),integral_sqrt_one_sub_sq]
    · have h : Ici v ∩ Icc (-1:ℝ) 1 = Icc v 1 := by
        ext x; simp only [Set.mem_inter_iff,Set.mem_Ici,Set.mem_Icc]; constructor
        · intro hx; exact ⟨hx.1,hx.2.2⟩
        · intro hx; exact ⟨hx.1,(lt_of_not_ge hn).le.trans hx.1,hx.2⟩
      rw [heightLaw_real _ measurableSet_Ici,h,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hv']
      by_cases hv0 : 0≤v
      · have hc := cap_tail false hv0 hv'
        rw [Measure.real,hc,ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (by norm_num) V_pos.le)
          (intervalIntegral.integral_nonneg hv' (fun z _ => Real.sqrt_nonneg _)))]
      · exact cap_negative_real (le_of_lt (lt_of_not_ge hn)) (lt_of_not_ge hv0)

#print axioms height_uniform
end DistanceVariance.Height4

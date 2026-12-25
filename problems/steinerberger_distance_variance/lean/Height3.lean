module

public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Tactic

@[expose] public section
noncomputable section
namespace DistanceVariance.Height3
open Set MeasureTheory MeasureTheory.Measure Metric WithLp
open scoped ENNReal Pointwise Topology

abbrev E2 := EuclideanSpace ℝ (Fin 2)
abbrev E3 := WithLp 2 (E2 × ℝ)
abbrev U := sphere (0:E3) 1
def height (u : U) : ℝ := (u : E3).snd

lemma dim3 : Module.finrank ℝ E3 = 3 := by
  rw [(WithLp.linearEquiv 2 ℝ (E2 × ℝ)).finrank_eq]
  rw [Module.finrank_prod,finrank_euclideanSpace_fin,Module.finrank_self]

lemma height_meas : Measurable height := by
  exact ((WithLp.continuous_snd 2 E2 ℝ).comp continuous_subtype_val).measurable

def cut (strict : Bool) (x y : ℝ) : Prop := if strict then x<y else x≤y

def cap (strict : Bool) (v : ℝ) : Set U := {u | cut strict v (height u)}

def cone (strict : Bool) (v : ℝ) : Set E3 :=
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
    have hu : ‖(y:E3)‖=1 := by simp
    have HN : ‖r • (y:E3)‖=r := by rw [norm_smul,Real.norm_of_nonneg hr.1.le,hu,mul_one]
    have Hs : (r • (y:E3)).snd=r*height y := rfl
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
    (volume : Measure E3).toSphere (cap strict v) = 3 * volume (cone strict v) := by
  rw [Measure.toSphere_apply' _ (cap_meas _ _),cone_eq,dim3]; rfl

def split : E2 × ℝ ≃ᵐ E3 := MeasurableEquiv.toLp 2 (E2 × ℝ)

lemma split_sq (y : E2) (z : ℝ) : ‖split (y,z)‖^2 = ‖y‖^2+z^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖y‖^2 + ‖z‖^2 = _
  rw [Real.norm_eq_abs,sq_abs]

lemma split_snd (y : E2) (z : ℝ) : (split (y,z)).snd = z := rfl

def slice (strict : Bool) (v z : ℝ) : Set E2 := {y | split (y,z) ∈ cone strict v}

def P (v z : ℝ) := Real.pi*((z/v)^2-z^2)
def Q (z : ℝ) := Real.pi*(1-z^2)

def density (v : ℝ) : ℝ → ℝ :=
  (Ioo 0 v).indicator (P v) + (Ioo v 1).indicator Q

lemma disk_volume (R : ℝ) (hR : 0≤R) :
    volume (ball (0:E2) R) = ENNReal.ofReal (Real.pi*R^2) := by
  rw [EuclideanSpace.volume_ball_fin_two,← ENNReal.ofReal_pow hR,
    ← ENNReal.ofReal_mul (sq_nonneg _),mul_comm]
lemma closed_disk_volume (R : ℝ) (hR : 0≤R) :
    volume (closedBall (0:E2) R) = ENNReal.ofReal (Real.pi*R^2) := by
  rw [Measure.addHaar_closedBall_eq_addHaar_ball,disk_volume _ hR]

lemma low_slice (strict : Bool) {v z : ℝ} (hv : v≤1) (hz : 0<z) (hzt : z<v) :
    slice strict v z =
      if strict then ball (0:E2) (Real.sqrt ((z/v)^2-z^2))
      else closedBall (0:E2) (Real.sqrt ((z/v)^2-z^2)) := by
  have hvp : 0<v := hz.trans hzt
  have hzv : 0 ≤ z/v := div_nonneg hz.le hvp.le
  have hzv' : z≤z/v := by apply (le_div_iff₀ hvp).mpr; nlinarith
  have hq : z/v<1 := (div_lt_one hvp).mpr hzt
  have hRad : 0≤(z/v)^2-z^2 := sub_nonneg.mpr (pow_le_pow_left₀ hz.le hzv' 2)
  have hN (y : E2) : 0<‖split (y,z)‖ := by
    have H := split_sq y z
    by_contra! h
    have hzero := le_antisymm h (norm_nonneg _)
    rw [hzero] at H
    nlinarith [sq_nonneg ‖y‖,sq_pos_of_pos hz]
  ext y
  change (0<‖split (y,z)‖ ∧ ‖split (y,z)‖<1 ∧ cut strict (v*‖split (y,z)‖) z) ↔ _
  cases strict
  · change (_ ∧ _ ∧ v*‖split (y,z)‖≤z) ↔ _
    change (_ ∧ _ ∧ v*‖split (y,z)‖≤z) ↔ y∈closedBall (0:E2) _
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
    change (_ ∧ _ ∧ v*‖split (y,z)‖<z) ↔ y∈ball (0:E2) _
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
    slice strict v z = ball (0:E2) (Real.sqrt (1-z^2)) := by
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
      have hv : 0<v := hz.trans h
      have hle : z≤z/v := by apply (le_div_iff₀ hv).mpr; nlinarith
      have hRad : 0≤(z/v)^2-z^2 := sub_nonneg.mpr (pow_le_pow_left₀ hz.le hle 2)
      rw [low_slice _ hv1 hz h]
      simp only [density,Pi.add_apply,indicator_of_mem hM,indicator_of_notMem hN,add_zero,P]
      cases strict
      · change volume (closedBall (0:E2) _) = _
        rw [closed_disk_volume _ (Real.sqrt_nonneg _),Real.sq_sqrt hRad]
      · change volume (ball (0:E2) _) = _
        rw [disk_volume _ (Real.sqrt_nonneg _),Real.sq_sqrt hRad]
    · have h' : v<z := lt_of_le_of_ne (le_of_not_gt h) hzv.symm
      have hM : z∉Ioo 0 v := fun H ↦ h H.2
      have hN : z∈Ioo v 1 := ⟨h',hz'⟩
      have hRad : 0≤1-z^2 := by nlinarith [mul_nonneg hz.le (sub_nonneg.mpr hz'.le)]
      rw [high_slice _ hv0 h' hz']
      simp only [density,Pi.add_apply,indicator_of_notMem hM,indicator_of_mem hN,zero_add,Q]
      rw [disk_volume _ (Real.sqrt_nonneg _),Real.sq_sqrt hRad]

lemma density_nonneg {v : ℝ} (hv0 : 0≤v) (hv1 : v≤1) (z : ℝ) : 0≤density v z := by
  apply add_nonneg
  · by_cases h : z∈Ioo 0 v
    · rw [indicator_of_mem h]
      have hv : 0<v := h.1.trans h.2
      have hle : z≤z/v := by apply (le_div_iff₀ hv).mpr; nlinarith [h.1]
      exact mul_nonneg Real.pi_pos.le (sub_nonneg.mpr (pow_le_pow_left₀ h.1.le hle 2))
    · rw [indicator_of_notMem h]
  · by_cases h : z∈Ioo v 1
    · rw [indicator_of_mem h]
      apply mul_nonneg Real.pi_pos.le
      nlinarith [mul_nonneg (hv0.trans h.1.le) (sub_nonneg.mpr h.2.le)]
    · rw [indicator_of_notMem h]

lemma density_integrable {v : ℝ} : Integrable (density v) := by
  have p : IntegrableOn (P v) (Ioo 0 v) :=
    ((show Continuous (P v) by unfold P; fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have q : IntegrableOn Q (Ioo v 1) :=
    ((show Continuous Q by unfold Q; fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  exact (p.integrable_indicator measurableSet_Ioo).add (q.integrable_indicator measurableSet_Ioo)

lemma density_total {v : ℝ} (hv0 : 0≤v) (hv1 : v≤1) :
    (∫ z, density v z) = 2*Real.pi*(1-v)/3 := by
  have p : Integrable ((Ioo 0 v).indicator (P v)) :=
    (((show Continuous (P v) by unfold P; fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  have q : Integrable ((Ioo v 1).indicator Q) :=
    (((show Continuous Q by unfold Q; fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  simp only [density,Pi.add_apply]
  rw [integral_add p q,integral_indicator measurableSet_Ioo,integral_indicator measurableSet_Ioo,
    ← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hv0,← intervalIntegral.integral_of_le hv1]
  have hp : (∫ z in (0:ℝ)..v, P v z)=Real.pi*(v-v^3)/3 := by
    by_cases hv : v=0
    · simp [hv]
    · have H : P v = fun z ↦ (Real.pi*(1/v^2-1))*z^2 := by
        ext z; dsimp [P]; field_simp [hv]
      rw [H,intervalIntegral.integral_const_mul,integral_pow]
      push_cast; field_simp [hv]; ring
  have hq : (∫ z in v..1, Q z)=Real.pi*(2/3-v+v^3/3) := by
    have H : Q = fun z ↦ Real.pi*(1-z^2) := rfl
    rw [H,intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      (intervalIntegrable_const) ((show Continuous (fun z : ℝ => z^2) by fun_prop).intervalIntegrable _ _),intervalIntegral.integral_const,integral_pow]
    simp only [one_pow,smul_eq_mul,mul_one]; ring
  rw [hp,hq]; ring

theorem cap_tail (strict : Bool) {v : ℝ} (hv0 : 0≤v) (hv1 : v≤1) :
    (volume : Measure E3).toSphere (cap strict v) = ENNReal.ofReal (2*Real.pi*(1-v)) := by
  rw [cap_volume]
  have hmp : MeasurePreserving split ((volume : Measure E2).prod (volume : Measure ℝ)) volume :=
    WithLp.volume_preserving_toLp (U:=E2) (V:=ℝ)
  rw [← hmp.measure_preimage_equiv (cone strict v),Measure.prod_apply_symm
    (split.measurable (cone_meas strict v))]
  change 3 * (∫⁻ z : ℝ, volume (slice strict v z)) = _
  rw [lintegral_congr_ae (slice_density_ae strict hv0 hv1),← ofReal_integral_eq_lintegral_ofReal
    density_integrable (ae_of_all _ (density_nonneg hv0 hv1)),density_total hv0 hv1]
  rw [← ENNReal.ofReal_ofNat (n:=3),← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)]
  congr 1; ring


section Isometries
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F]

abbrev USphere (V : Type*) [NormedAddCommGroup V] := sphere (0:V) 1

def sphereMap (g : E ≃ₗᵢ[ℝ] F) : USphere E ≃ᵐ USphere F where
  toFun x := ⟨g x.val, by change dist (g x.val) 0=1; rw [dist_zero_right,g.norm_map]; simp⟩
  invFun x := ⟨g.symm x.val, by change dist (g.symm x.val) 0=1; rw [dist_zero_right,g.symm.norm_map]; simp⟩
  left_inv x := Subtype.ext (g.symm_apply_apply _)
  right_inv x := Subtype.ext (g.apply_symm_apply _)
  measurable_toFun := by
    apply Measurable.subtype_mk
    exact g.continuous.measurable.comp measurable_subtype_coe
  measurable_invFun := by
    apply Measurable.subtype_mk
    exact g.symm.continuous.measurable.comp measurable_subtype_coe

theorem sphereMap_preserving (g : E ≃ₗᵢ[ℝ] F) :
    MeasurePreserving (sphereMap g) (volume : Measure E).toSphere (volume : Measure F).toSphere := by
  refine ⟨(sphereMap g).measurable,?_⟩
  ext s hs
  rw [Measure.map_apply (sphereMap g).measurable hs,Measure.toSphere_apply' _ ((sphereMap g).measurable hs),Measure.toSphere_apply' _ hs,
    g.toLinearEquiv.finrank_eq]
  congr 1
  have H : (Ioo (0:ℝ) 1) • ((↑) '' ((sphereMap g) ⁻¹' s)) =
      g ⁻¹' ((Ioo (0:ℝ) 1) • ((↑) '' s)) := by
    ext x; constructor
    · rintro ⟨r,hr,u,⟨y,hy,rfl⟩,rfl⟩
      exact ⟨r,hr,g (y:E),⟨sphereMap g y,hy,rfl⟩,(g.map_smul r _).symm⟩
    · rintro ⟨r,hr,u,⟨y,hy,rfl⟩,hxy⟩
      let z := (sphereMap g).symm y
      have hz : sphereMap g z=y := (sphereMap g).apply_symm_apply y
      refine ⟨r,hr,(z:E),⟨z,by simpa only [mem_preimage,hz] using hy,rfl⟩,?_⟩
      apply g.injective
      rw [g.map_smul]
      have G : g (z:E)=y := congrArg Subtype.val hz
      rwa [G]
  rw [H]
  have hm : MeasurePreserving g.toMeasurableEquiv (volume : Measure E) volume := g.measurePreserving
  exact hm.measure_preimage_equiv _

end Isometries

lemma sphere_mass : (volume : Measure E3).toSphere univ = ENNReal.ofReal (4*Real.pi) := by
  rw [Measure.toSphere_apply_univ,dim3,InnerProductSpace.volume_ball_of_dim_odd (k:=1) (by rw [dim3]) (0:E3) 1]
  rw [dim3]
  norm_num
  rw [← ENNReal.ofReal_ofNat (n:=3),← ENNReal.ofReal_ofNat (n:=4), ← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3),← ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4)]
  congr 1; ring

lemma height_bound (x : U) : |height x|≤1 := by
  change ‖(x : E3).snd‖≤1
  exact (WithLp.norm_snd_le (p:=2) E2 (x:E3)).trans (by simp)

lemma neg_sphere_height (u : U) : height (sphereMap (LinearIsometryEquiv.neg ℝ (E:=E3)) u) = -height u := rfl

lemma cap_large (strict : Bool) {v : ℝ} (hv : 1<v) : cap strict v=∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro u hu
  have hh := (abs_le.mp (height_bound u)).2
  change cut strict v (height u) at hu
  cases strict
  · exact (not_le_of_gt hv) (hu.trans hh)
  · exact (not_le_of_gt hv) (hu.le.trans hh)

lemma cap_negative (v : ℝ) (hv : v<0) :
    (volume : Measure E3).toSphere (cap false v) =
      ENNReal.ofReal (2*Real.pi*(1+(min 1 (-v)))) := by
  let σ := (volume : Measure E3).toSphere
  let g := sphereMap (LinearIsometryEquiv.neg ℝ (E:=E3))
  have hs : (cap false v)ᶜ = g ⁻¹' cap true (-v) := by
    ext u
    change (¬ v≤height u) ↔ -v<height (g u)
    rw [neg_sphere_height,neg_lt_neg_iff,not_le]
  have H := sphereMap_preserving (LinearIsometryEquiv.neg ℝ (E:=E3))
  have HM : σ ((cap false v)ᶜ)=σ (cap true (-v)) := by
    rw [hs]; exact H.measure_preimage_equiv _
  have hf : σ (cap false v)≠⊤ := measure_ne_top _ _
  have Huniv := measure_add_measure_compl (μ:=σ) (cap_meas false v)
  rw [show σ univ=ENNReal.ofReal (4*Real.pi) from sphere_mass,HM] at Huniv
  by_cases hv1 : -v≤1
  · have hc := cap_tail true (v:=-v) (by linarith) hv1
    change σ (cap true (-v))=_ at hc
    rw [hc] at Huniv
    have Hsum : σ (cap false v) + ENNReal.ofReal (2*Real.pi*(1-(-v))) = ENNReal.ofReal (4*Real.pi) := Huniv
    rw [min_eq_right hv1]
    have hpos : 0≤2*Real.pi*(1-(-v)) := by positivity
    change σ (cap false v) = _
    apply (ENNReal.add_left_inj (a:=ENNReal.ofReal (2*Real.pi*(1-(-v)))) ENNReal.ofReal_ne_top).mp
    rw [Hsum,← ENNReal.ofReal_add (mul_nonneg (by positivity) (by linarith) : 0≤2*Real.pi*(1+(-v))) hpos]
    congr 1; ring
  · have hc := cap_large true (lt_of_not_ge hv1)
    rw [hc,measure_empty,add_zero] at Huniv
    rw [Huniv,min_eq_left (le_of_not_ge hv1)]
    congr 1; ring

theorem height_uniform : Measure.map height (volume : Measure E3).toSphere =
    ENNReal.ofReal (2*Real.pi) • (volume : Measure ℝ).restrict (Icc (-1) 1) := by
  apply Measure.ext_of_Ici
  intro v
  rw [Measure.map_apply height_meas measurableSet_Ici,smul_apply,smul_eq_mul,Measure.restrict_apply measurableSet_Ici]
  change (volume : Measure E3).toSphere (cap false v) =
    ENNReal.ofReal (2*Real.pi) * volume (Ici v ∩ Icc (-1) 1)
  have HI : Ici v ∩ Icc (-1:ℝ) 1 = Icc (max v (-1)) 1 := by
    ext x
    change (v≤x ∧ -1≤x ∧ x≤1) ↔ (max v (-1)≤x ∧ x≤1)
    rw [max_le_iff]; tauto
  rw [HI,Real.volume_Icc,← ENNReal.ofReal_mul (by positivity : 0≤2*Real.pi)]
  by_cases hv0 : 0≤v
  · rw [max_eq_left (by linarith)]
    by_cases hv1 : v≤1
    · rw [cap_tail false hv0 hv1]
    · rw [cap_large false (lt_of_not_ge hv1),measure_empty,ENNReal.ofReal_eq_zero.mpr]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (le_of_not_ge hv1))
  · rw [cap_negative v (lt_of_not_ge hv0)]
    congr 1
    by_cases h : v≤ -1
    · rw [min_eq_left (by linarith),max_eq_right h]; ring
    · rw [min_eq_right (by linarith),max_eq_left (le_of_not_ge h)]; ring

end DistanceVariance.Height3

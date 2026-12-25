module

public import problems.steinerberger_sphere_sequence.lean.Support.SphereMoments

@[expose] public section


noncomputable section
namespace DistanceVariance.GeneralHeight
open DistanceVariance.SphereMoments
open Set MeasureTheory MeasureTheory.Measure Metric WithLp
open scoped ENNReal Pointwise Topology InnerProductSpace

abbrev U (n : ℕ) := sphere (0:Split n) 1
variable {n : ℕ}

def height (u : (U n)) : ℝ := (u : (Split n)).snd

lemma height_meas : Measurable (height (n:=n)) := by
  exact ((WithLp.continuous_snd 2 (Base n) ℝ).comp continuous_subtype_val).measurable

def cut (strict : Bool) (x y : ℝ) : Prop := if strict then x<y else x≤y

def cap (strict : Bool) (v : ℝ) : Set (U n) := {u | cut strict v (height u)}

def cone (strict : Bool) (v : ℝ) : Set (Split n) :=
  {x | 0<‖x‖ ∧ ‖x‖<1 ∧ cut strict (v*‖x‖) x.snd}

lemma cap_meas (strict : Bool) (v : ℝ) : MeasurableSet (cap (n:=n) strict v) := by
  cases strict
  · exact measurableSet_le measurable_const height_meas
  · exact measurableSet_lt measurable_const height_meas

lemma cone_meas (strict : Bool) (v : ℝ) : MeasurableSet (cone (n:=n) strict v) := by
  rw [cone,Set.ofPred_and,Set.ofPred_and]
  apply MeasurableSet.inter (measurableSet_lt measurable_const (by fun_prop))
  apply MeasurableSet.inter (measurableSet_lt (by fun_prop) measurable_const)
  cases strict
  · exact measurableSet_le (by fun_prop) (by fun_prop)
  · exact measurableSet_lt (by fun_prop) (by fun_prop)

lemma cone_eq (strict : Bool) (v : ℝ) :
    (Ioo (0:ℝ) 1) • ((↑) '' cap (n:=n) strict v) = cone (n:=n) strict v := by
  ext x
  constructor
  · rintro ⟨r,hr,u,⟨y,hy,rfl⟩,rfl⟩
    have hu : ‖(y:(Split n))‖=1 := by simp
    have HN : ‖r • (y:(Split n))‖=r := by rw [norm_smul,Real.norm_of_nonneg hr.1.le,hu,mul_one]
    have Hs : (r • (y:(Split n))).snd=r*height y := rfl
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
    let y : (U n) := ⟨r⁻¹ • x,by change dist (r⁻¹ • x) 0=1; rwa [dist_zero_right]⟩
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
    (volume : Measure (Split n)).toSphere (cap (n:=n) strict v) = (↑(n+1):ℝ≥0∞) * volume (cone (n:=n) strict v) := by
  rw [Measure.toSphere_apply' _ (cap_meas (n:=n) _ _),cone_eq,DistanceVariance.SphereMoments.split_dim]

def split : (Base n) × ℝ ≃ᵐ (Split n) := MeasurableEquiv.toLp 2 ((Base n) × ℝ)

lemma split_sq (y : (Base n)) (z : ℝ) : ‖split (y,z)‖^2 = ‖y‖^2+z^2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2]
  change ‖y‖^2 + ‖z‖^2 = _
  rw [Real.norm_eq_abs,sq_abs]

lemma split_snd (y : (Base n)) (z : ℝ) : (split (y,z)).snd = z := rfl

def slice (strict : Bool) (v z : ℝ) : Set (Base n) := {y | split (y,z) ∈ cone (n:=n) strict v}



lemma low_slice (strict : Bool) {v z : ℝ} (hv : v≤1) (hz : 0<z) (hzt : z<v) :
    slice (n:=n) strict v z =
      if strict then ball (0:(Base n)) (Real.sqrt ((z/v)^2-z^2))
      else closedBall (0:(Base n)) (Real.sqrt ((z/v)^2-z^2)) := by
  have hvp : 0<v := hz.trans hzt
  have hzv : 0 ≤ z/v := div_nonneg hz.le hvp.le
  have hzv' : z≤z/v := by apply (le_div_iff₀ hvp).mpr; nlinarith
  have hq : z/v<1 := (div_lt_one hvp).mpr hzt
  have hRad : 0≤(z/v)^2-z^2 := sub_nonneg.mpr (pow_le_pow_left₀ hz.le hzv' 2)
  have hN (y : (Base n)) : 0<‖split (y,z)‖ := by
    have H := split_sq y z
    by_contra! h
    have hzero := le_antisymm h (norm_nonneg _)
    rw [hzero] at H
    nlinarith [sq_nonneg ‖y‖,sq_pos_of_pos hz]
  ext y
  change (0<‖split (y,z)‖ ∧ ‖split (y,z)‖<1 ∧ cut strict (v*‖split (y,z)‖) z) ↔ _
  cases strict
  · change (_ ∧ _ ∧ v*‖split (y,z)‖≤z) ↔ _
    change (_ ∧ _ ∧ v*‖split (y,z)‖≤z) ↔ y∈closedBall (0:(Base n)) _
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
    change (_ ∧ _ ∧ v*‖split (y,z)‖<z) ↔ y∈ball (0:(Base n)) _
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
    slice (n:=n) strict v z = ball (0:(Base n)) (Real.sqrt (1-z^2)) := by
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
    slice (n:=n) strict v z = ∅ := by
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




def V (n : ℕ) := volume.real (ball (0:Base n) 1)
def P (n : ℕ) (v z : ℝ) := (Real.sqrt ((z/v)^2-z^2))^n
def Q (n : ℕ) (z : ℝ) := (Real.sqrt (1-z^2))^n
def density (n : ℕ) (v : ℝ) : ℝ → ℝ :=
  (Ioo 0 v).indicator (P n v) + (Ioo v 1).indicator (Q n)

lemma disk_volume (hn : 0<n) (R : ℝ) (hR : 0≤R) :
    volume (ball (0:Base n) R) = ENNReal.ofReal (R^n*V n) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have H := Measure.addHaar_ball_mul (volume : Measure (Base n)) (0:Base n) hR 1
  rw [mul_one,finrank_euclideanSpace_fin] at H
  rw [H,V,ENNReal.ofReal_mul (pow_nonneg hR _),measureReal_def,ENNReal.ofReal_toReal measure_ball_lt_top.ne]
lemma closed_disk_volume (hn : 0<n) (R : ℝ) (hR : 0≤R) :
    volume (closedBall (0:Base n) R) = ENNReal.ofReal (R^n*V n) := by
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  rw [Measure.addHaar_closedBall_eq_addHaar_ball,disk_volume hn R hR]

lemma slice_density_ae (strict : Bool) (hn : 0<n) {v : ℝ} (hv0 : 0≤v) (hv1 : v≤1) :
    ∀ᵐ z : ℝ ∂volume, volume (slice (n:=n) strict v z) = ENNReal.ofReal (V n*density n v z) := by
  have neq (q : ℝ) : ∀ᵐ z : ℝ ∂volume, z≠q := by simp [ae_iff]
  filter_upwards [neq 0,neq v,neq 1] with z hz0 hzv hz1
  by_cases hn' : z<0
  · rw [outer_slice _ hv0 (Or.inl hn')]
    have H₁ : z∉Ioo 0 v := fun h ↦ not_lt_of_ge hn'.le h.1
    have H₂ : z∉Ioo v 1 := fun h ↦ not_lt_of_ge (hn'.le.trans hv0) h.1
    simp [density,indicator_of_notMem H₁,indicator_of_notMem H₂]
  by_cases hp : 1<z
  · rw [outer_slice _ hv0 (Or.inr hp)]
    have H₁ : z∉Ioo 0 v := fun h ↦ not_lt_of_ge (hv1.trans hp.le) h.2
    have H₂ : z∉Ioo v 1 := fun h ↦ not_lt_of_ge hp.le h.2
    simp [density,indicator_of_notMem H₁,indicator_of_notMem H₂]
  · have hz : 0<z := lt_of_le_of_ne (le_of_not_gt hn') (Ne.symm hz0)
    have hz' : z<1 := lt_of_le_of_ne (le_of_not_gt hp) hz1
    by_cases h : z<v
    · have hM : z∈Ioo 0 v := ⟨hz,h⟩
      have hN : z∉Ioo v 1 := fun H ↦ not_lt_of_ge h.le H.1
      rw [low_slice _ hv1 hz h]
      simp only [density,Pi.add_apply,indicator_of_mem hM,indicator_of_notMem hN,add_zero,P]
      cases strict
      · change volume (closedBall (0:Base n) _) = _
        rw [closed_disk_volume hn _ (Real.sqrt_nonneg _),mul_comm]
      · change volume (ball (0:Base n) _) = _
        rw [disk_volume hn _ (Real.sqrt_nonneg _),mul_comm]
    · have h' : v<z := lt_of_le_of_ne (le_of_not_gt h) hzv.symm
      have hM : z∉Ioo 0 v := fun H ↦ h H.2
      have hN : z∈Ioo v 1 := ⟨h',hz'⟩
      rw [high_slice _ hv0 h' hz']
      simp only [density,Pi.add_apply,indicator_of_notMem hM,indicator_of_mem hN,zero_add,Q]
      rw [disk_volume hn _ (Real.sqrt_nonneg _),mul_comm]

lemma density_nonneg (n : ℕ) (v z : ℝ) : 0≤density n v z := by
  apply add_nonneg
  · by_cases h : z∈Ioo 0 v
    · rw [indicator_of_mem h]; exact pow_nonneg (Real.sqrt_nonneg _) _
    · rw [indicator_of_notMem h]
  · by_cases h : z∈Ioo v 1
    · rw [indicator_of_mem h]; exact pow_nonneg (Real.sqrt_nonneg _) _
    · rw [indicator_of_notMem h]

lemma density_integrable (n : ℕ) (v : ℝ) : Integrable (density n v) := by
  have p : IntegrableOn (P n v) (Ioo 0 v) :=
    ((show Continuous (P n v) by unfold P; fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  have q : IntegrableOn (Q n) (Ioo v 1) :=
    ((show Continuous (Q n) by unfold Q; fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self
  exact (p.integrable_indicator measurableSet_Ioo).add (q.integrable_indicator measurableSet_Ioo)

lemma density_total (n : ℕ) {v : ℝ} (hv0 : 0≤v) (hv1 : v≤1) :
    (∫ z, density n v z) = v * Q n v/((n:ℝ)+1) + ∫ z in v..1,Q n z := by
  have p : Integrable ((Ioo 0 v).indicator (P n v)) :=
    (((show Continuous (P n v) by unfold P; fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  have q : Integrable ((Ioo v 1).indicator (Q n)) :=
    (((show Continuous (Q n) by unfold Q; fun_prop).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioo_subset_Icc_self).integrable_indicator measurableSet_Ioo
  simp only [density,Pi.add_apply]
  rw [integral_add p q,integral_indicator measurableSet_Ioo,integral_indicator measurableSet_Ioo,
    ← integral_Ioc_eq_integral_Ioo,← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hv0,← intervalIntegral.integral_of_le hv1]
  congr 1
  by_cases hv : v=0
  · simp [hv]
  have hvp : 0<v := lt_of_le_of_ne hv0 (Ne.symm hv)
  have he : Set.EqOn (P n v) (fun z : ℝ ↦ ((Real.sqrt (1-v^2)/v)^n)*z^n) (Icc 0 v) := by
    intro z hz
    unfold P
    have H : (z/v)^2-z^2 = (z/v)^2*(1-v^2) := by field_simp [hv]
    rw [H,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (div_nonneg hz.1 hv0)]
    have Hmul : z/v*Real.sqrt (1-v^2) = Real.sqrt (1-v^2)/v*z := by ring
    rw [Hmul,mul_pow]
  rw [intervalIntegral.integral_congr (fun z hz ↦ he (by rwa [uIcc_of_le hv0] at hz)),
    intervalIntegral.integral_const_mul,integral_pow]
  simp only [zero_pow (Nat.succ_ne_zero _),sub_zero,Q,div_pow,pow_succ]
  field_simp [hv]

lemma byparts (n : ℕ) (hn : 2≤n) {v : ℝ} (hv0 : 0≤v) (hv1 : v≤1) :
    v*Q n v+((n:ℝ)+1)*(∫ z in v..1,Q n z) = (n:ℝ)*(∫ z in v..1,Q (n-2) z) := by
  let F : ℝ → ℝ := fun z ↦ z*Q n z
  let G : ℝ → ℝ := fun z ↦ ((n:ℝ)+1)*Q n z-(n:ℝ)*Q (n-2) z
  have hD (z : ℝ) (hz : z∈Ioo v 1) : HasDerivAt F (G z) z := by
    have hpos : 0<1-z^2 := by nlinarith [mul_pos (show 0<1-z by linarith [hz.2]) (show 0<1+z by linarith [hz.1,hv0])]
    have h₁ := (Real.hasDerivAt_sqrt hpos.ne').comp z ((hasDerivAt_const z (1:ℝ)).sub (hasDerivAt_pow 2 z))
    have h₂ := (hasDerivAt_id z).mul (h₁.pow n)
    have h3 : n-1 = n-2+1 := by omega
    convert h₂ using 1
    · ext w; rfl
    unfold G Q
    change ((n:ℝ)+1)*(Real.sqrt (1-z^2))^n-(n:ℝ)*(Real.sqrt (1-z^2))^(n-2) =
      1*(Real.sqrt (1-z^2))^n + z*((n:ℝ)*(Real.sqrt (1-z^2))^(n-1)*(1/(2*Real.sqrt (1-z^2))*(0-(2:ℝ)*z^(2-1))))
    rw [h3,pow_succ (Real.sqrt (1-z^2)) (n-2)]
    have hnon : Real.sqrt (1-z^2)≠0 := (Real.sqrt_pos.mpr hpos).ne'
    have hsq := Real.sq_sqrt hpos.le
    have hh : (Real.sqrt (1-z^2))^n = (Real.sqrt (1-z^2))^(n-2)*(1-z^2) := by
      nth_rw 1 [show n=n-2+2 by omega]
      rw [pow_add,hsq]
    rw [hh]
    simp
    field_simp [hnon]
    ring
  have Hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv1
    (show ContinuousOn F (Icc v 1) from (show Continuous F by unfold F Q; fun_prop).continuousOn)
    hD ((show Continuous G by unfold G Q; fun_prop).intervalIntegrable _ _)
  have hQ : Q n 1=0 := by simp [Q,show n≠0 by omega]
  dsimp [G,F] at Hi
  rw [hQ,mul_zero,zero_sub,intervalIntegral.integral_sub
      ((show Continuous (fun z ↦ ((n:ℝ)+1)*Q n z) by unfold Q; fun_prop).intervalIntegrable _ _)
      ((show Continuous (fun z ↦ (n:ℝ)*Q (n-2) z) by unfold Q; fun_prop).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul] at Hi
  linarith


theorem cap_tail_general (strict : Bool) (hn : 2≤n) {v : ℝ} (hv0 : 0≤v) (hv1 : v≤1) :
    (volume : Measure (Split n)).toSphere (cap strict v) =
      ENNReal.ofReal ((n:ℝ)*V n*(∫ z in v..1,Q (n-2) z)) := by
  rw [cap_volume]
  have hmp : MeasurePreserving (split (n:=n)) ((volume : Measure (Base n)).prod (volume : Measure ℝ)) volume :=
    WithLp.volume_preserving_toLp (U:=Base n) (V:=ℝ)
  rw [← hmp.measure_preimage_equiv (cone (n:=n) strict v),Measure.prod_apply_symm
    (split.measurable (cone_meas strict v))]
  change ↑(n+1)*(∫⁻ z : ℝ, volume (slice (n:=n) strict v z))=_
  rw [lintegral_congr_ae (slice_density_ae strict (by omega : 0<n) hv0 hv1),← ofReal_integral_eq_lintegral_ofReal
    ((density_integrable n v).const_mul (V n)) (ae_of_all _ (fun z ↦ mul_nonneg (show 0≤V n from measureReal_nonneg) (density_nonneg n v z))),
    integral_const_mul,density_total n hv0 hv1,← ENNReal.ofReal_natCast (n+1), ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  congr 1
  push_cast
  have H := byparts n hn hv0 hv1
  have hd : (n:ℝ)+1≠0 := by positivity
  field_simp [hd]
  linear_combination V n * H

def T (n : ℕ) : ℝ := ∫ z in (-1:ℝ)..1,Q (n-2) z

lemma T_pos (n : ℕ) : 0<T n := by
  change 0<∫ z in (-1:ℝ)..1, (Real.sqrt (1-z^2))^(n-2)
  simpa [DistanceVariance.HighDimBeta.K] using DistanceVariance.HighDimBeta.K_pos (n-2)

lemma Q_even (n : ℕ) (z : ℝ) : Q n (-z)=Q n z := by simp [Q]

lemma Q_sym_integral (n : ℕ) (v : ℝ) :
    (∫ z in (-1:ℝ)..(-v),Q n z) = ∫ z in v..1,Q n z := by
  have H := intervalIntegral.integral_comp_neg (f:=Q n) (a:=v) (b:=1)
  simp_rw [Q_even] at H
  exact H.symm

lemma sphere_mass_pre (n : ℕ) (hn : 2≤n) :
    (volume : Measure (Split n)).toSphere univ = ENNReal.ofReal ((n:ℝ)*V n*T n) := by
  let σ := (volume : Measure (Split n)).toSphere
  let g := DistanceVariance.Height3.sphereMap (LinearIsometryEquiv.neg ℝ (E:=Split n))
  have hs : (cap (n:=n) false 0)ᶜ = g ⁻¹' cap true 0 := by
    ext u; change (¬ 0≤height u) ↔ 0< -height u
    exact ⟨fun h ↦ neg_pos.mpr (lt_of_not_ge h),fun h ↦ not_le_of_gt (neg_pos.mp h)⟩
  have H := DistanceVariance.Height3.sphereMap_preserving (LinearIsometryEquiv.neg ℝ (E:=Split n))
  have HM : σ ((cap false 0)ᶜ)=σ (cap true 0) := by rw [hs]; exact H.measure_preimage_equiv _
  have Huniv := measure_add_measure_compl (μ:=σ) (cap_meas false 0)
  rw [HM,cap_tail_general false hn le_rfl zero_le_one,cap_tail_general true hn le_rfl zero_le_one] at Huniv
  rw [← Huniv,← ENNReal.ofReal_add]
  · congr 1
    have H := Q_sym_integral (n-2) 0
    rw [neg_zero] at H
    have Hsum := intervalIntegral.integral_add_adjacent_intervals
      ((show Continuous (Q (n-2)) by unfold Q; fun_prop).intervalIntegrable (μ:=volume) (-1:ℝ) 0)
      ((show Continuous (Q (n-2)) by unfold Q; fun_prop).intervalIntegrable (μ:=volume) (0:ℝ) 1)
    rw [H] at Hsum
    unfold T
    rw [← Hsum]; ring
  all_goals
    apply mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (show 0≤V n from measureReal_nonneg))
    exact intervalIntegral.integral_nonneg zero_le_one (fun _ _ ↦ pow_nonneg (Real.sqrt_nonneg _) _)


lemma V_pos (n : ℕ) : 0<V n := ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
lemma mass_pos (n : ℕ) (hn : 2≤n) : 0<(n:ℝ)*V n*T n := by
  have H := V_pos n
  have H' := T_pos n
  positivity

lemma height_bound (x : U n) : |height x|≤1 := by
  change ‖(x : Split n).snd‖≤1
  exact (WithLp.norm_snd_le (p:=2) (Base n) (x:Split n)).trans (by simp)

lemma cap_large (strict : Bool) {v : ℝ} (hv : 1<v) : cap (n:=n) strict v=∅ := by
  apply Set.eq_empty_iff_forall_notMem.2
  intro u hu
  have hh := (abs_le.mp (height_bound u)).2
  change cut strict v (height u) at hu
  cases strict
  · exact (not_le_of_gt hv) (hu.trans hh)
  · exact (not_le_of_gt hv) (hu.le.trans hh)

lemma cap_small {v : ℝ} (hv : v< -1) : cap (n:=n) false v=univ := by
  ext u; change v≤height u ↔ True
  exact iff_true_intro (hv.le.trans (abs_le.mp (height_bound u)).1)

lemma cap_neg_mid (hn : 2≤n) {v : ℝ} (hvm : -1≤v) (hv0 : v<0) :
    (volume : Measure (Split n)).toSphere (cap false v) =
    ENNReal.ofReal ((n:ℝ)*V n*(∫ z in v..1,Q (n-2) z)) := by
  let σ := (volume : Measure (Split n)).toSphere
  let g := DistanceVariance.Height3.sphereMap (LinearIsometryEquiv.neg ℝ (E:=Split n))
  have hs : (cap (n:=n) false v)ᶜ = g ⁻¹' cap true (-v) := by
    ext u; change (¬ v≤height u) ↔ -v< -height u
    rw [neg_lt_neg_iff,not_le]
  have HM : σ ((cap false v)ᶜ)=σ (cap true (-v)) := by
    rw [hs]; exact (DistanceVariance.Height3.sphereMap_preserving (LinearIsometryEquiv.neg ℝ (E:=Split n))).measure_preimage_equiv _
  have Huniv := measure_add_measure_compl (μ:=σ) (cap_meas false v)
  rw [HM,cap_tail_general true hn (by linarith : 0≤ -v) (by linarith : -v≤1),sphere_mass_pre n hn] at Huniv
  have hsym := Q_sym_integral (n-2) (-v)
  rw [neg_neg] at hsym
  have Hsum := intervalIntegral.integral_add_adjacent_intervals
    ((show Continuous (Q (n-2)) by unfold Q; fun_prop).intervalIntegrable (μ:=volume) (-1:ℝ) v)
    ((show Continuous (Q (n-2)) by unfold Q; fun_prop).intervalIntegrable (μ:=volume) v 1)
  have heq : T n = (∫ z in v..1,Q (n-2) z)+(∫ z in -v..1,Q (n-2) z) := by
    unfold T
    rw [← Hsum,hsym]; ring
  change σ (cap false v)=_
  apply (ENNReal.add_left_inj (a:=ENNReal.ofReal ((n:ℝ)*V n*(∫ z in -v..1,Q (n-2) z))) ENNReal.ofReal_ne_top).mp
  have hi {x : ℝ} (h : x≤1) : 0≤(∫ z in x..1,Q (n-2) z) :=
    intervalIntegral.integral_nonneg h (fun _ _ ↦ pow_nonneg (Real.sqrt_nonneg _) _)
  rw [Huniv,← ENNReal.ofReal_add (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (show 0≤V n from measureReal_nonneg)) (hi (by linarith : v≤1)))
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (show 0≤V n from measureReal_nonneg)) (hi (by linarith : -v≤1)))]
  congr 1; rw [heq]; ring

theorem cap_mid (hn : 2≤n) {v : ℝ} (hvm : -1≤v) (hv1 : v≤1) :
    (volume : Measure (Split n)).toSphere (cap false v) =
    ENNReal.ofReal ((n:ℝ)*V n*(∫ z in v..1,Q (n-2) z)) := by
  by_cases hv : 0≤v
  · exact cap_tail_general false hn hv hv1
  · exact cap_neg_mid hn hvm (lt_of_not_ge hv)

lemma weightedLaw_tail (m : ℕ) {v : ℝ} (hvm : -1≤v) (hv1 : v≤1) :
    DistanceVariance.HighDimBeta.weightedLaw m (Ici v) =
    ENNReal.ofReal ((∫ z in v..1,Q m z)/DistanceVariance.HighDimBeta.K m 0) := by
  rw [DistanceVariance.HighDimBeta.weightedLaw,withDensity_apply _ measurableSet_Ici,restrict_restrict measurableSet_Ici]
  have H : Ici v ∩ Ioc (-1:ℝ) 1 =ᵐ[(volume : Measure ℝ)] Icc v 1 := by
    have H' : (∀ᵐ x : ℝ ∂volume, x≠(-1)) := by simp [ae_iff]
    filter_upwards [H'] with z hz
    change (v≤z ∧ -1<z ∧ z≤1) ↔ (v≤z ∧ z≤1)
    constructor
    · exact fun H ↦ ⟨H.1,H.2.2⟩
    · intro H; exact ⟨H.1,lt_of_le_of_ne (hvm.trans H.1) hz.symm,H.2⟩
  rw [restrict_congr_set H]
  change (∫⁻ z in Icc v 1, ENNReal.ofReal (Q m z/DistanceVariance.HighDimBeta.K m 0)) = _
  rw [← ofReal_integral_eq_lintegral_ofReal
    (((show Continuous (fun z : ℝ ↦ Q m z/DistanceVariance.HighDimBeta.K m 0) by unfold Q; fun_prop).continuousOn.integrableOn_compact isCompact_Icc))
    (ae_of_all _ (fun z ↦ div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (DistanceVariance.HighDimBeta.K_pos m).le)),
    integral_div,integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hv1]

theorem height_law (n : ℕ) (hn : 2≤n) :
    Measure.map (height (n:=n)) (volume : Measure (Split n)).toSphere =
    ENNReal.ofReal ((n:ℝ)*V n*T n) • DistanceVariance.HighDimBeta.weightedLaw (n-2) := by
  have := DistanceVariance.HighDimBeta.law_prob (n-2)
  apply Measure.ext_of_Ici
  intro v
  rw [Measure.map_apply height_meas measurableSet_Ici,smul_apply,smul_eq_mul]
  change (volume : Measure (Split n)).toSphere (cap false v)=_
  by_cases hlt : v< -1
  · rw [cap_small hlt,sphere_mass_pre n hn]
    have H : (DistanceVariance.HighDimBeta.weightedLaw (n-2)) (Ici v)=1 := by
      have H : Ici v =ᵐ[DistanceVariance.HighDimBeta.weightedLaw (n-2)] (univ : Set ℝ) := by
        filter_upwards [DistanceVariance.HighDimBeta.law_support (n-2)] with z hz
        exact iff_true_intro (hlt.le.trans (abs_le.mp hz).1)
      rw [measure_congr H,measure_univ]
    rw [H,mul_one]
  by_cases hgt : 1<v
  · rw [cap_large false hgt,measure_empty]
    have H : DistanceVariance.HighDimBeta.weightedLaw (n-2) (Ici v)=0 := by
      apply measure_eq_zero_iff_ae_notMem.mpr
      filter_upwards [DistanceVariance.HighDimBeta.law_support (n-2)] with z hz
      exact fun h ↦ not_le_of_gt hgt (h.trans (abs_le.mp hz).2)
    rw [H,mul_zero]
  · have hlo := le_of_not_gt hlt
    have hhi := le_of_not_gt hgt
    rw [cap_mid hn hlo hhi,weightedLaw_tail _ hlo hhi,← ENNReal.ofReal_mul (mass_pos n hn).le]
    have hT : T n=DistanceVariance.HighDimBeta.K (n-2) 0 := by
      simp [T,Q,DistanceVariance.HighDimBeta.K]
    congr 1; rw [← hT]
    field_simp [(T_pos n).ne']

theorem sphere_beta_law (m : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (hd : Module.finrank ℝ E=m+3) (e : E) (he : ‖e‖=1) :
    Measure.map (fun u : sphere (0:E) 1 ↦ ⟪e,(u:E)⟫_ℝ)
      (((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere) =
    DistanceVariance.HighDimBeta.weightedLaw m := by
  let n := m+2
  have hn : 2≤n := by dsimp [n]; omega
  have hd' : Module.finrank ℝ E=n+1 := by dsimp [n]; omega
  let g := orientedIso n hd' e
  have H := DistanceVariance.Height3.sphereMap_preserving g
  have hMass := H.measure_preimage_equiv univ
  rw [preimage_univ,sphere_mass_pre n hn] at hMass
  have M : (fun u : sphere (0:E) 1 ↦ ⟪e,(u:E)⟫_ℝ) = height ∘ DistanceVariance.Height3.sphereMap g := by
    funext u
    change ⟪e,(u:E)⟫_ℝ = (g (u:E)).snd
    rw [← axis_inner,← orientedIso_axis n hd' e he]
    exact (g.inner_map_map _ _).symm
  rw [Measure.map_smul _ (by fun_prop),M,← Measure.map_map height_meas (DistanceVariance.Height3.sphereMap g).measurable,H.map_eq,height_law n hn,hMass,smul_smul]
  rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr (mass_pos n hn)).ne' ENNReal.ofReal_ne_top,one_smul]
  rfl

#print axioms sphere_beta_law

end DistanceVariance.GeneralHeight

module

public import problems.steinerberger_sphere_sequence.lean.Support.EuclideanNegativeType
public import problems.steinerberger_sphere_sequence.lean.Support.GeneralHeight
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.Tactic

@[expose] public section


noncomputable section
namespace SphereSequence
open Set MeasureTheory Metric Filter
open scoped ENNReal NNReal RealInnerProductSpace BigOperators

section Generic
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [CompactSpace X] [SecondCountableTopology X]

/-- Bilinear cross-energy of positive finite measures, on a compact metric space. -/
def crossEnergy (a : ℝ) (μ ν : Measure X) : ℝ :=
  ∫ z : X × X, dist z.1 z.2 ^ a ∂μ.prod ν

def mixedEnergy (a : ℝ) (μ ν μ' ν' : Measure X) : ℝ :=
  crossEnergy a μ μ' - crossEnergy a μ ν' - crossEnergy a ν μ' + crossEnergy a ν ν'

def defect (a : ℝ) (μ ν : Measure X) : ℝ := -mixedEnergy a μ ν μ ν

theorem kernel_integrable (a : ℝ) (ha : 0 ≤ a) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (fun z : X × X => dist z.1 z.2 ^ a) (μ.prod ν) :=
  ((Real.continuous_rpow_const ha).comp (continuous_fst.dist continuous_snd)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

theorem cross_iterated (a : ℝ) (ha : 0 ≤ a) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    crossEnergy a μ ν = ∫ x, ∫ y, dist x y ^ a ∂ν ∂μ :=
  integral_prod _ (kernel_integrable a ha μ ν)

omit [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] in
theorem cross_symm (a : ℝ) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    crossEnergy a μ ν = crossEnergy a ν μ := by
  unfold crossEnergy
  have H := integral_prod_swap (μ:=μ) (ν:=ν) (fun z : X × X => dist z.1 z.2 ^ a)
  simpa only [Prod.fst_swap, Prod.snd_swap, dist_comm] using H.symm

theorem cross_add_left (a : ℝ) (ha : 0 ≤ a) (μ μ' ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure μ'] [IsFiniteMeasure ν] :
    crossEnergy a (μ + μ') ν = crossEnergy a μ ν + crossEnergy a μ' ν := by
  unfold crossEnergy
  rw [Measure.add_prod, integral_add_measure (kernel_integrable _ ha _ _) (kernel_integrable _ ha _ _)]

theorem cross_add_right (a : ℝ) (ha : 0 ≤ a) (μ ν ν' : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ν'] :
    crossEnergy a μ (ν + ν') = crossEnergy a μ ν + crossEnergy a μ ν' := by
  unfold crossEnergy
  rw [Measure.prod_add, integral_add_measure (kernel_integrable _ ha _ _) (kernel_integrable _ ha _ _)]

omit [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] in
theorem cross_smul_left (a : ℝ) (c : ℝ≥0∞) (μ ν : Measure X) [IsFiniteMeasure ν] :
    crossEnergy a (c • μ) ν = c.toReal * crossEnergy a μ ν := by
  simp [crossEnergy, Measure.prod_smul_left, integral_smul_measure, smul_eq_mul]

omit [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] in
theorem cross_smul_right (a : ℝ) (c : ℝ≥0) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    crossEnergy a μ (c • ν) = c * crossEnergy a μ ν := by
  rw [cross_symm a μ (c • ν), ENNReal.smul_def, cross_smul_left, cross_symm a ν μ]
  simp

omit [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] in
theorem mixed_symm (a : ℝ) (μ ν μ' ν' : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure μ'] [IsFiniteMeasure ν'] :
    mixedEnergy a μ ν μ' ν' = mixedEnergy a μ' ν' μ ν := by
  unfold mixedEnergy
  rw [cross_symm a μ μ', cross_symm a μ ν', cross_symm a ν μ', cross_symm a ν ν']
  ring

theorem mixed_add (a : ℝ) (ha : 0 ≤ a) (μ ν μ' ν' μ'' ν'' : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure μ'] [IsFiniteMeasure ν']
    [IsFiniteMeasure μ''] [IsFiniteMeasure ν''] :
    mixedEnergy a (μ+μ') (ν+ν') μ'' ν'' =
      mixedEnergy a μ ν μ'' ν'' + mixedEnergy a μ' ν' μ'' ν'' := by
  unfold mixedEnergy
  simp only [cross_add_left a ha]
  ring

omit [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] in
theorem mixed_smul (a : ℝ) (c : ℝ≥0) (μ ν μ' ν' : Measure X)
    [IsFiniteMeasure μ'] [IsFiniteMeasure ν'] :
    mixedEnergy a (c • μ) (c • ν) μ' ν' = c * mixedEnergy a μ ν μ' ν' := by
  unfold mixedEnergy
  simp only [ENNReal.smul_def,cross_smul_left, ENNReal.coe_toReal]
  ring

omit [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] in
theorem mixed_flip (a : ℝ) (μ ν μ' ν' : Measure X) :
    mixedEnergy a ν μ μ' ν' = -mixedEnergy a μ ν μ' ν' := by
  unfold mixedEnergy; ring

omit [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] in
theorem defect_alt (a : ℝ) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    defect a μ ν = 2*crossEnergy a μ ν - crossEnergy a μ μ - crossEnergy a ν ν := by
  unfold defect mixedEnergy
  rw [cross_symm a ν μ]; ring

theorem defect_add (a : ℝ) (ha : 0 ≤ a) (μ ν μ' ν' : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure μ'] [IsFiniteMeasure ν'] :
    defect a (μ+μ') (ν+ν') =
      defect a μ ν + defect a μ' ν' - 2*mixedEnergy a μ ν μ' ν' := by
  unfold defect
  rw [mixed_add a ha, mixed_symm a μ ν, mixed_add a ha, mixed_symm a μ' ν' (μ+μ') (ν+ν'),
      mixed_add a ha, mixed_symm a μ' ν' μ ν]
  ring

omit [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] in
theorem defect_smul (a : ℝ) (c : ℝ≥0) (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    defect a (c • μ) (c • ν) = (c:ℝ)^2 * defect a μ ν := by
  unfold defect
  rw [mixed_smul, mixed_symm a μ ν, mixed_smul, mixed_symm a μ ν]
  ring

omit [BorelSpace X] [CompactSpace X] [SecondCountableTopology X] in
theorem defect_flip (a : ℝ) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    defect a ν μ = defect a μ ν := by
  rw [defect_alt,defect_alt,cross_symm a ν μ]; ring

/-- Negative type for arbitrary finite measures, where the two masses agree. -/
def NegativeType (a : ℝ) : Prop :=
  ∀ (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
    μ univ = ν univ → 0 ≤ defect a μ ν

theorem defect_triangle (a : ℝ) (ha : 0 ≤ a) (hneg : NegativeType (X:=X) a)
    (μ ν μ' ν' : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure μ'] [IsFiniteMeasure ν']
    (h : μ univ = ν univ) (h' : μ' univ = ν' univ) :
    Real.sqrt (defect a (μ+μ') (ν+ν')) ≤
      Real.sqrt (defect a μ ν) + Real.sqrt (defect a μ' ν') := by
  let A := defect a μ ν
  let B := defect a μ' ν'
  let C := mixedEnergy a μ ν μ' ν'
  have hA : 0 ≤ A := hneg μ ν h
  have hB : 0 ≤ B := hneg μ' ν' h'
  have poly (t : ℝ) : 0 ≤ A + B*t^2 - 2*C*t := by
    by_cases ht : 0 ≤ t
    · let c : ℝ≥0 := ⟨t,ht⟩
      have hh := hneg (μ+c•μ') (ν+c•ν') (by simp [h,h'])
      rw [defect_add a ha,defect_smul, mixed_symm a μ ν, mixed_smul,
        mixed_symm a μ' ν' μ ν] at hh
      change 0 ≤ A + t^2*B - 2*(t*C) at hh
      linarith
    · let c : ℝ≥0 := ⟨-t, by linarith⟩
      have hh := hneg (μ+c•ν') (ν+c•μ') (by simp [h,h'])
      rw [defect_add a ha,defect_smul,defect_flip a μ' ν',mixed_symm a μ ν,mixed_smul,
        mixed_flip,mixed_symm a μ' ν' μ ν] at hh
      change 0 ≤ A + (-t)^2*B - 2*((-t)*(-C)) at hh
      nlinarith
  have hc : C^2 ≤ A*B := by
    by_cases hb : B=0
    · by_contra! hbad
      have hn : C ≠ 0 := by intro hh; simp [hb,hh] at hbad
      have z := poly ((A+1)/(2*C))
      rw [hb,zero_mul,add_zero] at z
      have he : 2*C*((A+1)/(2*C)) = A+1 := by field_simp
      linarith
    · have hp : 0<B := lt_of_le_of_ne hB (Ne.symm hb)
      have z := poly (C/B)
      have he : (A+B*(C/B)^2 - 2*C*(C/B))*B = A*B-C^2 := by field_simp; ring
      have z' := mul_nonneg z hB
      rw [he] at z'
      linarith
  have hC : -C ≤ Real.sqrt A * Real.sqrt B := by
    have hs := Real.sq_sqrt hA
    have ht := Real.sq_sqrt hB
    by_contra! hh
    have hz : 0 ≤ Real.sqrt A * Real.sqrt B := by positivity
    have hsq := sq_lt_sq' (by linarith [hz,hh]) hh
    rw [mul_pow,Real.sq_sqrt hA,Real.sq_sqrt hB] at hsq
    nlinarith
  have he : defect a (μ+μ') (ν+ν') ≤ (Real.sqrt A + Real.sqrt B)^2 := by
    rw [defect_add a ha]
    change A+B-2*C ≤ _
    nlinarith [Real.sq_sqrt hA,Real.sq_sqrt hB]
  calc
    Real.sqrt (defect a (μ+μ') (ν+ν')) ≤ Real.sqrt ((Real.sqrt A + Real.sqrt B)^2) := Real.sqrt_le_sqrt he
    _ = _ := Real.sqrt_sq (by positivity)

end Generic

abbrev E3 := EuclideanSpace ℝ (Fin 3)
abbrev Sphere3 := Metric.sphere (0:E3) 1

instance sphereCompact : CompactSpace Sphere3 :=
  isCompact_iff_compactSpace.mp (isCompact_sphere _ _)

def sigma : Measure Sphere3 :=
  (((volume : Measure E3).toSphere) univ)⁻¹ • (volume : Measure E3).toSphere

instance sigma_probability : IsProbabilityMeasure sigma := by
  unfold sigma
  rw [isProbabilityMeasure_iff,smul_apply,smul_eq_mul,
    ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.mpr ((volume : Measure E3).toSphere_ne_zero))
      (measure_ne_top _ _)]

theorem sphere_norm (p : Sphere3) : ‖(p:E3)‖=1 := by simp

theorem sphere_negative_type_one : NegativeType (X:=Sphere3) 1 := by
  intro μ ν _ _ h
  by_cases hz : μ univ = 0
  · have hm := Measure.measure_univ_eq_zero.mp hz
    have hn := Measure.measure_univ_eq_zero.mp (h.symm.trans hz)
    simp [hm, hn, defect, mixedEnergy, crossEnergy]
  let c : ℝ≥0 := ((μ univ)⁻¹).toNNReal
  have hc : 0 < (c:ℝ) := by
    change 0 < ((μ univ)⁻¹).toReal
    rw [ENNReal.toReal_inv]
    exact inv_pos.mpr (ENNReal.toReal_pos hz (measure_ne_top _ _))
  let μ' : Measure E3 := (c • μ).map Subtype.val
  let ν' : Measure E3 := (c • ν).map Subtype.val
  have hp (ξ : Measure Sphere3) [IsFiniteMeasure ξ] (hx : ξ univ = μ univ) :
      IsProbabilityMeasure ((c • ξ).map (Subtype.val : Sphere3 → E3)) := by
    rw [isProbabilityMeasure_iff,Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
      preimage_univ, ENNReal.smul_def, smul_apply, smul_eq_mul, hx]
    have eq : (c:ℝ≥0∞) = (μ univ)⁻¹ := by
      exact ENNReal.coe_toNNReal (ENNReal.inv_ne_top.mpr hz)
    rw [eq, ENNReal.inv_mul_cancel hz (measure_ne_top _ _)]
  let : IsProbabilityMeasure μ' := hp μ rfl
  let : IsProbabilityMeasure ν' := hp ν h.symm
  have hi (ξ : Measure Sphere3) [IsFiniteMeasure ξ] :
      Integrable (fun x:E3 => ‖x‖) ((c • ξ).map Subtype.val) := by
    apply (integrable_map_measure (by fun_prop) measurable_subtype_coe.aemeasurable).mpr
    rw [show (fun x:E3 => ‖x‖) ∘ (Subtype.val : Sphere3 → E3) = fun _ => 1 from funext sphere_norm]
    exact integrable_const _
  have eq (ξ ζ : Measure Sphere3) [IsFiniteMeasure ξ] [IsFiniteMeasure ζ] :
      (∫ w : E3 × E3, ‖w.1-w.2‖ ∂((c • ξ).map Subtype.val).prod ((c • ζ).map Subtype.val)) =
        (c:ℝ)^2 * crossEnergy 1 ξ ζ := by
    rw [Measure.map_prod_map _ _ measurable_subtype_coe measurable_subtype_coe,
      integral_map (by fun_prop) (by fun_prop)]
    change (∫ z:Sphere3 × Sphere3, ‖(z.1:E3)-(z.2:E3)‖ ∂(c • ξ).prod (c • ζ)) = _
    simp only [← dist_eq_norm, ← Subtype.dist_eq]
    rw [show (∫ z:Sphere3 × Sphere3, dist z.1 z.2 ∂(c • ξ).prod (c • ζ)) = crossEnergy 1 (c • ξ) (c • ζ) from by simp [crossEnergy]]
    rw [cross_smul_right, ENNReal.smul_def, cross_smul_left, ENNReal.coe_toReal]
    ring
  let e : E3 := EuclideanSpace.single 0 1
  have he : ‖e‖=1 := by simp [e]
  have H := DistanceVariance.EuclideanNegativeType.euclidean_distance_negative_type μ' ν'
    (hi μ) (hi ν) e he
  change _ ≤ _ at H
  rw [show (∫ w : E3 × E3, ‖w.1-w.2‖ ∂μ'.prod μ') = _ from eq μ μ,
     show (∫ w : E3 × E3, ‖w.1-w.2‖ ∂ν'.prod ν') = _ from eq ν ν,
     show (∫ w : E3 × E3, ‖w.1-w.2‖ ∂μ'.prod ν') = _ from eq μ ν] at H
  rw [defect_alt]
  apply nonneg_of_mul_nonneg_right _ (sq_pos_of_pos hc)
  nlinarith


/-- Energy per ordered pair of independent uniformly distributed spherical points. -/
def I (a : ℝ) : ℝ := (2:ℝ)^(a+1)/(a+2)

theorem chord_sq (x y : Sphere3) : dist x y ^ (2:ℕ) = 2-2*⟪(x:E3),(y:E3)⟫ := by
  rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real,sphere_norm,sphere_norm]
  ring

theorem chord_rpow (a : ℝ) (x y : Sphere3) :
    dist x y ^ a = (2-2*⟪(x:E3),(y:E3)⟫)^(a/2) := by
  rw [← chord_sq, ← Real.rpow_natCast, ← Real.rpow_mul (dist_nonneg : 0 ≤ dist x y)]
  congr 1; ring

theorem spherical_potential (a : ℝ) (ha : 0 < a) (x : Sphere3) :
    (∫ y, dist x y ^ a ∂sigma) = I a := by
  let f : ℝ → ℝ := fun z => (2-2*z)^(a/2)
  have he : (fun y : Sphere3 => dist x y ^ a) = f ∘ (fun y : Sphere3 => ⟪(x:E3),(y:E3)⟫) :=
    funext (chord_rpow a x)
  have hf : Continuous f := (Real.continuous_rpow_const (by positivity)).comp (by fun_prop)
  rw [he]
  change (∫ y : Sphere3, f ⟪(x:E3),(y:E3)⟫ ∂sigma) = _
  rw [← integral_map (f:=f) (by fun_prop) hf.aestronglyMeasurable]
  have hm := DistanceVariance.GeneralHeight.sphere_beta_law (E:=E3) 0 (by simp [E3]) (x:E3) (sphere_norm x)
  change Measure.map (fun y : Sphere3 => ⟪(x:E3),(y:E3)⟫) sigma = _ at hm
  rw [hm, DistanceVariance.HighDimBeta.density_integral]
  simp only [pow_zero,mul_one]
  have hk : DistanceVariance.HighDimBeta.K 0 0 = 2 := by norm_num [DistanceVariance.HighDimBeta.K,intervalIntegral.integral_const]
  rw [hk]
  change ((∫ z in (-1:ℝ)..1, (2-2*z)^(a/2))/2) = _
  rw [intervalIntegral.integral_comp_sub_mul (f:=fun r:ℝ => r^(a/2)) (by norm_num : (2:ℝ) ≠ 0)]
  norm_num [smul_eq_mul]
  rw [integral_rpow (Or.inl (by linarith : -1 < a/2))]
  rw [Real.zero_rpow (by linarith : a/2+1 ≠ 0),sub_zero]
  have hp : (4:ℝ)^(a/2+1) = (2:ℝ)^(a+2) := by
    conv_lhs => rw [show (4:ℝ)=(2:ℝ)^(2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  rw [hp,show a+2 = (a+1)+1 by ring,Real.rpow_add (by norm_num : (0:ℝ)<2),Real.rpow_one]
  unfold I
  field_simp

theorem cross_sigma (a : ℝ) (ha : 0 < a) (μ : Measure Sphere3) [IsFiniteMeasure μ] :
    crossEnergy a μ sigma = (μ univ).toReal * I a := by
  rw [cross_iterated _ ha.le]
  simp_rw [spherical_potential _ ha]
  simp [measureReal_def,smul_eq_mul]

def counting {ι : Type*} (p : ι → Sphere3) (s : Finset ι) : Measure Sphere3 :=
  ∑ i ∈ s, Measure.dirac (p i)

instance counting_finite {ι : Type*} (p : ι → Sphere3) (s : Finset ι) :
    IsFiniteMeasure (counting p s) := by unfold counting; infer_instance

theorem counting_mass {ι : Type*} (p : ι → Sphere3) (s : Finset ι) :
    counting p s univ = s.card := by
  simp [counting]

theorem cross_counting {ι κ : Type*} (a : ℝ) (ha : 0 ≤ a)
    (p : ι → Sphere3) (q : κ → Sphere3) (s : Finset ι) (t : Finset κ) :
    crossEnergy a (counting p s) (counting q t) =
       ∑ i ∈ s, ∑ j ∈ t, dist (p i) (q j) ^ a := by
  rw [cross_iterated a ha]
  have hh (i : ι) : Integrable (fun x : Sphere3 => ∫ y, dist x y ^ a ∂counting q t) (Measure.dirac (p i)) :=
    (kernel_integrable a ha (Measure.dirac (p i)) (counting q t)).integral_prod_left
  change (∫ x, ∫ y, dist x y ^ a ∂counting q t ∂(∑ i ∈ s, Measure.dirac (p i))) = _
  rw [integral_finsetSum_measure (fun i _ => hh i)]
  simp_rw [integral_dirac]
  apply Finset.sum_congr rfl
  intro i hi
  unfold counting
  have hi (j : κ) : Integrable (fun y : Sphere3 => dist (p i) y ^ a) (Measure.dirac (q j)) := by
    apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
    exact (Real.continuous_rpow_const ha).comp (continuous_const.dist continuous_id)
  rw [integral_finsetSum_measure (fun j _ => hi j)]
  simp

/-- Literal ordered-pair energy discrepancy is the positive signed-measure defect. -/
theorem empirical_defect {ι : Type*} (a : ℝ) (ha : 0 < a)
    (p : ι → Sphere3) (s : Finset ι) :
    defect a (counting p s) ((s.card : ℝ≥0) • sigma) =
      (s.card:ℝ)^2*I a - ∑ i ∈ s, ∑ j ∈ s, dist (p i) (p j)^a := by
  rw [defect_alt, cross_smul_right, cross_sigma a ha, counting_mass, cross_counting a ha.le,
    cross_smul_right, ENNReal.smul_def, cross_smul_left, ENNReal.coe_toReal, cross_sigma a ha]
  simp
  ring

theorem empirical_matching_mass {ι : Type*} (p : ι → Sphere3) (s : Finset ι) :
    counting p s univ = ((s.card : ℝ≥0) • sigma) univ := by
  rw [counting_mass]
  simp


end SphereSequence

#print axioms SphereSequence.defect_triangle
#print axioms SphereSequence.sphere_negative_type_one

#print axioms SphereSequence.spherical_potential
#print axioms SphereSequence.empirical_defect

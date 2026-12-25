module

public import problems.steinerberger_sphere_sequence.lean.SpherePowerEnergy
public import Mathlib.Analysis.Analytic.Binomial
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section


noncomputable section
namespace SphereSequence
open Set MeasureTheory Metric Filter
open scoped ENNReal NNReal RealInnerProductSpace BigOperators Topology

def innerPowerCross (n : ℕ) (μ ν : Measure Sphere3) : ℝ :=
  ∫ z : Sphere3 × Sphere3, ⟪(z.1:E3),(z.2:E3)⟫ ^ n ∂μ.prod ν

def tensorTerm {n : ℕ} (p : Fin n → Fin 3) (x : Sphere3) : ℝ :=
  ∏ j : Fin n, (x:E3).ofLp (p j)

private lemma tensorTerm_cont {n : ℕ} (p : Fin n → Fin 3) : Continuous (tensorTerm p) := by
  unfold tensorTerm
  exact continuous_finsetProd _ (fun j _ => (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) (p j)).comp continuous_subtype_val)

private lemma inner_pow_tensor (n : ℕ) (x y : Sphere3) :
    ⟪(x:E3),(y:E3)⟫ ^ n = ∑ p : Fin n → Fin 3, tensorTerm p x * tensorTerm p y := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [Fintype.sum_pow]
  simp only [tensorTerm,Finset.prod_mul_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  ring

theorem innerPowerCross_tensor (n : ℕ) (μ ν : Measure Sphere3) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    innerPowerCross n μ ν = ∑ p : Fin n → Fin 3, (∫ x, tensorTerm p x ∂μ)*(∫ y, tensorTerm p y ∂ν) := by
  unfold innerPowerCross
  simp_rw [inner_pow_tensor]
  have hi (p : Fin n → Fin 3) : Integrable (fun z : Sphere3 × Sphere3 => tensorTerm p z.1 * tensorTerm p z.2)
      (μ.prod ν) :=
    ((tensorTerm_cont p).comp continuous_fst |>.mul ((tensorTerm_cont p).comp continuous_snd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ (fun p _ => hi p)]
  simp_rw [integral_prod_mul]

theorem innerPower_psd (n : ℕ) (μ ν : Measure Sphere3) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    0 ≤ innerPowerCross n μ μ - innerPowerCross n μ ν - innerPowerCross n ν μ + innerPowerCross n ν ν := by
  simp only [innerPowerCross_tensor,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro p hp
  nlinarith [sq_nonneg ((∫ x, tensorTerm p x ∂μ) - (∫ y, tensorTerm p y ∂ν))]

theorem innerPower_zero_sameMass (μ ν : Measure Sphere3) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : μ univ = ν univ) :
    innerPowerCross 0 μ μ - innerPowerCross 0 μ ν - innerPowerCross 0 ν μ + innerPowerCross 0 ν ν = 0 := by
  have H (ξ ζ : Measure Sphere3) [IsFiniteMeasure ξ] [IsFiniteMeasure ζ] :
      innerPowerCross 0 ξ ζ = (ξ univ).toReal*(ζ univ).toReal := by
    unfold innerPowerCross
    simp only [pow_zero]
    simpa [measureReal_def] using integral_prod_mul (μ:=ξ) (ν:=ζ) (fun _ => (1:ℝ)) (fun _=> (1:ℝ))
  rw [H,H,H,H,h]
  ring

/-- Sign of the generalized binomial coefficients in (1-x)^s, for 0<s<1. -/
theorem signed_choose_nonpos (s : ℝ) (hs : 0 < s) (hs' : s < 1) (n : ℕ) (hn : 0 < n) :
    Ring.choose s n * (-1:ℝ)^n ≤ 0 := by
  have hr (m : ℕ) :
      (descPochhammer ℤ (m+1)).smeval s * (-1:ℝ)^(m+1) =
        ((m:ℝ)-s) * ((descPochhammer ℤ m).smeval s * (-1:ℝ)^m) := by
    rw [descPochhammer_succ_right,Polynomial.smeval_mul,Polynomial.smeval_sub,Polynomial.smeval_X,Polynomial.smeval_natCast]
    simp only [pow_zero,nsmul_eq_mul,mul_one,pow_succ]
    ring
  have hh (m : ℕ) : (descPochhammer ℤ (m+1)).smeval s * (-1:ℝ)^(m+1) ≤ 0 := by
    induction m with
    | zero => rw [hr]; simp; linarith
    | succ m ih =>
      rw [hr]
      exact mul_nonpos_of_nonneg_of_nonpos (by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) m]) ih
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Ring.choose_eq_smul,smul_eq_mul,mul_assoc]
  exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hh m)

def regCoeff (s q : ℝ) (n : ℕ) : ℝ := Ring.choose s n * (-q)^n

def regKernel (s q : ℝ) (z : Sphere3 × Sphere3) : ℝ :=
  (1-q*⟪(z.1:E3),(z.2:E3)⟫)^s

def regCross (s q : ℝ) (μ ν : Measure Sphere3) : ℝ :=
  ∫ z, regKernel s q z ∂μ.prod ν

private lemma inner_bound (x y : Sphere3) : |⟪(x:E3),(y:E3)⟫| ≤ 1 := by
  simpa only [sphere_norm,mul_one] using abs_real_inner_le_norm (x:E3) (y:E3)

private lemma binomial_sum (s x : ℝ) (hx : |x| < 1) :
    HasSum (fun n => Ring.choose s n * x^n) ((1+x)^s) := by
  have h : x ∈ eball (0:ℝ) 1 := by
    rw [Metric.mem_eball, ← ENNReal.ofReal_one, edist_lt_ofReal, Real.dist_eq, sub_zero]; exact hx
  have h' := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a:=s)).hasSum h
  simpa only [binomialSeries_apply,List.ofFn_const,List.prod_replicate,smul_eq_mul,zero_add] using h'

theorem regCross_sum (s q : ℝ) (hq : 0 ≤ q) (hq' : q < 1) (μ ν : Measure Sphere3)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    HasSum (fun n => regCoeff s q n * innerPowerCross n μ ν) (regCross s q μ ν) := by
  let F : ℕ → Sphere3 × Sphere3 → ℝ :=
    fun n z => regCoeff s q n * ⟪(z.1:E3),(z.2:E3)⟫ ^ n
  let b : ℕ → Sphere3 × Sphere3 → ℝ := fun n _ => |regCoeff s q n|
  have hbs : Summable (fun n => |regCoeff s q n|) :=
    (binomial_sum s (-q) (by rwa [abs_neg,abs_of_nonneg hq])).summable.abs
  have hh := hasSum_integral_of_dominated_convergence (μ:=μ.prod ν) (F:=F) (f:=regKernel s q) b
    (fun n => by unfold F; fun_prop)
    (fun n => ae_of_all _ fun z => by
      simp only [F,b,Real.norm_eq_abs,abs_mul,abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) (inner_bound z.1 z.2)))
    (ae_of_all _ fun z => hbs)
    (by change Integrable (fun _ : Sphere3 × Sphere3 => ∑' n, |regCoeff s q n|) _; exact integrable_const _)
    (ae_of_all _ fun z => by
      let x := -q*⟪(z.1:E3),(z.2:E3)⟫
      have hx : |x|<1 := by
        dsimp [x]
        rw [abs_mul,abs_neg,abs_of_nonneg hq]
        exact (mul_le_of_le_one_right hq (inner_bound z.1 z.2)).trans_lt hq'
      have hs := binomial_sum s x hx
      convert hs using 1
      · funext n
        simp only [F,regCoeff,x,mul_pow]
        ring
      · unfold regKernel x; congr 1; ring)
  simpa only [F,integral_const_mul,innerPowerCross,regCross] using hh

theorem regCross_negative (s q : ℝ) (hs : 0<s) (hs' : s<1) (hq : 0≤q) (hq' : q<1)
    (μ ν : Measure Sphere3) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : μ univ = ν univ) :
    regCross s q μ μ - regCross s q μ ν - regCross s q ν μ + regCross s q ν ν ≤ 0 := by
  have H ξ ζ [IsFiniteMeasure ξ] [IsFiniteMeasure ζ] := regCross_sum s q hq hq' ξ ζ
  have hh := (((H μ μ).sub (H μ ν)).sub (H ν μ)).add (H ν ν)
  apply HasSum.nonpos _ hh
  intro n
  rw [show regCoeff s q n * innerPowerCross n μ μ - regCoeff s q n * innerPowerCross n μ ν -
      regCoeff s q n * innerPowerCross n ν μ + regCoeff s q n * innerPowerCross n ν ν =
      regCoeff s q n * (innerPowerCross n μ μ - innerPowerCross n μ ν -
        innerPowerCross n ν μ + innerPowerCross n ν ν) by ring]
  by_cases hn : n=0
  · subst n
    rw [innerPower_zero_sameMass μ ν h,mul_zero]
  · have hc : regCoeff s q n ≤ 0 := by
      unfold regCoeff
      rw [show -q=(-1)*q by ring, mul_pow, ←mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (signed_choose_nonpos s hs hs' n (Nat.pos_of_ne_zero hn)) (by positivity)
    exact mul_nonpos_of_nonpos_of_nonneg hc (innerPower_psd n μ ν)

def approachOne (n : ℕ) : ℝ := 1-1/((n:ℝ)+1)
private lemma approach_bounds (n : ℕ) : 0≤approachOne n ∧ approachOne n<1 := by
  unfold approachOne
  have hz : (0:ℝ)<(n:ℝ)+1 := by positivity
  constructor
  · have h := (div_le_iff₀ hz).mpr (show (1:ℝ)≤1*((n:ℝ)+1) by linarith [Nat.cast_nonneg (α:=ℝ) n])
    linarith
  · have h : 0<1/((n:ℝ)+1) := by positivity
    linarith

private lemma approach_tendsto : Tendsto approachOne atTop (𝓝 1) := by
  unfold approachOne
  have H : Tendsto (fun n:ℕ => (1:ℝ)-1/((n:ℝ)+1)) atTop (𝓝 ((1:ℝ)-0)) :=
    tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
  simpa using H

private lemma regCross_tendsto (s : ℝ) (hs : 0≤s) (μ ν : Measure Sphere3)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Tendsto (fun n => regCross s (approachOne n) μ ν) atTop (𝓝 (regCross s 1 μ ν)) := by
  unfold regCross
  apply tendsto_integral_of_dominated_convergence (fun _ => (2:ℝ)^s)
  · intro n
    have H : Continuous (regKernel s (approachOne n)) := by
      unfold regKernel
      apply (Real.continuous_rpow_const hs).comp
      fun_prop
    exact H.aestronglyMeasurable
  · exact integrable_const _
  · intro n
    apply ae_of_all _
    intro z
    have hi := abs_le.mp (inner_bound z.1 z.2)
    obtain ⟨hq,hq'⟩ := approach_bounds n
    have hlo : 0≤1-approachOne n*⟪(z.1:E3),(z.2:E3)⟫ := by nlinarith [mul_le_mul_of_nonneg_left hi.2 hq]
    have hhi : 1-approachOne n*⟪(z.1:E3),(z.2:E3)⟫≤2 := by nlinarith [mul_le_mul_of_nonneg_left hi.1 hq]
    rw [Real.norm_eq_abs,regKernel,abs_of_nonneg (Real.rpow_nonneg hlo _)]
    exact Real.rpow_le_rpow hlo hhi hs
  · apply ae_of_all _
    intro z
    have h : Continuous (fun q : ℝ => regKernel s q z) := by
      unfold regKernel
      apply (Real.continuous_rpow_const hs).comp
      fun_prop
    exact (h.tendsto 1).comp approach_tendsto

/-- All Euclidean chord powers of order 0<a<2 on the actual unit sphere have
negative type. The proof uses the convergent generalized binomial expansion
and tensor monomials, avoiding signed-measure and singular-integral conventions. -/
theorem sphere_negative_type (a : ℝ) (ha : 0<a) (ha' : a<2) : NegativeType (X:=Sphere3) a := by
  intro μ ν _ _ h
  let s := a/2
  have hs : 0<s := by dsimp [s]; positivity
  have hs' : s<1 := by dsimp [s]; linarith
  have H ξ ζ [IsFiniteMeasure ξ] [IsFiniteMeasure ζ] := regCross_tendsto s hs.le ξ ζ
  have hh := (((H μ μ).sub (H μ ν)).sub (H ν μ)).add (H ν ν)
  have hn := le_of_tendsto hh (Eventually.of_forall fun n => regCross_negative s (approachOne n) hs hs'
    (approach_bounds n).1 (approach_bounds n).2 μ ν h)
  have hc (ξ ζ : Measure Sphere3) : crossEnergy a ξ ζ = (2:ℝ)^s * regCross s 1 ξ ζ := by
    unfold crossEnergy regCross
    rw [←integral_const_mul]
    congr 1
    funext z
    rw [chord_rpow]
    change (2-2*⟪(z.1:E3),(z.2:E3)⟫)^s = 2^s*(1-1*⟪(z.1:E3),(z.2:E3)⟫)^s
    rw [show 2-2*⟪(z.1:E3),(z.2:E3)⟫=2*(1-1*⟪(z.1:E3),(z.2:E3)⟫) by ring,
      Real.mul_rpow (by norm_num)]
    linarith [(abs_le.mp (inner_bound z.1 z.2)).2]
  unfold defect mixedEnergy
  simp only [hc]
  have hz := mul_nonpos_of_nonneg_of_nonpos (Real.rpow_nonneg (by norm_num : (0:ℝ)≤2) s) hn
  nlinarith only [hz]

end SphereSequence

#print axioms SphereSequence.signed_choose_nonpos
#print axioms SphereSequence.innerPower_psd
#print axioms SphereSequence.sphere_negative_type

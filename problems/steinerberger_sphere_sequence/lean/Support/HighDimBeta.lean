module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic
public import problems.steinerberger_sphere_sequence.lean.Support.HighDimAngular
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section

noncomputable section
namespace DistanceVariance.HighDimBeta
open Real MeasureTheory intervalIntegral Set

def J (n k : ℕ) : ℝ := ∫ x in (-(π/2))..(π/2), Real.sin x^(2*k)*Real.cos x^(n+1)

theorem J_recurrence (n k : ℕ) :
    (2*(k:ℝ)+n+3)*J n (k+1)=(2*(k:ℝ)+1)*J n k := by
  let F : ℝ → ℝ := fun x => Real.sin x^(2*k+1)*Real.cos x^(n+2)
  let f : ℝ → ℝ := fun x => (2*(k:ℝ)+1)*(Real.sin x^(2*k)*Real.cos x^(n+1)) -
    (2*(k:ℝ)+n+3)*(Real.sin x^(2*(k+1))*Real.cos x^(n+1))
  have hd : ∀ x∈uIcc (-(π/2)) (π/2),HasDerivAt F (f x) x := by
    intro x hx
    have H := ((Real.hasDerivAt_sin x).pow (2*k+1)).mul ((Real.hasDerivAt_cos x).pow (n+2))
    convert H using 1
    dsimp [f]
    rw [show 2*(k+1)=2*k+2 by omega]
    push_cast
    rw [show n+2=(n+1)+1 by omega,pow_succ (Real.cos x) (n+1),pow_add (Real.sin x) (2*k) 2,pow_add (Real.sin x) (2*k) 1]
    linear_combination -(2*(k:ℝ)+1)*Real.sin x^(2*k)*Real.cos x^(n+1)*(Real.sin_sq_add_cos_sq x)
  have hi : IntervalIntegrable f volume (-(π/2)) (π/2) := (show Continuous f by dsimp [f]; fun_prop).intervalIntegrable _ _
  have hx := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi
  have he : (∫ x in (-(π/2))..(π/2), f x)=0 := by
    rw [hx]; simp [F,Real.cos_neg,Real.cos_pi_div_two]
  dsimp [f] at he
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop),intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at he
  exact eq_of_sub_eq_zero he |>.symm

def K (n k : ℕ) : ℝ := ∫ z in (-1:ℝ)..1, z^(2*k)*(Real.sqrt (1-z^2))^n

theorem K_eq_J (n k : ℕ) : K n k=J n k := by
  calc
    K n k = ∫ z in Real.sin (-(π/2))..Real.sin (π/2), z^(2*k)*(Real.sqrt (1-z^2))^n := by
      simp [K,Real.sin_neg,Real.sin_pi_div_two]
    _ = ∫ x in (-(π/2))..(π/2), Real.sin x^(2*k)*(Real.sqrt (1-Real.sin x^2))^n*Real.cos x :=
      (integral_comp_mul_deriv (fun x _ => Real.hasDerivAt_sin x) Real.continuousOn_cos (by fun_prop)).symm
    _ = J n k := by
      refine integral_congr_ae (ae_of_all _ fun x hx => ?_)
      rw [uIoc_of_le (neg_le_self (le_of_lt (half_pos Real.pi_pos))), Set.mem_Ioc] at hx
      rw [← Real.cos_eq_sqrt_one_sub_sin_sq hx.1.le hx.2, pow_succ]
      ring

theorem K_pos (n : ℕ) : 0<K n 0 := by
  change 0<∫ z in (-1:ℝ)..1, z^(2*0)*(Real.sqrt (1-z^2))^n
  simp only [Nat.mul_zero,pow_zero,one_mul]
  apply intervalIntegral.integral_pos (by norm_num)
  · apply Continuous.continuousOn; fun_prop
  · intro x hx; positivity
  · refine ⟨0,by norm_num,?_⟩; simp

theorem beta_moments (n : ℕ) :
    K n 1/K n 0=1/((n:ℝ)+3) ∧
    K n 2/K n 0=3/(((n:ℝ)+3)*((n:ℝ)+5)) ∧
    K n 3/K n 0=15/(((n:ℝ)+3)*((n:ℝ)+5)*((n:ℝ)+7)) := by
  have h := (K_pos n).ne'
  have h0 := J_recurrence n 0
  have h1 := J_recurrence n 1
  have h2 := J_recurrence n 2
  rw [←K_eq_J,←K_eq_J] at h0 h1 h2
  norm_num at h0 h1 h2
  have d3 : (n:ℝ)+3≠0 := by positivity
  have d5 : (n:ℝ)+5≠0 := by positivity
  have d7 : (n:ℝ)+7≠0 := by positivity
  have H0 : K n 1=K n 0/((n:ℝ)+3) := by
    apply (eq_div_iff d3).2; nlinarith
  have H1 : K n 2=3*K n 1/((n:ℝ)+5) := by
    apply (eq_div_iff d5).2; nlinarith
  have H2 : K n 3=5*K n 2/((n:ℝ)+7) := by
    apply (eq_div_iff d7).2; nlinarith
  rw [H2,H1,H0]
  constructor
  · field_simp
  constructor <;> field_simp; ring

open scoped ENNReal
def weightedLaw (n : ℕ) : Measure ℝ :=
  (volume.restrict (Ioc (-1:ℝ) 1)).withDensity (fun z => ENNReal.ofReal ((Real.sqrt (1-z^2))^n/K n 0))

theorem density_integral (n : ℕ) (g : ℝ→ℝ) :
    (∫ z, g z ∂weightedLaw n) =
      (∫ z in (-1:ℝ)..1, g z*(Real.sqrt (1-z^2))^n)/K n 0 := by
  rw [weightedLaw,integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) g]
  rw [intervalIntegral.integral_of_le (by norm_num)]
  simp_rw [ENNReal.toReal_ofReal (div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _) (K_pos n).le),smul_eq_mul]
  rw [←MeasureTheory.integral_div]
  apply MeasureTheory.integral_congr_ae (ae_of_all _ _)
  intro z; ring

theorem law_prob (n : ℕ) : IsProbabilityMeasure (weightedLaw n) := by
  have he := density_integral n (fun _ => (1:ℝ))
  have hs : (∫ _ : ℝ, (1:ℝ) ∂weightedLaw n)=1 := by
    rw [he,show (∫ z in (-1:ℝ)..1, 1*(Real.sqrt (1-z^2))^n)=K n 0 by simp [K]]
    exact div_self (K_pos n).ne'
  simp only [MeasureTheory.integral_const,smul_eq_mul,mul_one] at hs
  exact isProbabilityMeasure_iff_real.mpr hs

theorem law_support (n : ℕ) : ∀ᵐ z ∂weightedLaw n, |z|≤1 := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (-1:ℝ)) (b:=1))] with z hz
  exact abs_le.mpr ⟨hz.1.le,hz.2⟩

theorem law_reflect (n : ℕ) (g : ℝ→ℝ) :
    (∫ z,g (-z) ∂weightedLaw n)=(∫ z,g z ∂weightedLaw n) := by
  rw [density_integral,density_integral]
  congr 1
  let f : ℝ→ℝ := fun z => g z*(Real.sqrt (1-z^2))^n
  calc
    _ = ∫ z in (-1:ℝ)..1, f (-z) := by simp [f]
    _ = _ := by rw [integral_comp_neg]; simp [f]

theorem law_mean_zero (n : ℕ) : (∫ z:ℝ,z ∂weightedLaw n)=0 := by
  have H := law_reflect n (fun z=>z)
  change (∫ z:ℝ,-z ∂weightedLaw n)=(∫ z:ℝ,z ∂weightedLaw n) at H
  rw [MeasureTheory.integral_neg] at H
  linarith

theorem law_symmetry (n : ℕ) (c : ℝ) :
    (∫ z, Real.sqrt (c-z) ∂weightedLaw n)=(∫ z, Real.sqrt (c+z) ∂weightedLaw n) := by
  rw [density_integral,density_integral]
  congr 1
  let f : ℝ→ℝ := fun z => Real.sqrt (c+z)*(Real.sqrt (1-z^2))^n
  calc
    _ = ∫ z in (-1:ℝ)..1, f (-z) := by simp [f,sub_eq_add_neg]
    _ = _ := by rw [integral_comp_neg]; simp [f]

theorem law_moments (n : ℕ) :
    let ν := weightedLaw n
    (∫ z, z^2 ∂ν)=1/((n:ℝ)+3) ∧
    (∫ z, z^4 ∂ν)=3/(((n:ℝ)+3)*((n:ℝ)+5)) ∧
    (∫ z, z^6 ∂ν)=15/(((n:ℝ)+3)*((n:ℝ)+5)*((n:ℝ)+7)) := by
  dsimp only
  rw [density_integral,density_integral,density_integral]
  exact beta_moments n

/-- All the explicit angular constants for dimension d=n+3, with uniform
one-sided remainder on every c≥1. -/
theorem beta_angular_bound (n : ℕ) (c : ℝ) (hc : 1≤c) :
    let d := (n:ℝ)+3
    let approx := 1-1/(8*d*c^2)-15/(128*d*(d+2)*c^4)
    0≤approx-(∫ z,Real.sqrt (c-z) ∂weightedLaw n)/Real.sqrt c ∧
    approx-(∫ z,Real.sqrt (c-z) ∂weightedLaw n)/Real.sqrt c ≤ 15/d^3 := by
  let _ : IsProbabilityMeasure (weightedLaw n) := law_prob n
  let d := (n:ℝ)+3
  have hd : 0<d := by dsimp [d]; positivity
  obtain ⟨h2,h4,h6⟩ := law_moments n
  have he := HighDimAngular.angular_expectation (weightedLaw n) (law_support n) c hc (law_symmetry n c)
  dsimp only at he ⊢
  rw [h2,h4,h6] at he
  have hc' : 0<c := by linarith
  have eq2 : (1 / ((n:ℝ)+3))/(8*c^2)=1/(8*d*c^2) := by dsimp [d]; field_simp
  have eq4 : 5*(3/(((n:ℝ)+3)*((n:ℝ)+5)))/(128*c^4)=15/(128*d*(d+2)*c^4) := by dsimp [d]; field_simp; ring
  rw [eq2,eq4] at he
  have h3 : 15/(((n:ℝ)+3)*((n:ℝ)+5)*((n:ℝ)+7))/c^6≤15/d^3 := by
    rw [div_div]
    refine div_le_div_of_nonneg_left (by positivity) (pow_pos hd 3) ?_
    have hcc : 1≤c^6 := one_le_pow₀ hc
    change d^3≤d*((n:ℝ)+5)*((n:ℝ)+7)*c^6
    calc
      _ = d*d*d := by ring
      _ ≤ d*((n:ℝ)+5)*((n:ℝ)+7)*c^6 := by
        calc
          _ ≤ d*((n:ℝ)+5)*((n:ℝ)+7) := by gcongr <;> dsimp [d] <;> linarith
          _ ≤ _ := le_mul_of_one_le_right (by positivity) hcc
  exact ⟨he.1,he.2.trans h3⟩

#print axioms beta_angular_bound
#print axioms K_eq_J
#print axioms beta_moments
end DistanceVariance.HighDimBeta
